module

public import Revold.Circuit.BankChannel

set_option autoImplicit false

namespace Revold.CleanLowering.StaticStores

open Revold.Theorems

/-- Each store uses the zero base in slot 0 and its own constant word in slot 1. -/
@[expose] public def ops : List (Nat × UInt32) → List Smir.Instr
  | [] => []
  | (addr, word) :: rest => .const32 word 1 :: .store addr 0 1 :: ops rest

@[expose] public def program (stores : List (Nat × UInt32)) : Fmir.Program :=
  ⟨0, 2, #[⟨[], (ops stores).toArray, .ret []⟩]⟩

/-- Check the entire four-byte interval, not just the starting address. -/
@[expose] public def fits (n : Nat) (stores : List (Nat × UInt32)) : Bool :=
  stores.all fun s => decide (s.1 + 4 ≤ n)

private def state (word : UInt32) (mem : ByteArray) : Smir.St := ⟨#[.i32 0, .i32 word], mem⟩

private theorem exec_ops (stores : List (Nat × UInt32)) (word : UInt32) (mem : ByteArray) :
    (StraightLine.execFrom (state word mem) (ops stores)).map Smir.St.mem =
      if fits mem.size stores then Except.ok (BankChannel.memoryAt mem stores (Fin.last stores.length))
      else Except.error .outOfBounds := by
  induction stores generalizing word mem with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨addr, value⟩ := s
    have setWord : Smir.stepInstr (state word mem) (.const32 value 1) = .ok (state value mem) := rfl
    have store : Smir.stepInstr (state value mem) (.store addr 0 1) =
        if addr + 4 ≤ mem.size then Except.ok (state value (Smir.writeU32Le mem addr value))
        else Except.error Smir.Trap.outOfBounds := by
      change (if 0 + addr + 4 ≤ mem.size then Except.ok (state value (Smir.writeU32Le mem (0 + addr) value))
        else Except.error Smir.Trap.outOfBounds) = _
      rw [Nat.zero_add]
    simp only [ops, StraightLine.execFrom, setWord, store, fits, List.all_cons]
    by_cases valid : addr + 4 ≤ mem.size
    · simp only [valid, ite_true, decide_true, Bool.true_and]
      change (StraightLine.execFrom (state value (Smir.writeU32Le mem addr value)) (ops rest)).map Smir.St.mem = _
      rw [ih, WordStorage.size_write]
      rfl
    · simp only [valid, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]
      rfl

/-- A one-tick static store program either returns the entire final bank or
reports an out-of-bounds trap. A trap does not expose a partial bank. -/
public theorem exec (stores : List (Nat × UInt32)) (mem : ByteArray) :
    Fmir.exec (program stores) 1 [] mem =
      if fits mem.size stores then .ret [] (BankChannel.memoryAt mem stores (Fin.last stores.length))
      else .trap .outOfBounds := by
  change Fmir.run (program stores).arms 1 0 (state 0 mem) = _
  have step : Fmir.step (program stores).arms 0 (state 0 mem) =
      if fits mem.size stores then Fmir.Step.ret [] (BankChannel.memoryAt mem stores (Fin.last stores.length))
      else Fmir.Step.trap .outOfBounds := by
    have arm : (program stores).arms[0]? = some ⟨[], (ops stores).toArray, .ret []⟩ := rfl
    unfold Fmir.step
    rw [arm]
    change (match Smir.runInstrsFrom (state 0 mem) (ops stores).toArray 0 with
      | .error t => Fmir.Step.trap t
      | .ok st => Fmir.Step.ret [] st.mem) = _
    rw [Cfg.runInstrsFrom_zero, List.toList_toArray]
    have eq := exec_ops stores 0 mem
    cases ran : StraightLine.execFrom (state 0 mem) (ops stores) <;>
      cases checked : fits mem.size stores <;> simp [ran, checked, Except.map] at eq ⊢
    all_goals rw [eq]
  rw [Fmir.run, step]
  cases fits mem.size stores <;> rfl

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- Construct the versioned channel from the initial bank and the store wires. -/
@[expose] public def circuit {n : Nat} (before : Vector (Expression (F p)) n)
    (stores : List (Nat × U32 (Expression (F p))))
    (claims : Fin (stores.length + 1) → Vector (Expression (F p)) n) : Circuit (F p) Unit :=
  BankChannel.timeline (BankChannel.snapshots before stores) claims

@[expose] public def decodeStores (env : Environment (F p))
    (stores : List (Nat × U32 (Expression (F p)))) : List (Nat × UInt32) :=
  stores.map fun (a, w) => (a, Addition32.decode (w.map (Expression.eval env)))

/-- A balanced assignment gives the exact FMIR return, not just a memory
update relation. The static range check rules out the partial write that
unchecked byte writes would otherwise allow. -/
public theorem exec_of_balance {n : Nat} (env : Environment (F p)) (offset : Nat)
    (before : Vector (Expression (F p)) n) (stores : List (Nat × U32 (Expression (F p))))
    (claims : Fin (stores.length + 1) → Vector (Expression (F p)) n)
    (epochs : stores.length + 1 ≤ p) (capacity : n ≤ p) (room : 2 * ((stores.length + 1) * n) < p)
    (valid : ∀ s ∈ stores, (s.2.map (Expression.eval env)).Normalized)
    (checked : fits n (decodeStores env stores) = true)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((circuit before stores claims).operations offset).interactionValues env)) :
    Fmir.exec (program (decodeStores env stores)) 1 [] (DenseBank.decode (before.map (Expression.eval env))) =
      .ret [] (DenseBank.decode ((claims (Fin.last stores.length)).map (Expression.eval env))) := by
  rw [exec, DenseBank.size_decode, ite_eq_left checked]
  have eq := (BankChannel.timeline_memory env offset before stores claims epochs capacity room valid balanced
    (Fin.last stores.length)).symm
  have last : (Fin.last (decodeStores env stores).length) =
      ⟨stores.length, by simp [decodeStores]⟩ :=
    Fin.ext (List.length_map _)
  rw [last]
  exact congrArg (Smir.Res.ret []) eq

@[expose] public def encodeStores (stores : List (Nat × UInt32)) : List (Nat × U32 (Expression (F p))) :=
  stores.map fun (a, w) => (a, ProvableType.const (M := U32) (U32.fromUInt32 w))

omit [Fact (p > 512)] in
private theorem encodeStores_length (stores : List (Nat × UInt32)) :
    (encodeStores (p := p) stores).length = stores.length := List.length_map _

/-- A canonical set of matching read claims, computed from the initial bank
and the literal stores. A verifier need not trust these claims. -/
@[expose] public def claimsFor {n : Nat} (before : Vector (Expression (F p)) n)
    (stores : List (Nat × UInt32)) (t : Fin (stores.length + 1)) : Vector (Expression (F p)) n :=
  BankChannel.snapshots before (encodeStores stores) ⟨t.val, by simpa [encodeStores] using t.isLt⟩

/-- The store words and addresses are program constants. A successful
lowering checks capacity and field limits before emitting interactions. -/
@[expose] public def lower {n : Nat} (before : Vector (Expression (F p)) n)
    (stores : List (Nat × UInt32))
    (claims : Fin (stores.length + 1) → Vector (Expression (F p)) n) : Option (Circuit (F p) Unit) :=
  if fits n stores && decide (stores.length + 1 ≤ p ∧ n ≤ p ∧ 2 * ((stores.length + 1) * n) < p) then
    some (circuit before (encodeStores stores)
      (fun t => claims ⟨t.val, by simpa [encodeStores] using t.isLt⟩))
  else none

omit [Fact (p > 512)] in
private theorem eval_word (env : Environment (F p)) (w : UInt32) :
    (ProvableType.const (M := U32) (U32.fromUInt32 w)).map (Expression.eval env) =
      U32.fromUInt32 w := by
  let vars := ProvableType.const (M := U32) (U32.fromUInt32 (p := p) w)
  have eq : eval env vars = U32.fromUInt32 w := ProvableType.eval_const
  cases h : vars with
  | mk a b c d =>
    change vars.map _ = _
    rw [h] at eq ⊢
    exact (U32.eval_of_literal env a b c d).symm.trans eq

/-- Any balanced assignment to a successfully lowered constant store
program recovers its fixed FMIR result. No store value is taken from the witness. -/
public theorem lower_exec {n : Nat} (before : Vector (Expression (F p)) n)
    (stores : List (Nat × UInt32)) (claims : Fin (stores.length + 1) → Vector (Expression (F p)) n)
    {c : Circuit (F p) Unit} (lowered : lower before stores claims = some c)
    (env : Environment (F p)) (offset : Nat)
    (balanced : (Balance.multiset (F := F p)).Balanced ((c.operations offset).interactionValues env)) :
    Fmir.exec (program stores) 1 [] (DenseBank.decode (before.map (Expression.eval env))) =
      .ret [] (DenseBank.decode ((claims (Fin.last stores.length)).map (Expression.eval env))) := by
  unfold lower at lowered
  split at lowered
  · rename_i ok
    injection lowered with hc
    subst c
    obtain ⟨fitsOk, ranges⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨epochs, cap, room⟩ := of_decide_eq_true ranges
    let encoded := encodeStores (p := p) stores
    have roundtrip : decodeStores env encoded = stores := by
      unfold decodeStores
      dsimp only [encoded, encodeStores]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id stores]
      apply List.map_congr_left
      rintro ⟨addr, w⟩ _
      simp only [Function.comp_apply, id_eq, eval_word, Addition32.decode_encode]
    have valid : ∀ s ∈ encoded, (s.2.map (Expression.eval env)).Normalized := by
      intro s hs
      obtain ⟨⟨_, w⟩, _, rfl⟩ := List.mem_map.mp hs
      rw [show (ProvableType.const (M := U32) (U32.fromUInt32 w)).map (Expression.eval env) =
        U32.fromUInt32 w from eval_word env w]
      exact U32.fromUInt32_normalized w
    let claimed (t : Fin (encoded.length + 1)) := claims ⟨t.val, by simpa [encoded, encodeStores_length] using t.isLt⟩
    have agree := exec_of_balance env offset before encoded claimed (by simpa [encoded, encodeStores_length] using epochs)
      cap (by simpa [encoded, encodeStores_length] using room) valid (roundtrip ▸ fitsOk) balanced
    rw [roundtrip] at agree
    have last : (⟨(Fin.last encoded.length).val, by simp [encoded, encodeStores_length]⟩ : Fin (stores.length + 1)) =
        Fin.last stores.length := Fin.ext (encodeStores_length stores)
    simpa only [claimed, last] using agree
  · contradiction

omit [Fact (p > 512)] in
/-- With canonical claims, successful lowering balances in every wire
assignment. This is completeness at the channel boundary. -/
public theorem lower_balanced {n : Nat} (before : Vector (Expression (F p)) n)
    (stores : List (Nat × UInt32)) {c : Circuit (F p) Unit}
    (lowered : lower before stores (claimsFor before stores) = some c)
    (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((c.operations offset).interactionValues env) := by
  unfold lower at lowered
  split at lowered
  · rename_i ok
    injection lowered with hc
    subst c
    obtain ⟨_, ranges⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨epochs, cap, room⟩ := of_decide_eq_true ranges
    apply (BankChannel.timeline_iff (by simpa [encodeStores_length] using epochs) cap
      (by simpa [encodeStores_length] using room) env offset _ _).mpr
    intro t
    rfl
  · contradiction

/-- Recover constant stores only from a complete matching instruction list. -/
@[expose] public def storesOfOps : List Smir.Instr → Option (List (Nat × UInt32))
  | [] => some []
  | .const32 word 1 :: .store addr 0 1 :: rest =>
    (storesOfOps rest).map ((addr, word) :: ·)
  | _ => none

private theorem storesOfOps_eq (body : List Smir.Instr) (stores : List (Nat × UInt32))
    (found : storesOfOps body = some stores) : body = ops stores := by
  unfold storesOfOps at found
  split at found
  · cases found
    rfl
  · rename_i _ word addr rest
    cases h : storesOfOps rest with
    | none => simp [h] at found
    | some remaining =>
      simp [h] at found
      subst stores
      rw [storesOfOps_eq rest remaining h]
      rfl
  · contradiction
termination_by body.length

/-- A single parameterless arm must start at PC zero and return no values. -/
@[expose] public def storesOf (candidate : Fmir.Program) : Option (List (Nat × UInt32)) :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 2, [⟨[], body, .ret []⟩] => storesOfOps body.toList
  | _, _, _ => none

public theorem storesOf_eq {candidate : Fmir.Program} {stores : List (Nat × UInt32)}
    (found : storesOf candidate = some stores) : candidate = program stores := by
  cases candidate with
  | mk entry slots arms =>
    unfold storesOf at found
    split at found
    · rename_i body entryEq slotsEq armsEq
      have bodyEq := congrArg List.toArray (storesOfOps_eq _ _ found)
      have armsEq := congrArg List.toArray armsEq
      simp at bodyEq armsEq
      change entry = 0 at entryEq
      change slots = 2 at slotsEq
      rw [entryEq, slotsEq, armsEq, bodyEq]
      rfl
    · contradiction

/-- Select the checked specialization from an FMIR program. The output bank
uses canonical claim wires, so no untrusted data is needed for witness generation. -/
@[expose] public def lowerProgram {n : Nat} (before : Vector (Expression (F p)) n)
    (candidate : Fmir.Program) : Option (Circuit (F p) Unit × Vector (Expression (F p)) n) := do
  let stores ← storesOf candidate
  let claim := claimsFor before stores
  let c ← lower before stores claim
  some (c, claim (Fin.last stores.length))

/-- The generated circuit balances and its output bank is exactly the bank
returned by the original FMIR program, relative to the input wires. -/
public theorem lowerProgram_correct {n : Nat} (before : Vector (Expression (F p)) n)
    (candidate : Fmir.Program) {c : Circuit (F p) Unit} {out : Vector (Expression (F p)) n}
    (lowered : lowerProgram before candidate = some (c, out)) (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((c.operations offset).interactionValues env) ∧
      Fmir.exec candidate 1 [] (DenseBank.decode (before.map (Expression.eval env))) =
        .ret [] (DenseBank.decode (out.map (Expression.eval env))) := by
  unfold lowerProgram at lowered
  cases found : storesOf candidate with
  | none => simp [found] at lowered
  | some stores =>
    cases checked : lower before stores (claimsFor before stores) with
    | none => simp [found, checked] at lowered
    | some chosen =>
      simp [found, checked] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      have balance := lower_balanced before stores checked env offset
      rw [storesOf_eq found]
      exact ⟨balance, lower_exec before stores _ checked env offset balance⟩

end Revold.CleanLowering.StaticStores
