module

public import Clean.Gadgets.Conditional
public import Clean.Gadgets.IsZero
public import Revold.Circuit.BankChannel
public import Revold.Circuit.CompiledClock

set_option autoImplicit false

namespace Revold.CleanLowering.GuardedStore

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- A normalized i32 guard, a byte bank, and the word to store. -/
public abbrev Ports (n : Nat) := ProvablePair U32 (DenseBank.Ports n)

/-- Select the unchanged bank when the guard is zero. The speculative
wire expressions do not emit interactions or constrain the inactive bank. -/
@[expose] public def main {n : Nat} (addr : Nat) (input : Var (Ports n) (F p)) :
    Circuit (F p) (Var (fields n) (F p)) := do
  let zero ← Gadgets.IsZero.circuit (M := U32) input.1
  Gadgets.Conditional.circuit (M := fields n)
    ⟨zero, input.2.1, DenseBank.write input.2.1 addr input.2.2⟩

omit [Fact (p > 512)] in
private theorem eval_word (env : Environment (F p)) (word : Var U32 (F p)) :
    word.map (Expression.eval env) = eval env word := by
  cases word with
  | mk a b c d => exact (U32.eval_of_literal env a b c d).symm

omit [Fact (p > 512)] in
private theorem zero_iff (word : U32 (F p)) (valid : word.Normalized) :
    Addition32.decode word = 0 ↔ word = 0 := by
  rw [← UInt32.toNat_inj, Addition32.decode_toNat _ valid]
  exact (U32.value_zero_iff_zero valid).trans (by rw [U32.value_zero])

omit [Fact (p > 512)] in
private theorem bit_of_test (test : Prop) [Decidable test] {z : F p}
    (h : z = if test then 1 else 0) : IsBool z := by
  rw [h]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

@[expose] public def circuit (n addr : Nat) : FormalCircuit (F p) (Ports n) (fields n) where
  main := main addr
  Assumptions input := input.1.Normalized ∧ DenseBank.BankBytes input.2.1 ∧ input.2.2.Normalized
  Spec input out := out = if Addition32.decode input.1 = 0 then input.2.1
    else DenseBank.write input.2.1 addr input.2.2
  soundness := by
    unfold main
    circuit_proof_start [Gadgets.IsZero.circuit, Gadgets.Conditional.circuit]
    have guard : eval env input_var.1 = input.1 := congrArg Prod.fst h_input
    have bank : input_var.2.1.map (Expression.eval env) = input.2.1 :=
      congrArg (fun x => x.2.1) h_input
    have word := (eval_word env input_var.2.2).trans (congrArg (fun x => x.2.2) h_input)
    obtain ⟨test, choose⟩ := h_holds
    have z := test trivial
    change _ = (if eval env input_var.1 = (0 : U32 (F p)) then 1 else 0) at z
    rw [guard] at z
    have selected := choose (bit_of_test (input.1 = 0) z)
    simp only [z, DenseBank.map_write, bank, word] at selected
    have zeros := zero_iff input.1 h_assumptions.1
    by_cases h : input.1 = 0
    · rw [ite_eq_left (zeros.mpr h)]
      simpa only [h, ite_true] using selected
    · have hn : Addition32.decode input.1 ≠ 0 := fun eq => h (zeros.mp eq)
      simpa [h, hn] using selected
  completeness := by
    unfold main
    circuit_proof_start [Gadgets.IsZero.circuit, Gadgets.Conditional.circuit]
    have z := h_env.1 trivial
    change _ = (if eval env.toEnvironment input_var.1 = (0 : U32 (F p)) then 1 else 0) at z
    exact ⟨trivial, bit_of_test _ z⟩

/-- A guarded store preserves normalization and produces exactly
unchanged memory or the corresponding SMIR write. -/
public theorem memory_of_spec {n addr : Nat} (input : Ports n (F p)) (out : Vector (F p) n)
    (valid : (circuit n addr).Assumptions input) (spec : (circuit n addr).Spec input out) :
    DenseBank.BankBytes out ∧ DenseBank.decode out =
      if Addition32.decode input.1 = 0 then DenseBank.decode input.2.1
      else Smir.writeU32Le (DenseBank.decode input.2.1) addr (Addition32.decode input.2.2) := by
  change out = (if Addition32.decode input.1 = 0 then _ else _) at spec
  by_cases h : Addition32.decode input.1 = 0
  · rw [ite_eq_left h] at spec ⊢
    subst out
    exact ⟨valid.2.1, rfl⟩
  · rw [ite_eq_right h] at spec ⊢
    subst out
    exact ⟨DenseBank.write_normalized _ _ _ valid.2.1 valid.2.2,
      DenseBank.decode_write _ _ _ valid.2.2⟩

omit [Fact p.Prime] [Fact (p > 512)] in
/-- The nonzero arm stores argument 1; the zero arm returns without a write. -/
@[expose] public def program (addr : Nat) : Fmir.Program :=
  ⟨0, 3, #[⟨[], #[], .branch 0 1 [] 2 []⟩,
    ⟨[], #[.store addr 2 1], .ret []⟩, ⟨[], #[], .ret []⟩]⟩

private def frame (guard word : UInt32) (mem : ByteArray) : Smir.St :=
  ⟨#[.i32 guard, .i32 word, .i32 0], mem⟩

private theorem branch_step (addr : Nat) (guard word : UInt32) (mem : ByteArray) :
    Fmir.step (program addr).arms 0 (frame guard word mem) =
      .next (if guard = 0 then 2 else 1) (frame guard word mem) := by
  change (match Smir.runInstrsFrom (frame guard word mem) #[] 0 with
    | .error reason => Fmir.Step.trap reason
    | .ok st => match st.env[0]? with
      | some (Smir.Value.i32 c) => if c != 0 then Fmir.jump (program addr).arms 1 [] st
          else Fmir.jump (program addr).arms 2 [] st
      | _ => Fmir.Step.trap .unreachable) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  change (if guard != 0 then Fmir.Step.next 1 _ else Fmir.Step.next 2 _) = _
  by_cases h : guard = 0
  · simp [h]
  · simp [bne_iff_ne.mpr h, h]

private theorem store_step (addr : Nat) (guard word : UInt32) (mem : ByteArray) :
    Fmir.step (program addr).arms 1 (frame guard word mem) =
      if addr + 4 ≤ mem.size then .ret [] (Smir.writeU32Le mem addr word) else .trap .outOfBounds := by
  change (match Smir.runInstrsFrom (frame guard word mem) #[.store addr 2 1] 0 with
    | .error reason => Fmir.Step.trap reason
    | .ok st => Fmir.Step.ret [] st.mem) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  have store : Smir.stepInstr (frame guard word mem) (.store addr 2 1) =
      if addr + 4 ≤ mem.size then Except.ok (frame guard word (Smir.writeU32Le mem addr word))
      else Except.error Smir.Trap.outOfBounds := by
    change (if 0 + addr + 4 ≤ mem.size then
      Except.ok (frame guard word (Smir.writeU32Le mem (0 + addr) word))
      else Except.error Smir.Trap.outOfBounds) = _
    simp only [Nat.zero_add]
  change (match Theorems.StraightLine.execFrom (frame guard word mem) [.store addr 2 1] with
    | .error reason => Fmir.Step.trap reason
    | .ok st => Fmir.Step.ret [] st.mem) = _
  by_cases h : addr + 4 ≤ mem.size
  · simp only [Theorems.StraightLine.execFrom, store, h, ite_true]
    rfl
  · simp only [Theorems.StraightLine.execFrom, store, h, ite_false]

private theorem skip_step (addr : Nat) (guard word : UInt32) (mem : ByteArray) :
    Fmir.step (program addr).arms 2 (frame guard word mem) = .ret [] mem := by
  change (match Smir.runInstrsFrom (frame guard word mem) #[] 0 with
    | .error reason => Fmir.Step.trap reason
    | .ok st => Fmir.Step.ret [] st.mem) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  rfl

/-- An invalid address can trap only when the store arm is selected. -/
public theorem exec (addr : Nat) (guard word : UInt32) (mem : ByteArray) :
    Fmir.exec (program addr) 2 [.i32 guard, .i32 word] mem =
      if guard = 0 then .ret [] mem
      else if addr + 4 ≤ mem.size then .ret [] (Smir.writeU32Le mem addr word)
      else .trap .outOfBounds := by
  change Fmir.run (program addr).arms 2 0 (frame guard word mem) = _
  rw [Fmir.run, branch_step]
  by_cases h : guard = 0
  · simp only [h, ite_true]
    rw [Fmir.run, skip_step]
  · simp only [h, ite_false]
    rw [Fmir.run, store_step]
    by_cases fits : addr + 4 ≤ mem.size <;> simp only [fits, ite_true, ite_false]

/-- At a checked address, the circuit exposes exactly the selected arm's
final bank. The range proof is static, not a witness assertion. -/
public theorem exec_of_spec {n addr : Nat} (fits : addr + 4 ≤ n)
    (input : Ports n (F p)) (out : Vector (F p) n)
    (valid : (circuit n addr).Assumptions input) (spec : (circuit n addr).Spec input out) :
    Fmir.exec (program addr) 2 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
      (DenseBank.decode input.2.1) = .ret [] (DenseBank.decode out) := by
  have mem := (memory_of_spec input out valid spec).2
  rw [exec, DenseBank.size_decode, ite_eq_left fits, mem]
  split <;> rfl

/-- Recognize the complete store diamond, including the operand slots and
empty return of both arms. -/
@[expose] public def offsetOf (candidate : Fmir.Program) : Option Nat :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 3, [⟨[], test, .branch 0 1 [] 2 []⟩, ⟨[], yes, .ret []⟩, ⟨[], no, .ret []⟩] =>
    match test.toList, yes.toList, no.toList with
    | [], [.store addr 2 1], [] => some addr
    | _, _, _ => none
  | _, _, _ => none

public theorem offsetOf_eq {candidate : Fmir.Program} {addr : Nat}
    (found : offsetOf candidate = some addr) : candidate = program addr := by
  cases candidate with
  | mk entry slots arms =>
    unfold offsetOf at found
    split at found
    · rename_i test yes no he hs ha
      split at found
      · rename_i off ht hy hn
        cases found
        have harms := congrArg List.toArray ha
        have htest := congrArg List.toArray ht
        have hyes := congrArg List.toArray hy
        have hno := congrArg List.toArray hn
        simp at harms htest hyes hno
        change entry = 0 at he
        change slots = 3 at hs
        rw [he, hs, harms, htest, hyes, hno]
        rfl
      · contradiction
    · contradiction

/-- Reject shapes or capacities that the in-bounds store circuit does not
implement. In particular, an invalid active address cannot silently write
only the in-bounds bytes. -/
@[expose] public def lower (n : Nat) (candidate : Fmir.Program) :
    Option (FormalCircuit (F p) (Ports n) (fields n)) := do
  let addr ← offsetOf candidate
  if addr + 4 ≤ n then some (circuit n addr) else none

public theorem lower_exec {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (fields n)}
    (lowered : lower n candidate = some c) (input : Ports n (F p)) (out : Vector (F p) n)
    (valid : c.Assumptions input) (spec : c.Spec input out) :
    DenseBank.BankBytes out ∧
      Fmir.exec candidate 2 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode input.2.1) = .ret [] (DenseBank.decode out) := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some addr =>
    by_cases fits : addr + 4 ≤ n
    · simp [found, fits] at lowered
      subst c
      rw [offsetOf_eq found]
      exact ⟨(memory_of_spec input out valid spec).1, exec_of_spec fits input out valid spec⟩
    · simp [found, fits] at lowered

/-- At the channel boundary, honest claims use the circuit's actual output
wires rather than recomputing a speculative store. -/
@[expose] public def publishedBanks {n : Nat} (c : FormalCircuit (F p) (Ports n) (fields n))
    (vars : Var (Ports n) (F p)) (start : Nat) (t : Fin 2) : Vector (Expression (F p)) n :=
  Fin.cases vars.2.1 (fun _ => c.output vars start) t

/-- Publish the input bank at epoch 0 and the selected output at epoch 1.
The consumer has separate claim wires; the unselected bank is never published. -/
@[expose] public def publish {n : Nat} (c : FormalCircuit (F p) (Ports n) (fields n))
    (vars : Var (Ports n) (F p)) (start : Nat)
    (claims : Fin 2 → Vector (Expression (F p)) n) : Circuit (F p) Unit :=
  BankChannel.timeline (publishedBanks c vars start) claims

omit [Fact (p > 512)] in
public theorem publish_iff {n : Nat} (c : FormalCircuit (F p) (Ports n) (fields n))
    (vars : Var (Ports n) (F p)) (start offset : Nat) (env : Environment (F p))
    (claims : Fin 2 → Vector (Expression (F p)) n) (epochs : 2 ≤ p) (room : 4 * n < p) :
    (Balance.multiset (F := F p)).Balanced (((publish c vars start claims).operations offset).interactionValues env) ↔
      ∀ t, (claims t).map (Expression.eval env) = (publishedBanks c vars start t).map (Expression.eval env) := by
  apply BankChannel.timeline_iff epochs (by omega)
  omega

/-- Any satisfying assignment to the checked store circuit and its channel
consumers gives the exact FMIR result, including the entire final bank. -/
public theorem published_exec {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (fields n)} (lowered : lower n candidate = some c)
    (vars : Var (Ports n) (F p)) (start offset : Nat) (env : Environment (F p))
    (input : Ports n (F p)) (bound : eval env vars = input) (valid : c.Assumptions input)
    (holds : ConstraintsHold.Soundness env ((c.main vars).operations start))
    (claims : Fin 2 → Vector (Expression (F p)) n) (room : 4 * n < p)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((publish c vars start claims).operations offset).interactionValues env)) :
    let initial := (claims 0).map (Expression.eval env)
    let final := (claims 1).map (Expression.eval env)
    DenseBank.BankBytes final ∧
      Fmir.exec candidate 2 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode initial) = .ret [] (DenseBank.decode final) := by
  have matching := (publish_iff c vars start offset env claims (by have := (Fact.out : p > 512); omega) room).mp balanced
  have initial : (claims 0).map (Expression.eval env) = input.2.1 := by
    have h := matching 0
    change _ = vars.2.1.map (Expression.eval env) at h
    rw [h]
    simpa only [circuit_norm] using congrArg (fun x : Ports n (F p) => x.2.1) bound
  have final : (claims 1).map (Expression.eval env) = eval env (c.output vars start) := by
    have h := matching 1
    change _ = (c.output vars start).map (Expression.eval env) at h
    simpa only [circuit_norm] using h
  have spec := (c.soundness start env vars input bound valid holds).1
  dsimp only
  rw [initial, final]
  exact lower_exec lowered input _ valid spec

/-- Clean's witness interpreter satisfies the store constraints. Publishing
matching claims then balances, and the claimed bank is the FMIR result.
The claim wiring is explicit; this does not prove a Rust witness generator. -/
public theorem published_witness {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (fields n)} (lowered : lower n candidate = some c)
    (vars : Var (Ports n) (F p)) (input : Ports n (F p)) (hint : ProverHint (F p))
    (init : Array (F p)) (computableWits : (c.main vars).ComputableWitnesses init.size)
    (valid : c.Assumptions input) (room : 4 * n < p)
    (reads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars))
    (seed : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment vars = input) :
    let start := init.size
    let env := (ProverEnvironment.fromArray ((c.main vars).witgen hint init) (fun _ _ => #[]) hint).toEnvironment
    let claims := publishedBanks c vars start
    ((c.main vars).operations start).ConstraintsHold env ∧
      (Balance.multiset (F := F p)).Balanced (((publish c vars start claims).operations start).interactionValues env) ∧
      Fmir.exec candidate 2 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode ((claims 0).map (Expression.eval env))) =
        .ret [] (DenseBank.decode ((claims 1).map (Expression.eval env))) := by
  have bound := CompiledClock.witgen_preserves_input (c.main vars) vars input hint init reads seed
  obtain ⟨constraints, spec⟩ := CompiledClock.witness_correct c vars input hint init computableWits valid bound
  obtain ⟨_, ran⟩ := lower_exec lowered input _ valid spec
  dsimp only
  refine ⟨constraints, ?_, ?_⟩
  · exact (publish_iff c vars init.size init.size _ _ (by have := (Fact.out : p > 512); omega) room).mpr
      (fun _ => rfl)
  · have initial := congrArg (fun x : Ports n (F p) => x.2.1) bound
    simp only [circuit_norm] at initial ran
    change Fmir.exec candidate 2 _ (DenseBank.decode (vars.2.1.map (Expression.eval _))) =
      .ret [] (DenseBank.decode ((c.output vars init.size).map (Expression.eval _)))
    rw [initial]
    exact ran

omit [Fact (p > 512)] in
/-- In the packed layout, the zero tests read the seed's guard limbs.
Each boolean witness then reads its own earlier inverse witness. -/
public theorem computable (n addr : Nat) : ((circuit (p := p) n addr).main
    (varFromOffset (Ports n) 0)).ComputableWitnesses (size (Ports n)) := by
  intro env other
  simp only [Circuit.operations, Operations.ComputableWitnesses, circuit, main,
    circuit_norm, Gadgets.IsZero.circuit, Gadgets.IsZero.main,
    Operations.forAllFlat, FormalCircuit.toSubcircuit, Gadgets.Conditional.main]
  constructor
  · rw [Operations.forAll_toFlat_iff]
    unfold Operations.forAllFlat
    rw [Circuit.foldlRange.forAll]
    intro i
    simp only [circuit_norm, Gadgets.IsZeroField.circuit, Operations.toFlat, FlatOperation.forAll]
    have limb (k : Nat) (hk : 4 ≤ k) (same : ProverEnvironment.AgreesBelow k env other) :
        Expression.eval env.toEnvironment (toElements (M := U32) (varFromOffset U32 0))[i.val] =
          Expression.eval other.toEnvironment (toElements (M := U32) (varFromOffset U32 0))[i.val] := by
      have reads := CompiledClock.input_reads (F := F p) (Input := U32) 0 k (by exact hk)
      have eq := reads env other same
      dsimp only at eq
      rw [ProvableType.getElem_eval_toElements, ProvableType.getElem_eval_toElements, eq]
    refine ⟨?_, ?_, ?_⟩
    · intro agree
      have same := limb _ (by omega) agree
      have invEq {x y : F p} (dx : Decidable (x = 0)) (dy : Decidable (y = 0)) (h : x = y) :
          (if @decide (x = 0) dx = true then (0 : F p) else x⁻¹) =
            (if @decide (y = 0) dy = true then (0 : F p) else y⁻¹) := by
        subst y
        rw [Subsingleton.elim dx dy]
      exact congrArg (fun x : F p => #[x]) (invEq _ _ same)
    · intro agree
      rw [limb _ (by omega) agree, agree _ (by omega)]
    · simp [FormalAssertion.toSubcircuit, Gadgets.Equality.main, circuit_norm, Operations.toFlat,
        FlatOperation.forAll, Circuit.forEach]
  · trivial

omit [Fact (p > 512)] in
/-- Successful lowering supplies the dependency proof for the actual circuit. -/
public theorem lower_computable {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (fields n)} (lowered : lower n candidate = some c) :
    (c.main (varFromOffset (Ports n) 0)).ComputableWitnesses (size (Ports n)) := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some addr =>
    by_cases fits : addr + 4 ≤ n
    · simp [found, fits] at lowered
      subst c
      exact computable n addr
    · simp [found, fits] at lowered

/-- For canonical input and claim wires, witness generation is complete
without a caller-supplied proof of wire dependencies or input binding. -/
public theorem packed_witness {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (fields n)} (lowered : lower n candidate = some c)
    (input : Ports n (F p)) (hint : ProverHint (F p)) (valid : c.Assumptions input) (room : 4 * n < p) :
    let vars : Var (Ports n) (F p) := varFromOffset (Ports n) 0
    let start := size (Ports n)
    let env := (CompiledClock.witgenInput c hint input).toEnvironment
    let claims := publishedBanks c vars start
    ((c.main vars).operations start).ConstraintsHold env ∧
      (Balance.multiset (F := F p)).Balanced (((publish c vars start claims).operations start).interactionValues env) ∧
      Fmir.exec candidate 2 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode input.2.1) = .ret [] (DenseBank.decode ((claims 1).map (Expression.eval env))) := by
  let vars : Var (Ports n) (F p) := varFromOffset (Ports n) 0
  let start := size (Ports n)
  obtain ⟨_, constraints, spec⟩ := CompiledClock.witgenInput_correct c hint input
    (lower_computable lowered) valid
  refine ⟨constraints, ?_, ?_⟩
  · exact (publish_iff c vars start start _ _ (by have := (Fact.out : p > 512); omega) room).mpr (fun _ => rfl)
  · obtain ⟨_, ran⟩ := lower_exec lowered input _ valid spec
    let env := (CompiledClock.witgenInput c hint input).toEnvironment
    change Fmir.exec candidate 2 _ _ = .ret []
      (DenseBank.decode (Vector.map (Expression.eval env) (c.output vars start)))
    simpa only [circuit_norm, vars, start, env] using ran

end Revold.CleanLowering.GuardedStore
