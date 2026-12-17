module

public import Clean.Air.Balance
public import Revold.Circuit.DenseBank

set_option autoImplicit false

namespace Revold.CleanLowering.BankChannel

variable {p : Nat} [Fact p.Prime]

/-- Each message names a bank version and byte address. This channel carries
no prover-data guarantee: read correctness is derived from actual balance
against the producer's messages, not assumed from a supplied table. -/
public abbrev Message := ProvablePair field (ProvablePair field field)

@[expose] public def channel : Channel (F p) Message where
  name := "revold.bank.byte"
  Guarantees _ _ := True

/-- The byte provider's output at a fixed bank version. Addresses are assigned
by position; the prover does not choose keys independently of bank contents. -/
@[expose] public def supply {n : Nat} (epoch : F p) (bank : Vector (F p) n) : List (Interaction (F p)) :=
  List.ofFn fun i : Fin n => channel.pushedValue (epoch, (i.val, bank[i.val]))

@[expose] public def demand (epoch address byte : F p) : Interaction (F p) :=
  channel.pulledValue (epoch, (address, byte))

omit [Fact p.Prime] in
private theorem message_injective {a b : Message (F p)}
    (eq : (toElements a).toArray = (toElements b).toArray) : a = b := by
  have vec : toElements a = toElements b := Vector.toArray_inj.mp eq
  simpa only [ProvableType.fromElements_toElements] using congrArg (fromElements (M := Message)) vec

/-- A unit pull cannot choose its own byte. This theorem allows arbitrary
read messages, including other versions' reads, but restricts the providers
at the boundary to the two canonical snapshots. -/
public theorem read_of_balance {n : Nat} (before after : Vector (F p) n) (readers : List (Interaction (F p)))
    (pulls : ∀ r ∈ readers, r.direction = .pull ∧ r.mult = 1)
    (balanced : BalancedInteractions (supply 0 before ++ supply 1 after ++ readers))
    (capacity : n ≤ p) (epoch : Bool) (addr : Fin n) (byte : F p)
    (requested : demand (if epoch then 1 else 0) (addr.val : F p) byte ∈ readers) :
    byte = if epoch then after[addr.val] else before[addr.val] := by
  let r := demand (if epoch then 1 else 0) (addr.val : F p) byte
  have hmem : r ∈ supply 0 before ++ supply 1 after ++ readers := by
    exact List.mem_append_right _ requested
  obtain ⟨b, bm, msg, push⟩ := balanced.exists_push_of_pull r hmem ⟨rfl, rfl⟩
  have match_provider (bank : Vector (F p) n) (ver : F p) (hb : b ∈ supply ver bank) :
      ver = (if epoch then 1 else 0) ∧ byte = bank[addr.val] := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
    have eq : (ver, ((i.val : F p), bank[i.val])) =
        ((if epoch then 1 else 0 : F p), ((addr.val : F p), byte)) :=
      message_injective ((congrArg Interaction.msg hi).trans msg)
    have hadd := congrArg (fun a : Message (F p) => a.2.1) eq
    have idx : i = addr := by
      apply Fin.ext
      have h := congrArg ZMod.val hadd
      simpa only [ZMod.val_cast_of_lt (Nat.lt_of_lt_of_le i.isLt capacity),
        ZMod.val_cast_of_lt (Nat.lt_of_lt_of_le addr.isLt capacity)] using h
    subst i
    exact ⟨congrArg Prod.fst eq, (congrArg (fun a : Message (F p) => a.2.2) eq).symm⟩
  rcases List.mem_append.mp bm with providers | read
  · rcases List.mem_append.mp providers with old | new
    · obtain ⟨v, h⟩ := match_provider before 0 old
      cases epoch with
      | false => exact h
      | true => exact (zero_ne_one v).elim
    · obtain ⟨v, h⟩ := match_provider after 1 new
      cases epoch with
      | false => exact (one_ne_zero v).elim
      | true => exact h
  · obtain ⟨dir, one⟩ := pulls b read
    exact (push.2 dir one).elim

/-- One channel message per byte. The same wires and static address keys
are used for both the initial snapshot and the post-store snapshot. -/
@[expose] public def messages {n : Nat} (epoch : F p) (bank : Vector (Expression (F p)) n) :
    List (Message (Expression (F p))) :=
  List.ofFn fun i : Fin n => (.const epoch, (.const (i.val : F p), bank[i.val]))

@[expose] public def demands {n : Nat} (epoch : F p) (bank : Vector (F p) n) :
    List (Interaction (F p)) :=
  List.ofFn fun i : Fin n => demand epoch i.val bank[i.val]

/-- Preallocate one push per byte of each snapshot; the post-store snapshot
is computed from the initial bank and the store word, not from the pulls.
The claimed bytes are separate wires, checked only through balance. -/
@[expose] public def main {n : Nat} (addr : Nat) (before : Vector (Expression (F p)) n)
    (word : U32 (Expression (F p))) (oldClaim newClaim : Vector (Expression (F p)) n) :
    Circuit (F p) Unit := fun _ =>
  let emit := fun m => Operation.interact (channel.pushed m).toRaw
  let pull := fun m => Operation.interact (channel.pulled m).toRaw
  ((), (messages 0 before).map emit ++ (messages 1 (DenseBank.write before addr word)).map emit ++
    ((messages 0 oldClaim).map pull ++ (messages 1 newClaim).map pull))

private theorem eval_messages {n : Nat} (env : Environment (F p)) (epoch : F p)
    (bank : Vector (Expression (F p)) n) :
    (messages epoch bank).map (fun m => eval env m) =
      List.ofFn fun i : Fin n => (epoch, ((i.val : F p), (bank.map (Expression.eval env))[i.val])) := by
  simp [messages, List.map_ofFn, circuit_norm, Function.comp_def]

private theorem interactions_map (ops : List (AbstractInteraction (F p))) :
    Operations.interactions (ops.map Operation.interact) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, Operations.interactions_interact, ih]

/-- Relate actual emitted Clean interactions to the two canonical snapshots.
The equation holds for every assignment, including false read claims. -/
public theorem interaction_values {n : Nat} (env : Environment (F p)) (offset addr : Nat)
    (before : Vector (Expression (F p)) n) (word : U32 (Expression (F p)))
    (oldClaim newClaim : Vector (Expression (F p)) n) :
    ((main addr before word oldClaim newClaim).operations offset).interactionValues env =
      supply 0 (before.map (Expression.eval env)) ++
      supply 1 ((DenseBank.write before addr word).map (Expression.eval env)) ++
      (demands 0 (oldClaim.map (Expression.eval env)) ++ demands 1 (newClaim.map (Expression.eval env))) := by
  have push (bank : Vector (Expression (F p)) n) (epoch : F p) :
      ((messages epoch bank).map (fun m => (channel.pushed m).toRaw)).map (AbstractInteraction.eval env) =
        supply epoch (bank.map (Expression.eval env)) := by
    calc
      _ = ((messages epoch bank).map (fun m => eval env m)).map channel.pushedValue := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro m _
        change (channel.pushed m).toRaw.eval env = channel.pushedValue (eval env m)
        rw [Channel.eval_pushed]
        simp only [circuit_norm]
      _ = _ := by rw [eval_messages, List.map_ofFn]; rfl
  have pull (bank : Vector (Expression (F p)) n) (epoch : F p) :
      ((messages epoch bank).map (fun m => (channel.pulled m).toRaw)).map (AbstractInteraction.eval env) =
        demands epoch (bank.map (Expression.eval env)) := by
    calc
      _ = ((messages epoch bank).map (fun m => eval env m)).map channel.pulledValue := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro m _
        change (channel.pulled m).toRaw.eval env = channel.pulledValue (eval env m)
        rw [Channel.eval_pulled]
        simp only [circuit_norm]
      _ = _ := by rw [eval_messages, List.map_ofFn]; rfl
  have interactions (f : Message (Expression (F p)) → AbstractInteraction (F p)) (ms : List _) :
      Operations.interactions (ms.map (fun m => Operation.interact (f m))) = ms.map f := by
    simpa only [List.map_map, Function.comp_def] using interactions_map (ms.map f)
  simp only [main, Circuit.operations, Operations.interactionValues, Operations.interactions_append,
    interactions, List.map_append, push, pull]

/-- All requested bytes in a snapshot come from the same version and
address. In particular, equal bytes at other addresses cannot substitute. -/
public theorem claims_of_balance {n : Nat} (capacity : n ≤ p)
    (before after oldClaim newClaim : Vector (F p) n)
    (balanced : BalancedInteractions (supply 0 before ++ supply 1 after ++
      (demands 0 oldClaim ++ demands 1 newClaim))) : oldClaim = before ∧ newClaim = after := by
  have pulls : ∀ r ∈ demands 0 oldClaim ++ demands 1 newClaim, r.direction = .pull ∧ r.mult = 1 := by
    intro r hr
    rcases List.mem_append.mp hr with h | h <;>
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h <;> exact ⟨rfl, rfl⟩
  constructor
  · apply Vector.ext
    intro i hi
    have target := read_of_balance before after _ pulls balanced capacity false ⟨i, hi⟩ oldClaim[i]
    exact target (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
  · apply Vector.ext
    intro i hi
    have target := read_of_balance before after _ pulls balanced capacity true ⟨i, hi⟩ newClaim[i]
    exact target (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))

private theorem active_supply {n : Nat} (ver : F p) (bank : Vector (F p) n)
    (dir : Channel.Direction) :
    activeMessages (supply ver bank) dir =
      if dir = .push then (supply ver bank).map Interaction.msg else [] := by
  have tags : ∀ i ∈ supply ver bank, i.direction = .push ∧ i.mult = 1 := by
    intro i hi
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hi
    exact ⟨rfl, rfl⟩
  cases dir with
  | push =>
    simp only [activeMessages, ite_true]
    apply congrArg (List.map Interaction.msg)
    apply List.filter_eq_self.mpr
    intro i hi
    simp [(tags i hi).1, (tags i hi).2]
  | pull =>
    simp only [activeMessages, Channel.Direction.pull_eq_push_iff, ite_false]
    change _ = ([] : List (Interaction (F p))).map Interaction.msg
    apply congrArg (List.map Interaction.msg)
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [(tags i hi).1]

private theorem active_demands {n : Nat} (ver : F p) (bank : Vector (F p) n)
    (dir : Channel.Direction) :
    activeMessages (demands ver bank) dir =
      if dir = .pull then (supply ver bank).map Interaction.msg else [] := by
  have tags : ∀ i ∈ demands ver bank, i.direction = .pull ∧ i.mult = 1 := by
    intro i hi
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hi
    exact ⟨rfl, rfl⟩
  cases dir with
  | push =>
    simp only [activeMessages, Channel.Direction.push_eq_pull_iff, ite_false]
    change _ = ([] : List (Interaction (F p))).map Interaction.msg
    apply congrArg (List.map Interaction.msg)
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [(tags i hi).1]
  | pull =>
    simp only [activeMessages, ite_true]
    calc
      _ = (demands ver bank).map Interaction.msg := by
        apply congrArg (List.map Interaction.msg)
        apply List.filter_eq_self.mpr
        intro i hi
        simp [(tags i hi).1, (tags i hi).2]
      _ = _ := by rw [demands, supply, List.map_ofFn, List.map_ofFn]; rfl

private theorem active_append (a b : List (Interaction (F p))) (dir : Channel.Direction) :
    activeMessages (a ++ b) dir = activeMessages a dir ++ activeMessages b dir := by
  simp only [activeMessages, List.filter_append, List.map_append]

/-- For capacity below the verifier's interaction limit, honest reads
balance exactly, and any balanced assignment determines both claims. -/
public theorem multiset_iff {n : Nat} (room : 4 * n < p)
    (before after oldClaim newClaim : Vector (F p) n) :
    (Balance.multiset (F := F p)).Balanced (supply 0 before ++ supply 1 after ++
      (demands 0 oldClaim ++ demands 1 newClaim)) ↔ oldClaim = before ∧ newClaim = after := by
  constructor
  · intro h
    exact claims_of_balance (by omega) _ _ _ _
      ((Balance.multiset (F := F p)).balancedInteractions_of_balanced _ h)
  · rintro ⟨rfl, rfl⟩
    change _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simpa [supply, demands, FiniteField.size, Nat.mul_comm, Nat.mul_succ, Nat.add_assoc] using room
    · intro i hi
      simp only [List.mem_append] at hi
      rcases hi with (h | h) | (h | h) <;>
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h <;> exact Or.inr rfl
    · simp only [active_append, active_supply, active_demands, Channel.Direction.push_eq_pull_iff,
        Channel.Direction.pull_eq_push_iff, ite_false, ite_true, List.nil_append, List.append_nil]
      exact List.Perm.refl _

/-- The verifier checks the interactions emitted by `main`, not a separate
trace supplied by the prover. The converse gives the honest read claims. -/
public theorem balance_iff {n : Nat} (room : 4 * n < p) (env : Environment (F p))
    (offset addr : Nat) (before : Vector (Expression (F p)) n) (word : U32 (Expression (F p)))
    (oldClaim newClaim : Vector (Expression (F p)) n) :
    (Balance.multiset (F := F p)).Balanced
        (((main addr before word oldClaim newClaim).operations offset).interactionValues env) ↔
      oldClaim.map (Expression.eval env) = before.map (Expression.eval env) ∧
      newClaim.map (Expression.eval env) =
        DenseBank.write (before.map (Expression.eval env)) addr (word.map (Expression.eval env)) := by
  rw [interaction_values, DenseBank.map_write]
  exact multiset_iff room _ _ _ _

variable [Fact (p > 512)]

/-- A balanced post-store snapshot is exactly the one returned by FMIR,
and the word read from it is the written word. The incoming bank is bound
by the input wires; no independently supplied initial memory is trusted. -/
public theorem exec_of_balance {n addr : Nat} (room : 4 * n < p) (fits : addr + 4 ≤ n)
    (env : Environment (F p)) (offset : Nat) (before : Vector (Expression (F p)) n)
    (word : U32 (Expression (F p))) (oldClaim newClaim : Vector (Expression (F p)) n)
    (normalized : (word.map (Expression.eval env)).Normalized)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((main addr before word oldClaim newClaim).operations offset).interactionValues env)) :
    let oldMem := DenseBank.decode (oldClaim.map (Expression.eval env))
    let newMem := DenseBank.decode (newClaim.map (Expression.eval env))
    let x := Addition32.decode (word.map (Expression.eval env))
    Fmir.exec (DenseBank.program addr) 1 [.i32 x] oldMem = .ret [.i32 x] newMem ∧
      Smir.readU32Le newMem addr = x := by
  obtain ⟨oldEq, newEq⟩ := (balance_iff room env offset addr before word oldClaim newClaim).mp balanced
  dsimp only
  rw [oldEq, newEq, DenseBank.decode_write _ _ _ normalized]
  have inBounds : addr + 4 ≤ (DenseBank.decode (before.map (Expression.eval env))).size := by
    rw [DenseBank.size_decode]
    exact fits
  exact ⟨DenseBank.exec _ _ _ inBounds, Theorems.WordStorage.read_write _ _ _ inBounds⟩

end Revold.CleanLowering.BankChannel
