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

private theorem eval_push {n : Nat} (env : Environment (F p))
    (bank : Vector (Expression (F p)) n) (epoch : F p) :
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

private theorem eval_pull {n : Nat} (env : Environment (F p))
    (bank : Vector (Expression (F p)) n) (epoch : F p) :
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

/-- Relate actual emitted Clean interactions to the two canonical snapshots.
The equation holds for every assignment, including false read claims. -/
public theorem interaction_values {n : Nat} (env : Environment (F p)) (offset addr : Nat)
    (before : Vector (Expression (F p)) n) (word : U32 (Expression (F p)))
    (oldClaim newClaim : Vector (Expression (F p)) n) :
    ((main addr before word oldClaim newClaim).operations offset).interactionValues env =
      supply 0 (before.map (Expression.eval env)) ++
      supply 1 ((DenseBank.write before addr word).map (Expression.eval env)) ++
      (demands 0 (oldClaim.map (Expression.eval env)) ++ demands 1 (newClaim.map (Expression.eval env))) := by
  have interactions (f : Message (Expression (F p)) → AbstractInteraction (F p)) (ms : List _) :
      Operations.interactions (ms.map (fun m => Operation.interact (f m))) = ms.map f := by
    simpa only [List.map_map, Function.comp_def] using interactions_map (ms.map f)
  simp only [main, Circuit.operations, Operations.interactionValues, Operations.interactions_append,
    interactions, List.map_append, eval_push, eval_pull]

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

section Timeline

variable {k n : Nat}

@[expose] public def atEach (f : Fin k → List (Interaction (F p))) : List (Interaction (F p)) :=
  (List.ofFn f).flatten

omit [Fact p.Prime] in
private theorem mem_atEach {f : Fin k → List (Interaction (F p))} {i : Interaction (F p)} :
    i ∈ atEach f ↔ ∃ t, i ∈ f t := by
  simp only [atEach, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, hi⟩
    exact ⟨t, hi⟩
  · rintro ⟨t, hi⟩
    exact ⟨f t, ⟨t, rfl⟩, hi⟩

omit [Fact p.Prime] in
private theorem length_atEach (f : Fin k → List (Interaction (F p)))
    (len : ∀ t, (f t).length = n) : (atEach f).length = k * n := by
  simp only [atEach, List.length_flatten, List.map_ofFn, Function.comp_def, len,
    List.ofFn_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

private theorem active_atEach (f : Fin k → List (Interaction (F p))) (dir : Channel.Direction) :
    activeMessages (atEach f) dir = (List.ofFn fun t => activeMessages (f t) dir).flatten := by
  have general (xs : List (List (Interaction (F p)))) :
      activeMessages xs.flatten dir = (xs.map fun is => activeMessages is dir).flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatten_cons, List.map_cons, active_append, ih]
  rw [atEach, general, List.map_ofFn]
  rfl

/-- Natural epoch and address keys do not alias in the field. Every byte of
an arbitrary claimed snapshot must match the producer at that epoch. -/
public theorem snapshots_iff (epochs : k ≤ p) (capacity : n ≤ p) (room : 2 * (k * n) < p)
    (bank claim : Fin k → Vector (F p) n) :
    (Balance.multiset (F := F p)).Balanced
        (atEach (fun t => supply t.val (bank t)) ++ atEach (fun t => demands t.val (claim t))) ↔
      claim = bank := by
  constructor
  · intro h
    have balanced := (Balance.multiset (F := F p)).balancedInteractions_of_balanced _ h
    funext t
    apply Vector.ext
    intro a ha
    let r := demand (t.val : F p) (a : F p) (claim t)[a]
    have requested : r ∈ atEach (fun t => demands t.val (claim t)) :=
      mem_atEach.mpr ⟨t, List.mem_ofFn.mpr ⟨⟨a, ha⟩, rfl⟩⟩
    obtain ⟨b, hb, same, push⟩ := balanced.exists_push_of_pull r
      (List.mem_append_right _ requested) ⟨rfl, rfl⟩
    rcases List.mem_append.mp hb with producer | reader
    · obtain ⟨u, uMem⟩ := mem_atEach.mp producer
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp uMem
      have eq : ((u.val : F p), ((i.val : F p), (bank u)[i.val])) =
          ((t.val : F p), ((a : F p), (claim t)[a])) :=
        message_injective ((congrArg Interaction.msg hi).trans same)
      have time : u = t := by
        apply Fin.ext
        have key := congrArg (fun m : Message (F p) => ZMod.val m.1) eq
        simpa only [ZMod.val_cast_of_lt (u.isLt.trans_le epochs),
          ZMod.val_cast_of_lt (t.isLt.trans_le epochs)] using key
      have index : i.val = a := by
        have key := congrArg (fun m : Message (F p) => ZMod.val m.2.1) eq
        simpa only [ZMod.val_cast_of_lt (i.isLt.trans_le capacity),
          ZMod.val_cast_of_lt (ha.trans_le capacity)] using key
      subst u
      have value := congrArg (fun m : Message (F p) => m.2.2) eq
      exact (show (bank t)[i.val] = (claim t)[a] from value).symm.trans
        (congrArg (fun j : Fin n => (bank t)[j.val]) (Fin.ext (a := i) (b := ⟨a, ha⟩) index))
    · obtain ⟨u, hu⟩ := mem_atEach.mp reader
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hu
      exact (push.2 rfl rfl).elim
  · rintro rfl
    change _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, length_atEach (fun t => supply t.val (claim t)) (fun _ => List.length_ofFn),
        length_atEach (fun t => demands t.val (claim t)) (fun _ => List.length_ofFn)]
      simpa [FiniteField.size, Nat.two_mul] using room
    · intro b hb
      rcases List.mem_append.mp hb with h | h <;>
        obtain ⟨_, h⟩ := mem_atEach.mp h <;>
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h <;> exact Or.inr rfl
    · simp only [active_append, active_atEach, active_supply, active_demands,
        Channel.Direction.push_eq_pull_iff, Channel.Direction.pull_eq_push_iff, ite_false, ite_true,
        List.ofFn_const, List.flatten_replicate_nil, List.nil_append, List.append_nil]
      exact List.Perm.refl _

/-- Emit every version with constant epoch and address keys. The producer
and consumer use separate wires; balance is what equates them. -/
@[expose] public def timeline (bank claim : Fin k → Vector (Expression (F p)) n) : Circuit (F p) Unit :=
  fun _ =>
    let push := fun m => Operation.interact (channel.pushed m).toRaw
    let pull := fun m => Operation.interact (channel.pulled m).toRaw
    ((), (List.ofFn fun t => (messages (t.val : F p) (bank t)).map push).flatten ++
      (List.ofFn fun t => (messages (t.val : F p) (claim t)).map pull).flatten)

private theorem values_flatten (env : Environment (F p)) (ops : List (Operations (F p))) :
    Operations.interactionValues ops.flatten env = (ops.map fun is => is.interactionValues env).flatten := by
  induction ops with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.map_cons, Operations.interactionValues,
      Operations.interactions_append, List.map_append] at ih ⊢
    rw [ih]

private theorem values_map (env : Environment (F p)) (f : Message (Expression (F p)) → AbstractInteraction (F p))
    (ms : List (Message (Expression (F p)))) :
    Operations.interactionValues (ms.map fun m => Operation.interact (f m)) env =
      (ms.map f).map (AbstractInteraction.eval env) := by
  simpa only [Operations.interactionValues, List.map_map, Function.comp_def] using
    congrArg (List.map (AbstractInteraction.eval env)) (interactions_map (ms.map f))

/-- Exact balance characterization at the emitted Clean interactions. -/
public theorem timeline_iff (epochs : k ≤ p) (capacity : n ≤ p) (room : 2 * (k * n) < p)
    (env : Environment (F p)) (offset : Nat)
    (bank claim : Fin k → Vector (Expression (F p)) n) :
    (Balance.multiset (F := F p)).Balanced (((timeline bank claim).operations offset).interactionValues env) ↔
      ∀ t, (claim t).map (Expression.eval env) = (bank t).map (Expression.eval env) := by
  have append (a b : Operations (F p)) : (a ++ b).interactionValues env =
      a.interactionValues env ++ b.interactionValues env := by
    simp only [Operations.interactionValues, Operations.interactions_append, List.map_append]
  simp only [timeline, Circuit.operations, append, values_flatten, List.map_ofFn, Function.comp_def,
    values_map, eval_push, eval_pull]
  exact (snapshots_iff epochs capacity room _ _).trans ⟨fun h t => congrFun h t, fun h => funext h⟩

/-- The channel has no external prover-data guarantees. Its reads are
checked by balance, not by assuming a lookup table is correct. -/
public theorem timeline_guarantees (env : Environment (F p)) (offset : Nat)
    (bank claim : Fin k → Vector (Expression (F p)) n) :
    ((timeline bank claim).operations offset).FullGuarantees env := by
  have flatten (xs : List (Operations (F p)))
      (good : ∀ ops ∈ xs, ops.FullGuarantees env) : Operations.FullGuarantees env xs.flatten := by
    induction xs with
    | nil => simp [Operations.FullGuarantees, Operations.interactions_nil]
    | cons ops rest ih =>
      intro i hi
      rw [List.flatten_cons, Operations.interactions_append] at hi
      rcases List.mem_append.mp hi with h | h
      · exact good ops List.mem_cons_self i h
      · exact ih (fun a ha => good a (List.mem_cons_of_mem _ ha)) i h
  have mapped (f : Message (Expression (F p)) → ChannelInteraction channel)
      (ms : List (Message (Expression (F p)))) :
      Operations.FullGuarantees env (ms.map fun m => Operation.interact (f m).toRaw) := by
    intro i hi
    have eq : Operations.interactions (ms.map fun m => Operation.interact (f m).toRaw) =
        ms.map (fun m => (f m).toRaw) := by
      simpa only [List.map_map, Function.comp_def] using interactions_map (ms.map fun m => (f m).toRaw)
    rw [eq] at hi
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hi
    exact (ChannelInteraction.toRaw_guarantees env (f m)).mpr (fun _ _ => trivial)
  have each (f : Message (Expression (F p)) → ChannelInteraction channel)
      (snap : Fin k → Vector (Expression (F p)) n) :
      Operations.FullGuarantees env ((List.ofFn fun t => (messages (t.val : F p) (snap t)).map
        (fun m => Operation.interact (f m).toRaw)).flatten) := by
    apply flatten
    intro ops ho i hi
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ho
    exact mapped f (messages t.val (snap t)) i hi
  intro i hi
  simp only [timeline, Circuit.operations, Operations.interactions_append] at hi
  rcases List.mem_append.mp hi with h | h
  · exact each channel.pushed bank i h
  · exact each channel.pulled claim i h

/-- A timeline contributes no witness slots or subcircuits. -/
public theorem timeline_frame (offset : Nat) (bank claim : Fin k → Vector (Expression (F p)) n) :
    ((timeline bank claim).operations offset).localLength = 0 ∧
      ((timeline bank claim).operations offset).SubcircuitsConsistent offset ∧
      (∀ env : ProverEnvironment (F p), ConstraintsHold.Completeness env ((timeline bank claim).operations offset)) ∧
      (timeline bank claim).ComputableWitnesses offset := by
  have mapped (xs : List (AbstractInteraction (F p))) :
      Operations.localLength (xs.map Operation.interact) = 0 ∧
      Operations.SubcircuitsConsistent offset (xs.map Operation.interact) ∧
      (∀ env other, Operations.ComputableWitnesses (xs.map Operation.interact) offset env other) := by
    induction xs with
    | nil => exact ⟨rfl, trivial, fun _ _ => trivial⟩
    | cons i xs ih =>
      simpa only [List.map_cons, Operations.localLength, Operations.SubcircuitsConsistent,
        Operations.ComputableWitnesses, Operations.forAllFlat, Operations.forAll, true_and] using ih
  let ps := (List.ofFn fun t => (messages (t.val : F p) (bank t)).map (fun m => (channel.pushed m).toRaw)).flatten
  let qs := (List.ofFn fun t => (messages (t.val : F p) (claim t)).map (fun m => (channel.pulled m).toRaw)).flatten
  have ops : (timeline bank claim).operations offset = (ps ++ qs).map Operation.interact := by
    simp only [timeline, Circuit.operations, ps, qs, List.map_append, List.map_flatten, List.map_ofFn,
      List.map_map, Function.comp_def]
  have good := timeline_guarantees (bank := bank) (claim := claim) (offset := offset)
  rw [ops] at good ⊢
  refine ⟨(mapped _).1, (mapped _).2.1, (fun env => ?_), ?_⟩
  swap
  · unfold Circuit.ComputableWitnesses
    rw [ops]
    exact (mapped _).2.2
  generalize ps ++ qs = xs at good ⊢
  specialize good env.toEnvironment
  induction xs with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.map_cons, ConstraintsHold.Completeness, Operations.forAllNoOffset,
      Operations.FullGuarantees, Operations.interactions_interact, List.mem_cons, forall_eq_or_imp] at good ⊢
    exact ⟨good.1, ih good.2⟩

end Timeline

/-- Epoch zero is the incoming bank. Each later epoch applies one more
store in order, including overlapping and unaligned writes. -/
@[expose] public def snapshots {α : Type} {n : Nat} (before : Vector α n) :
    (stores : List (Nat × U32 α)) → Fin (stores.length + 1) → Vector α n
  | [], _ => before
  | (addr, word) :: rest, t => Fin.cases before (snapshots (DenseBank.write before addr word) rest) t

public theorem map_snapshots {α β : Type} {n : Nat} (f : α → β) (before : Vector α n)
    (stores : List (Nat × U32 α)) (t : Fin (stores.length + 1)) :
    (snapshots before stores t).map f =
      snapshots (before.map f) (stores.map fun (addr, word) => (addr, word.map f))
        ⟨t.val, by simpa using t.isLt⟩ := by
  induction stores generalizing before with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨addr, word⟩ := entry
    refine Fin.cases ?_ (fun i => ?_) t
    · rfl
    · change (snapshots (DenseBank.write before addr word) rest i).map f =
        snapshots (DenseBank.write (before.map f) addr (word.map f))
          (rest.map fun (a, w) => (a, w.map f)) ⟨i.val, by simpa using i.isLt⟩
      rw [ih, DenseBank.map_write]

variable [Fact (p > 512)]

/-- Reference little-endian byte semantics for a sequence of word stores. -/
@[expose] public def memoryAt (before : ByteArray) :
    (stores : List (Nat × UInt32)) → Fin (stores.length + 1) → ByteArray
  | [], _ => before
  | (addr, word) :: rest, t => Fin.cases before (memoryAt (Smir.writeU32Le before addr word) rest) t

public theorem decode_snapshots {n : Nat} (before : Vector (F p) n)
    (stores : List (Nat × U32 (F p))) (t : Fin (stores.length + 1))
    (valid : ∀ s ∈ stores, s.2.Normalized) :
    DenseBank.decode (snapshots before stores t) =
      memoryAt (DenseBank.decode before) (stores.map fun (addr, word) => (addr, Addition32.decode word))
        ⟨t.val, by simpa using t.isLt⟩ := by
  induction stores generalizing before with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨addr, word⟩ := entry
    refine Fin.cases ?_ (fun i => ?_) t
    · rfl
    · change DenseBank.decode (snapshots (DenseBank.write before addr word) rest i) =
        memoryAt (Smir.writeU32Le (DenseBank.decode before) addr (Addition32.decode word))
          (rest.map fun (a, w) => (a, Addition32.decode w)) ⟨i.val, by simpa using i.isLt⟩
      rw [ih _ _ (fun s h => valid s (List.mem_cons_of_mem _ h)),
        DenseBank.decode_write _ _ _ (valid _ List.mem_cons_self)]

/-- Balanced claims from an entire static store sequence agree with SMIR
byte writes, from the original bank through the last store. The producer
snapshots are computed from the input wires, not from any claimed reads. -/
public theorem timeline_memory {n : Nat} (env : Environment (F p)) (offset : Nat)
    (before : Vector (Expression (F p)) n) (stores : List (Nat × U32 (Expression (F p))))
    (claim : Fin (stores.length + 1) → Vector (Expression (F p)) n)
    (epochs : stores.length + 1 ≤ p) (capacity : n ≤ p) (room : 2 * ((stores.length + 1) * n) < p)
    (valid : ∀ s ∈ stores, (s.2.map (Expression.eval env)).Normalized)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((timeline (snapshots before stores) claim).operations offset).interactionValues env))
    (t : Fin (stores.length + 1)) :
    DenseBank.decode ((claim t).map (Expression.eval env)) =
      memoryAt (DenseBank.decode (before.map (Expression.eval env)))
        (stores.map fun (a, w) => (a, Addition32.decode (w.map (Expression.eval env))))
        ⟨t.val, by simpa using t.isLt⟩ := by
  let evaluated := stores.map fun (a, w) => (a, w.map (Expression.eval env))
  have norm : ∀ s ∈ evaluated, s.2.Normalized := by
    intro s hs
    obtain ⟨⟨addr, word⟩, h, rfl⟩ := List.mem_map.mp hs
    exact valid (addr, word) h
  have eq := (timeline_iff epochs capacity room env offset (snapshots before stores) claim).mp balanced t
  rw [eq, map_snapshots]
  have decoded := decode_snapshots (before.map (Expression.eval env)) evaluated
    ⟨t.val, by simpa [evaluated] using t.isLt⟩ norm
  have storesEq : (evaluated.map fun (a, w) => (a, Addition32.decode w)) =
      stores.map (fun (a, w) => (a, Addition32.decode (w.map (Expression.eval env)))) := by
    dsimp only [evaluated]
    rw [List.map_map]
    rfl
  have congrAt (mem : ByteArray) {as bs : List (Nat × UInt32)} (h : as = bs)
      (i : Fin (as.length + 1)) (j : Fin (bs.length + 1)) (key : i.val = j.val) :
      memoryAt mem as i = memoryAt mem bs j := by
    subst bs
    rw [Fin.ext key]
  exact decoded.trans (congrAt _ storesEq _ _ rfl)

omit [Fact p.Prime] [Fact (p > 512)] in
private theorem snapshots_normalized {n : Nat} (before : Vector (F p) n)
    (stores : List (Nat × U32 (F p))) (t : Fin (stores.length + 1))
    (initial : DenseBank.BankBytes before) (valid : ∀ s ∈ stores, s.2.Normalized) :
    DenseBank.BankBytes (snapshots before stores t) := by
  induction stores generalizing before with
  | nil => exact initial
  | cons s rest ih =>
    obtain ⟨addr, word⟩ := s
    refine Fin.cases initial (fun i => ?_) t
    exact ih _ i (DenseBank.write_normalized before addr word initial (valid _ List.mem_cons_self))
      (fun s h => valid s (List.mem_cons_of_mem _ h))

/-- Read any in-bounds word from a balanced snapshot, including words whose
bytes came from different stores. The read observes exactly that epoch. -/
public theorem timeline_load {n : Nat} (env : Environment (F p)) (offset : Nat)
    (before : Vector (Expression (F p)) n) (stores : List (Nat × U32 (Expression (F p))))
    (claim : Fin (stores.length + 1) → Vector (Expression (F p)) n)
    (epochs : stores.length + 1 ≤ p) (capacity : n ≤ p) (room : 2 * ((stores.length + 1) * n) < p)
    (initial : DenseBank.BankBytes (before.map (Expression.eval env)))
    (valid : ∀ s ∈ stores, (s.2.map (Expression.eval env)).Normalized)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((timeline (snapshots before stores) claim).operations offset).interactionValues env))
    (t : Fin (stores.length + 1)) (addr : Nat) (fits : addr + 4 ≤ n) :
    let loaded := (DenseBank.read (claim t) addr fits).map (Expression.eval env)
    loaded.Normalized ∧ Addition32.decode loaded =
      Smir.readU32Le (memoryAt (DenseBank.decode (before.map (Expression.eval env)))
        (stores.map fun (a, w) => (a, Addition32.decode (w.map (Expression.eval env))))
        ⟨t.val, by simpa using t.isLt⟩) addr := by
  have equal := (timeline_iff epochs capacity room env offset (snapshots before stores) claim).mp balanced t
  have normalized : DenseBank.BankBytes ((claim t).map (Expression.eval env)) := by
    rw [equal, map_snapshots]
    apply snapshots_normalized _ _ _ initial
    intro s hs
    obtain ⟨⟨a, w⟩, h, rfl⟩ := List.mem_map.mp hs
    exact valid (a, w) h
  have memory := timeline_memory env offset before stores claim epochs capacity room valid balanced t
  dsimp only
  rw [DenseBank.map_read]
  exact ⟨DenseBank.read_normalized _ _ fits normalized,
    (DenseBank.decode_read _ _ fits normalized).trans (congrArg (fun mem => Smir.readU32Le mem addr) memory)⟩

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
