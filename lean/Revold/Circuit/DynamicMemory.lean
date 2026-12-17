module

public import Revold.Circuit.DynamicStore
public import Revold.Circuit.BankChannel
public import Revold.Circuit.CompiledClock

set_option autoImplicit false

namespace Revold.CleanLowering.DynamicMemory

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)] {n : Nat}

/-- The store's actual bank wires are the sole producer for epoch one. -/
@[expose] public def banks (before after : Vector (Expression (F p)) n) :
    Fin 2 → Vector (Expression (F p)) n :=
  Fin.cases before (fun _ => after)

/-- Wire a store's input and output banks to the channel. Load consumers use
separate claim wires and must satisfy the verifier's balance check. -/
@[expose] public def transfer (store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n))
    (vars : Var (DynamicStore.Ports n) (F p)) (start : Nat)
    (claims : Fin 2 → Vector (Expression (F p)) n) : Circuit (F p) Unit :=
  BankChannel.timeline (banks vars.2.1 (store.output vars start).2) claims

/-- The evaluator stops at a store trap, irrespective of the load result. -/
@[expose] public def thenLoad (storeResult : Smir.Res) (load : Fmir.Program) (base : UInt32) : Smir.Res :=
  match storeResult with
  | .ret _ mem => Fmir.exec load 1 [.i32 base] mem
  | other => other

/-- A store followed by a load through the versioned channel has the same
observable result as executing the two checked FMIR programs in sequence.
The load is bound to epoch one, not to a separately trusted memory input.
The store flag takes precedence even if the load circuit computes a word. -/
public theorem transfer_exec {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (env : Environment (F p)) (storeStart channelStart loadStart : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (storeInput : DynamicStore.Ports n (F p))
    (loadAddress : Var U32 (F p)) (claims : Fin 2 → Vector (Expression (F p)) n)
    (bound : eval env storeVars = storeInput) (valid : store.Assumptions storeInput)
    (addressValid : (eval env loadAddress : U32 (F p)).Normalized)
    (storeHolds : ConstraintsHold.Soundness env ((store.main storeVars).operations storeStart))
    (loadHolds : ConstraintsHold.Soundness env ((load.main (loadAddress, claims 1)).operations loadStart))
    (room : 4 * n < p)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((transfer store storeVars storeStart claims).operations channelStart).interactionValues env)) :
    let s : DynamicStore.Output n (F p) := eval env (store.output storeVars storeStart)
    let l : DynamicLoad.Result (F p) := eval env (load.output (loadAddress, claims 1) loadStart)
    let base := Addition32.decode (eval env loadAddress)
    thenLoad (Fmir.exec storeProgram 1 [.i32 (Addition32.decode storeInput.1), .i32 (Addition32.decode storeInput.2.2)]
      (DenseBank.decode storeInput.2.1)) loadProgram base =
      if s.1 = 1 ∧ l.1 = 1 then .ret [.i32 (Addition32.decode l.2)] (DenseBank.decode s.2)
      else .trap .outOfBounds := by
  let s : DynamicStore.Output n (F p) := eval env (store.output storeVars storeStart)
  have sSpec := (store.soundness storeStart env storeVars storeInput bound valid storeHolds).1
  obtain ⟨bankValid, storeExec⟩ := DynamicStore.lower_exec stored storeInput s valid sSpec
  have epochs : 2 ≤ p := by have := (Fact.out : p > 512); omega
  have claimed := (BankChannel.timeline_iff epochs (by omega : n ≤ p) (by omega : 2 * (2 * n) < p)
    env channelStart (banks storeVars.2.1 (store.output storeVars storeStart).2) claims).mp balanced 1
  have after : (claims 1).map (Expression.eval env) = s.2 := by
    change _ = (store.output storeVars storeStart).2.map (Expression.eval env) at claimed
    simpa only [s, circuit_norm] using claimed
  let loadInput : DynamicLoad.Ports n (F p) := (eval env loadAddress, s.2)
  have loadBound : eval env ((loadAddress, claims 1) : Var (DynamicLoad.Ports n) (F p)) = loadInput := by
    simp only [loadInput, circuit_norm, after]
  have loadValid : load.Assumptions loadInput := by
    unfold DynamicLoad.lower at loaded
    cases found : DynamicLoad.offsetOf loadProgram with
    | none => simp [found] at loaded
    | some offset =>
      simp [found] at loaded
      obtain ⟨_, rfl⟩ := loaded
      exact ⟨addressValid, bankValid⟩
  let l : DynamicLoad.Result (F p) := eval env (load.output (loadAddress, claims 1) loadStart)
  have lSpec := (load.soundness loadStart env _ loadInput loadBound loadValid loadHolds).1
  obtain ⟨_, loadExec⟩ := DynamicLoad.lower_exec loaded loadInput l loadValid lSpec
  change thenLoad _ loadProgram (Addition32.decode loadInput.1) =
    if s.1 = 1 ∧ l.1 = 1 then .ret [.i32 (Addition32.decode l.2)] (DenseBank.decode s.2)
    else .trap .outOfBounds
  rw [storeExec]
  by_cases success : s.1 = 1
  · simp only [success, ite_true, true_and, thenLoad]
    exact loadExec
  · simp [success, thenLoad]

/-- Assemble both circuits with disjoint witness offsets. The channel
allocates no wires. Keep both status flags so observation checks the store first. -/
@[expose] public def assemble
    (store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n))
    (load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (loadAddress : Var U32 (F p))
    (claims : Fin 2 → Vector (Expression (F p)) n) :
    Circuit (F p) (Expression (F p) × (Var DynamicLoad.Result (F p) × Vector (Expression (F p)) n)) := fun start =>
  let next := start + store.localLength storeVars
  let s := store.output storeVars start
  let l := load.output (loadAddress, claims 1) next
  ((s.1, l, s.2), (store.main storeVars).operations start ++
    ((transfer store storeVars start claims).operations next ++ (load.main (loadAddress, claims 1)).operations next))

/-- Only the bank transfer emits channel messages. The memory circuits
cannot contribute other pushes or pulls to the assembled balance check. -/
public theorem assemble_interactions {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (loadAddress : Var U32 (F p))
    (claims : Fin 2 → Vector (Expression (F p)) n) (start : Nat) :
    ((assemble store load storeVars loadAddress claims).operations start).interactions =
      ((transfer store storeVars start claims).operations (start + store.localLength storeVars)).interactions := by
  dsimp only [assemble, Circuit.operations]
  rw [Operations.interactions_append, Operations.interactions_append]
  rw [DynamicStore.lower_interactions stored, DynamicLoad.lower_interactions loaded]
  simp only [List.nil_append, List.append_nil]

/-- No external prover-data guarantees are needed by the assembled circuit. -/
public theorem assemble_guarantees {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (env : Environment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (loadAddress : Var U32 (F p))
    (claims : Fin 2 → Vector (Expression (F p)) n) :
    ((assemble store load storeVars loadAddress claims).operations start).FullGuarantees env := by
  unfold Operations.FullGuarantees
  rw [assemble_interactions stored loaded]
  exact BankChannel.timeline_guarantees env _ _ _

/-- Balance checks both claims against the assembled circuit's actual bank
wires, even if the load would return the same word from a stale bank. -/
public theorem assemble_balance_iff {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (env : Environment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (loadAddress : Var U32 (F p))
    (claims : Fin 2 → Vector (Expression (F p)) n) (room : 4 * n < p) :
    (Balance.multiset (F := F p)).Balanced
      (((assemble store load storeVars loadAddress claims).operations start).interactionValues env) ↔
    ∀ t, (claims t).map (Expression.eval env) =
      (banks storeVars.2.1 (store.output storeVars start).2 t).map (Expression.eval env) := by
  have epochs : 2 ≤ p := by have := (Fact.out : p > 512); omega
  have balance := BankChannel.timeline_iff epochs (by omega : n ≤ p) (by omega : 2 * (2 * n) < p)
    env (start + store.localLength storeVars) (banks storeVars.2.1 (store.output storeVars start).2) claims
  simpa only [Operations.interactionValues, assemble_interactions stored loaded, transfer] using balance

/-- Soundness from the constraints and channel balance of the same emitted
operation list. -/
public theorem assemble_exec {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (env : Environment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (storeInput : DynamicStore.Ports n (F p))
    (loadAddress : Var U32 (F p)) (claims : Fin 2 → Vector (Expression (F p)) n)
    (bound : eval env storeVars = storeInput) (valid : store.Assumptions storeInput)
    (addressValid : (eval env loadAddress : U32 (F p)).Normalized)
    (holds : ConstraintsHold.Soundness env ((assemble store load storeVars loadAddress claims).operations start))
    (room : 4 * n < p)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((assemble store load storeVars loadAddress claims).operations start).interactionValues env)) :
    let out := (assemble store load storeVars loadAddress claims).output start
    thenLoad (Fmir.exec storeProgram 1 [.i32 (Addition32.decode storeInput.1), .i32 (Addition32.decode storeInput.2.2)]
      (DenseBank.decode storeInput.2.1)) loadProgram (Addition32.decode (eval env loadAddress)) =
      if Expression.eval env out.1 = 1 ∧ Expression.eval env out.2.1.1 = 1 then
        .ret [.i32 (Addition32.decode (eval env out.2.1.2))] (DenseBank.decode (out.2.2.map (Expression.eval env)))
      else .trap .outOfBounds := by
  let next := start + store.localLength storeVars
  have splitHolds : ConstraintsHold.Soundness env ((store.main storeVars).operations start) ∧
      ConstraintsHold.Soundness env ((transfer store storeVars start claims).operations next) ∧
      ConstraintsHold.Soundness env ((load.main (loadAddress, claims 1)).operations next) := by
    simpa only [assemble, Circuit.operations, ConstraintsHold.Soundness, Operations.forAllNoOffset_append] using holds
  have transferBalance : (Balance.multiset (F := F p)).Balanced
      (((transfer store storeVars start claims).operations next).interactionValues env) := by
    simpa only [Operations.interactionValues, assemble_interactions stored loaded] using balanced
  have exactResult := transfer_exec stored loaded env start next next storeVars storeInput
    loadAddress claims bound valid addressValid splitHolds.1 splitHolds.2.2 room transferBalance
  dsimp only [assemble, Circuit.output]
  simpa only [circuit_norm] using exactResult

/-- One FMIR arm shares a bank between a runtime store and a subsequent load.
The three arguments are the store base, store word, and load base. -/
@[expose] public def program (storeOffset loadOffset : Nat) : Fmir.Program :=
  ⟨0, 4, #[⟨[], #[.store storeOffset 0 1, .load loadOffset 2 3], .ret [3]⟩]⟩

/-- Splitting the memory arm at the store preserves its result and trap order. -/
public theorem exec (storeOffset loadOffset : Nat) (base word readBase : UInt32) (mem : ByteArray) :
    Fmir.exec (program storeOffset loadOffset) 1 [.i32 base, .i32 word, .i32 readBase] mem =
      thenLoad (Fmir.exec (DynamicStore.program storeOffset) 1 [.i32 base, .i32 word] mem)
        (DynamicLoad.program loadOffset) readBase := by
  let st : Smir.St := ⟨#[.i32 base, .i32 word, .i32 readBase, .i32 0], mem⟩
  let bank := Smir.writeU32Le mem (base.toNat + storeOffset) word
  let written : Smir.St := { st with mem := bank }
  have storeStep : Smir.stepInstr st (.store storeOffset 0 1) =
      if base.toNat + storeOffset + 4 ≤ mem.size then .ok written else .error .outOfBounds := rfl
  have loadStep : Smir.stepInstr written (.load loadOffset 2 3) =
      if readBase.toNat + loadOffset + 4 ≤ bank.size then
        .ok ⟨#[.i32 base, .i32 word, .i32 readBase,
          .i32 (Smir.readU32Le bank (readBase.toNat + loadOffset))], bank⟩
      else .error .outOfBounds := rfl
  have dispatch : Fmir.step (program storeOffset loadOffset).arms 0 st =
      if base.toNat + storeOffset + 4 ≤ mem.size then
        if readBase.toNat + loadOffset + 4 ≤ bank.size then
          .ret [.i32 (Smir.readU32Le bank (readBase.toNat + loadOffset))] bank
        else .trap .outOfBounds
      else .trap .outOfBounds := by
    change (match Smir.runInstrsFrom st #[.store storeOffset 0 1, .load loadOffset 2 3] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[3]?.getD (.i32 0)] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    change (match Theorems.StraightLine.execFrom st [.store storeOffset 0 1, .load loadOffset 2 3] with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[3]?.getD (.i32 0)] next.mem) = _
    by_cases fits : base.toNat + storeOffset + 4 ≤ mem.size
    · by_cases readFits : readBase.toNat + loadOffset + 4 ≤ bank.size <;>
        simp only [Theorems.StraightLine.execFrom, storeStep, loadStep, fits, readFits, ite_true, ite_false]
      rfl
    · simp only [Theorems.StraightLine.execFrom, storeStep, fits, ite_false]
  change Fmir.run (program storeOffset loadOffset).arms 1 0 st = _
  rw [Fmir.run, dispatch, DynamicStore.exec]
  by_cases fits : base.toNat + storeOffset + 4 ≤ mem.size
  · rw [ite_eq_left fits, ite_eq_left fits]
    change _ = Fmir.exec (DynamicLoad.program loadOffset) 1 [.i32 readBase] bank
    rw [DynamicLoad.exec]
    by_cases readFits : readBase.toNat + loadOffset + 4 ≤ bank.size <;>
      simp only [readFits, ite_true, ite_false]
  · simp only [fits, ite_false, thenLoad]

/-- Check the entire arm before splitting it. In particular, the load must
read slot 2 and the return must observe the load's destination. -/
@[expose] public def offsetsOf (candidate : Fmir.Program) : Option (Nat × Nat) :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 4, [⟨[], body, .ret [3]⟩] =>
    match body.toList with
    | [.store s 0 1, .load l 2 3] => some (s, l)
    | _ => none
  | _, _, _ => none

private theorem offsetsOf_eq {candidate : Fmir.Program} {s l : Nat}
    (found : offsetsOf candidate = some (s, l)) : candidate = program s l := by
  cases candidate with
  | mk entry slots arms =>
    unfold offsetsOf at found
    split at found
    · rename_i body he hs ha
      split at found
      · rename_i _ _ hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
        have armsEq := congrArg List.toArray ha
        have bodyEq := congrArg List.toArray hb
        simp at armsEq bodyEq
        change entry = 0 at he
        change slots = 4 at hs
        rw [he, hs, armsEq, bodyEq]
        rfl
      · contradiction
    · contradiction

/-- Select the store/load pair from one FMIR arm and check the interaction
count before emitting any bank messages. -/
@[expose] public def lower (n : Nat) (candidate : Fmir.Program) :
    Option (FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n) ×
      FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result) := do
  let (s, l) ← offsetsOf candidate
  if 4 * n < p then
    let store ← DynamicStore.lower n (DynamicStore.program s)
    let load ← DynamicLoad.lower n (DynamicLoad.program l)
    some (store, load)
  else none

private theorem lower_parts {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load)) :
    ∃ s l, candidate = program s l ∧ 4 * n < p ∧
      DynamicStore.lower n (DynamicStore.program s) = some store ∧
      DynamicLoad.lower n (DynamicLoad.program l) = some load := by
  unfold lower at lowered
  cases found : offsetsOf candidate with
  | none => simp [found] at lowered
  | some pair =>
    obtain ⟨s, l⟩ := pair
    by_cases room : 4 * n < p
    · cases hs : DynamicStore.lower (p := p) n (DynamicStore.program s) with
      | none => simp [found, room, hs] at lowered
      | some sc =>
        cases hl : DynamicLoad.lower (p := p) n (DynamicLoad.program l) with
        | none => simp [found, room, hs, hl] at lowered
        | some lc =>
          simp [found, room, hs, hl] at lowered
          obtain ⟨rfl, rfl⟩ := lowered
          exact ⟨s, l, offsetsOf_eq found, room, hs, hl⟩
    · simp [found, room] at lowered

/-- The assembled constraints and channel balance determine the result of
the original FMIR arm, not just the results of the two component programs. -/
public theorem lower_exec {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load))
    (env : Environment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (storeInput : DynamicStore.Ports n (F p))
    (loadAddress : Var U32 (F p)) (claims : Fin 2 → Vector (Expression (F p)) n)
    (bound : eval env storeVars = storeInput) (valid : store.Assumptions storeInput)
    (addressValid : (eval env loadAddress : U32 (F p)).Normalized)
    (holds : ((assemble store load storeVars loadAddress claims).operations start).ConstraintsHold env)
    (balanced : (Balance.multiset (F := F p)).Balanced
      (((assemble store load storeVars loadAddress claims).operations start).interactionValues env)) :
    let out := (assemble store load storeVars loadAddress claims).output start
    Fmir.exec candidate 1 [.i32 (Addition32.decode storeInput.1), .i32 (Addition32.decode storeInput.2.2),
      .i32 (Addition32.decode (eval env loadAddress))] (DenseBank.decode storeInput.2.1) =
      if Expression.eval env out.1 = 1 ∧ Expression.eval env out.2.1.1 = 1 then
        .ret [.i32 (Addition32.decode (eval env out.2.1.2))] (DenseBank.decode (out.2.2.map (Expression.eval env)))
      else .trap .outOfBounds := by
  obtain ⟨s, l, shape, room, stored, loaded⟩ := lower_parts lowered
  rw [shape, exec]
  have guarantees := assemble_guarantees stored loaded env start storeVars loadAddress claims
  exact assemble_exec stored loaded env start storeVars storeInput loadAddress claims bound valid addressValid
    (Circuit.can_replace_soundness holds guarantees) room balanced

/-- The canonical consumer wires always balance on a successfully lowered
arm, independent of constraints and of the assignment to its witnesses. -/
public theorem lower_balance {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load))
    (env : Environment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (loadAddress : Var U32 (F p)) :
    let claims := banks storeVars.2.1 (store.output storeVars start).2
    (Balance.multiset (F := F p)).Balanced
      (((assemble store load storeVars loadAddress claims).operations start).interactionValues env) := by
  obtain ⟨_, _, _, room, stored, loaded⟩ := lower_parts lowered
  exact (assemble_balance_iff stored loaded env start storeVars loadAddress _ room).mpr (fun _ => rfl)

private theorem assemble_complete {storeProgram loadProgram : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (stored : DynamicStore.lower n storeProgram = some store)
    (loaded : DynamicLoad.lower n loadProgram = some load)
    (env : ProverEnvironment (F p)) (start : Nat)
    (storeVars : Var (DynamicStore.Ports n) (F p)) (storeInput : DynamicStore.Ports n (F p))
    (loadAddress : Var U32 (F p))
    (bound : eval env.toEnvironment storeVars = storeInput) (valid : store.Assumptions storeInput)
    (addressValid : (eval env.toEnvironment loadAddress : U32 (F p)).Normalized)
    (honest : env.UsesLocalWitnesses start ((assemble store load storeVars loadAddress
      (banks storeVars.2.1 (store.output storeVars start).2)).operations start)) :
    ((assemble store load storeVars loadAddress
      (banks storeVars.2.1 (store.output storeVars start).2)).operations start).ConstraintsHold env.toEnvironment := by
  let s := store.output storeVars start
  let claims := banks storeVars.2.1 s.2
  let next := start + store.localLength storeVars
  let a := (store.main storeVars).operations start
  let b := (transfer store storeVars start claims).operations next
  let c := (load.main (loadAddress, claims 1)).operations next
  have aLen : a.localLength + start = next := (congrArg (· + start) (store.localLength_eq storeVars start)).trans (Nat.add_comm ..)
  obtain ⟨bLen, bStable, bComplete, _⟩ := BankChannel.timeline_frame next claims claims
  have bLen' : b.localLength = 0 := bLen
  have stable : Operations.SubcircuitsConsistent start (a ++ (b ++ c)) := by
    simp only [Operations.SubcircuitsConsistent, Operations.forAll_append, aLen, bLen', Nat.zero_add]
    exact ⟨store.subcircuitsConsistent storeVars start, bStable, load.subcircuitsConsistent _ next⟩
  have localWits : env.UsesLocalWitnesses start (a ++ (b ++ c)) := honest
  obtain ⟨aw, _, cw⟩ : env.UsesLocalWitnessesCompleteness start a ∧
      env.UsesLocalWitnessesCompleteness next b ∧ env.UsesLocalWitnessesCompleteness next c := by
    simpa only [Circuit.ConstraintsHold.append_localWitnesses, aLen, bLen', Nat.zero_add] using
      ProverEnvironment.can_replace_usesLocalWitnessesCompleteness stable localWits
  have ac := store.completeness start env storeVars aw storeInput (by simpa only [circuit_norm] using bound) valid
  have aHolds : a.ConstraintsHold env.toEnvironment :=
    Circuit.can_replace_completeness (store.subcircuitsConsistent storeVars start)
      (by
        rw [env.usesLocalWitnesses_iff_forAll] at localWits ⊢
        exact (Operations.forAll_append.mp localWits).1) ac
  have sg : a.FullGuarantees env.toEnvironment := by
    intro i hi
    rw [show a.interactions = [] from DynamicStore.lower_interactions stored storeVars start] at hi
    exact (List.not_mem_nil hi).elim
  let storeOut : DynamicStore.Output n (F p) := eval env.toEnvironment s
  have sSpec := (store.soundness start env.toEnvironment storeVars storeInput bound valid
    (Circuit.can_replace_soundness aHolds sg)).1
  have bankValid := (DynamicStore.lower_exec stored storeInput storeOut valid sSpec).1
  let loadInput : DynamicLoad.Ports n (F p) := (eval env.toEnvironment loadAddress, storeOut.2)
  have loadBound : eval env ((loadAddress, claims 1) : Var (DynamicLoad.Ports n) (F p)) = loadInput := by
    have claim : claims 1 = s.2 := rfl
    simp only [claim, loadInput, storeOut, circuit_norm]
  have loadValid : load.Assumptions loadInput := by
    unfold DynamicLoad.lower at loaded
    cases found : DynamicLoad.offsetOf loadProgram with
    | none => simp [found] at loaded
    | some offset =>
      simp [found] at loaded
      obtain ⟨_, rfl⟩ := loaded
      exact ⟨addressValid, bankValid⟩
  have cc := load.completeness next env (loadAddress, claims 1) cw loadInput loadBound loadValid
  have complete : ConstraintsHold.Completeness env (a ++ (b ++ c)) := by
    simp only [ConstraintsHold.Completeness, Operations.forAllNoOffset_append]
    exact ⟨ac, bComplete env, cc⟩
  exact Circuit.can_replace_completeness stable localWits complete

/-- The executable Clean interpreter supplies a satisfying assignment for
both memory operations and their channel, provided the witness programs
only read earlier wires. Input bindings are established on the seed. -/
public theorem lower_witness {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load))
    (storeVars : Var (DynamicStore.Ports n) (F p)) (storeInput : DynamicStore.Ports n (F p))
    (loadAddress : Var U32 (F p)) (loadInput : U32 (F p)) (hint : ProverHint (F p)) (init : Array (F p))
    (valid : store.Assumptions storeInput) (addressValid : loadInput.Normalized)
    (storeReads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment storeVars))
    (loadReads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment loadAddress))
    (storeSeed : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment storeVars = storeInput)
    (loadSeed : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment loadAddress = loadInput)
    (computable : (assemble store load storeVars loadAddress
      (banks storeVars.2.1 (store.output storeVars init.size).2)).ComputableWitnesses init.size) :
    let start := init.size
    let claims := banks storeVars.2.1 (store.output storeVars start).2
    let circuit := assemble store load storeVars loadAddress claims
    let ops := circuit.operations start
    let env := (ProverEnvironment.fromArray (circuit.witgen hint init) (fun _ _ => #[]) hint).toEnvironment
    let out := circuit.output start
    ops.ConstraintsHold env ∧ (Balance.multiset (F := F p)).Balanced (ops.interactionValues env) ∧
      Fmir.exec candidate 1 [.i32 (Addition32.decode storeInput.1), .i32 (Addition32.decode storeInput.2.2),
        .i32 (Addition32.decode loadInput)] (DenseBank.decode storeInput.2.1) =
        if Expression.eval env out.1 = 1 ∧ Expression.eval env out.2.1.1 = 1 then
          .ret [.i32 (Addition32.decode (eval env out.2.1.2))] (DenseBank.decode (out.2.2.map (Expression.eval env)))
        else .trap .outOfBounds := by
  let start := init.size
  let claims := banks storeVars.2.1 (store.output storeVars start).2
  let circuit := assemble store load storeVars loadAddress claims
  let env := ProverEnvironment.fromArray (circuit.witgen hint init) (fun _ _ => #[]) hint
  have storeBound := CompiledClock.witgen_preserves_input circuit storeVars storeInput hint init storeReads storeSeed
  have loadBound := CompiledClock.witgen_preserves_input circuit loadAddress loadInput hint init loadReads loadSeed
  have addressNorm : (eval env.toEnvironment loadAddress : U32 (F p)).Normalized := by
    rw [loadBound]
    exact addressValid
  obtain ⟨_, _, _, _, stored, loaded⟩ := lower_parts lowered
  have honest := Circuit.witgen_usesLocalWitnesses circuit hint init computable
  have holds := assemble_complete stored loaded env start storeVars storeInput loadAddress storeBound valid addressNorm honest
  have balanced := lower_balance lowered env.toEnvironment start storeVars loadAddress
  refine ⟨holds, balanced, ?_⟩
  have ran := lower_exec lowered env.toEnvironment start storeVars storeInput loadAddress claims
    storeBound valid addressNorm holds balanced
  dsimp only at ran ⊢
  rw [loadBound] at ran
  exact ran

/-- A single typed seed carries the store inputs and the load address. -/
public abbrev PackedInput (n : Nat) := ProvablePair (DynamicStore.Ports n) U32

/-- Assemble the store and load using their canonical input and claim wires. -/
@[expose] public def packed
    (store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n))
    (load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result) :=
  let vars : Var (PackedInput n) (F p) := varFromOffset (PackedInput n) 0
  assemble store load vars.1 vars.2 (banks vars.1.2.1 (store.output vars.1 (size (PackedInput n))).2)

/-- The packed layout supplies the dependency proof for both address scans. -/
public theorem packed_computable {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load)) :
    (packed store load).ComputableWitnesses (size (PackedInput n)) := by
  let vars : Var (PackedInput n) (F p) := varFromOffset (PackedInput n) 0
  let start := size (PackedInput n)
  let next := start + store.localLength vars.1
  let claims := banks vars.1.2.1 (store.output vars.1 start).2
  obtain ⟨_, _, _, _, stored, loaded⟩ := lower_parts lowered
  have reads := CompiledClock.input_reads (F := F p) (Input := PackedInput n) 0 start (by simp [start])
  have splitInput (env : ProverEnvironment (F p)) : eval env.toEnvironment vars =
      (eval env.toEnvironment vars.1, eval env.toEnvironment vars.2) :=
    CircuitType.eval_var_provablePair (M := DynamicStore.Ports n) (N := U32) env.toEnvironment vars
  have storeReads : ProverEnvironment.OnlyAccessedBelow start
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars.1.1) := by
    intro env other agree
    have eq := (splitInput env).symm.trans ((reads env other agree).trans (splitInput other))
    have first := congrArg (Prod.fst : PackedInput n (F p) → _) eq
    rw [CircuitType.eval_var_provablePair (M := U32) (N := DenseBank.Ports n),
      CircuitType.eval_var_provablePair (M := U32) (N := DenseBank.Ports n)] at first
    exact congrArg (Prod.fst : DynamicStore.Ports n (F p) → _) first
  have loadReads : ProverEnvironment.OnlyAccessedBelow next
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars.2) := by
    intro env other agree
    have eq := reads env other (ProverEnvironment.agreesBelow_of_le agree (Nat.le_add_right ..))
    exact congrArg (Prod.snd : PackedInput n (F p) → _)
      ((splitInput env).symm.trans (eq.trans (splitInput other)))
  have a := DynamicStore.lower_computable stored vars.1 start storeReads
  have b := BankChannel.timeline_frame next claims claims
  have c := DynamicLoad.lower_computable loaded (vars.2, claims 1) next loadReads
  have aLen : ((store.main vars.1).operations start).localLength + start = next :=
    (congrArg (· + start) (store.localLength_eq vars.1 start)).trans (Nat.add_comm ..)
  intro env other
  change Operations.ComputableWitnesses (((store.main vars.1).operations start) ++
    ((transfer store vars.1 start claims).operations next ++ (load.main (vars.2, claims 1)).operations next)) start env other
  have bLen : ((transfer store vars.1 start claims).operations next).localLength = 0 := b.1
  simp only [Operations.ComputableWitnesses, Operations.forAllFlat, Operations.forAll_append,
    aLen, bLen, Nat.zero_add]
  exact ⟨a env other, b.2.2.2 env other, c env other⟩

/-- The packed seed discharges input bindings, input bounds and witness dependencies. -/
public theorem packed_witness {candidate : Fmir.Program}
    {store : FormalCircuit (F p) (DynamicStore.Ports n) (DynamicStore.Output n)}
    {load : FormalCircuit (F p) (DynamicLoad.Ports n) DynamicLoad.Result}
    (lowered : lower n candidate = some (store, load)) (input : PackedInput n (F p)) (hint : ProverHint (F p))
    (valid : store.Assumptions input.1) (addressValid : input.2.Normalized) :
    let start := size (PackedInput n)
    let circuit := packed store load
    let ops := circuit.operations start
    let env := (ProverEnvironment.fromArray (circuit.witgen hint (toElements input).toArray)
      (fun _ _ => #[]) hint).toEnvironment
    let out := circuit.output start
    ops.ConstraintsHold env ∧ (Balance.multiset (F := F p)).Balanced (ops.interactionValues env) ∧
      Fmir.exec candidate 1 [.i32 (Addition32.decode input.1.1), .i32 (Addition32.decode input.1.2.2),
        .i32 (Addition32.decode input.2)] (DenseBank.decode input.1.2.1) =
        if Expression.eval env out.1 = 1 ∧ Expression.eval env out.2.1.1 = 1 then
          .ret [.i32 (Addition32.decode (eval env out.2.1.2))] (DenseBank.decode (out.2.2.map (Expression.eval env)))
        else .trap .outOfBounds := by
  let vars : Var (PackedInput n) (F p) := varFromOffset (PackedInput n) 0
  let init := (toElements input).toArray
  have len : init.size = size (PackedInput n) := Vector.size_toArray _
  have reads := CompiledClock.input_reads (F := F p) (Input := PackedInput n) 0 init.size
    (by rw [len, Nat.zero_add])
  have splitInput (env : ProverEnvironment (F p)) :
      eval env.toEnvironment vars =
        (eval env.toEnvironment vars.1, eval env.toEnvironment vars.2) :=
    CircuitType.eval_var_provablePair (M := DynamicStore.Ports n) (N := U32) env.toEnvironment vars
  let seedEnv := ProverEnvironment.fromArray init (fun _ _ => #[]) hint
  have seed : eval seedEnv.toEnvironment vars = input := CompiledClock.input_seed input hint
  have storeReads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars.1) := by
    intro env other agree
    exact congrArg (Prod.fst : PackedInput n (F p) → _)
      ((splitInput env).symm.trans ((reads env other agree).trans (splitInput other)))
  have loadReads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars.2) := by
    intro env other agree
    exact congrArg (Prod.snd : PackedInput n (F p) → _)
      ((splitInput env).symm.trans ((reads env other agree).trans (splitInput other)))
  have storeSeed : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment vars.1 = input.1 := by
    exact congrArg (Prod.fst : PackedInput n (F p) → _) ((splitInput seedEnv).symm.trans seed)
  have loadSeed : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment vars.2 = input.2 := by
    exact congrArg (Prod.snd : PackedInput n (F p) → _) ((splitInput seedEnv).symm.trans seed)
  have wits : (assemble store load vars.1 vars.2
      (banks vars.1.2.1 (store.output vars.1 init.size).2)).ComputableWitnesses init.size := by
    rw [len]
    exact packed_computable lowered
  have result := lower_witness lowered vars.1 input.1 vars.2 input.2 hint init valid addressValid
    storeReads loadReads storeSeed loadSeed wits
  dsimp only at result ⊢
  rw [len] at result
  exact result

end Revold.CleanLowering.DynamicMemory
