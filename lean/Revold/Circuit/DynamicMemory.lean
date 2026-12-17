module

public import Revold.Circuit.DynamicStore
public import Revold.Circuit.BankChannel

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

end Revold.CleanLowering.DynamicMemory
