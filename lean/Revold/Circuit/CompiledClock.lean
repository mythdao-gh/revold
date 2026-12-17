module

public import Clean.Circuit.WitnessGeneration
public import Revold.Circuit.Clock
public import Revold.Theorems.ScheduledPipeline

set_option autoImplicit false

namespace Revold.CleanLowering.CompiledClock

open Revold.Theorems

variable {F : Type} [FiniteField F] {Input Row : TypeMap} [ProvableType Input] [ProvableType Row]

/-- A backend supplies both a verified dispatcher tick and a verified entry
circuit. Entry binds the arguments, entry PC, and instantiated source memory;
none may be supplied as an independent witness. -/
public structure Lowering (p : Fmir.Program) (mem : ByteArray)
    (F : Type) [FiniteField F] (Input Row : TypeMap) [ProvableType Input] [ProvableType Row] where
  tick : Clock.Tick p.arms Row F
  entry : FormalCircuit F Input Row
  arguments : Input F → List Wasm.Value
  starts : ∀ input row, entry.Assumptions input → entry.Spec input row →
    tick.circuit.Assumptions row ∧
      tick.decode row = some (Fmir.Schedule.start p (arguments input |>.map StraightLine.toSmirVal) mem)

/-- Compose the entry encoding and the checked number of clock layers. -/
public def circuit {p : Fmir.Program} {mem : ByteArray} (lowered : Lowering p mem F Input Row)
    (ticks : Nat) : FormalCircuit F Input Row :=
  let scheduled := Clock.unroll lowered.tick ticks
  lowered.entry.concat scheduled.circuit
    (fun input mid valid spec => scheduled.assumptions.symm ▸ (lowered.starts input mid valid spec).1)
    scheduled.lengthStable

/-- The circuit result agrees with execution at its scheduled budget, even
if the final row is still live. A termination certificate is a separate step. -/
public theorem spec_exec {p : Fmir.Program} {mem : ByteArray} {ticks : Nat}
    (lowered : Lowering p mem F Input Row) (input : Input F) (output : Row F)
    (valid : (circuit lowered ticks).Assumptions input) (holds : (circuit lowered ticks).Spec input output) :
    ∃ final rows, lowered.tick.decode output = some final ∧ rows.length = ticks ∧
      Fmir.Schedule.Trace p.arms (Fmir.Schedule.start p ((lowered.arguments input).map StraightLine.toSmirVal) mem)
        rows final ∧
      Fmir.exec p ticks ((lowered.arguments input).map StraightLine.toSmirVal) mem = Fmir.Schedule.result final := by
  obtain ⟨mid, entrySpec, clockSpec⟩ := holds
  obtain ⟨midValid, start⟩ := lowered.starts input mid valid entrySpec
  obtain ⟨_, rows, final, len, trace, decoded⟩ :=
    (Clock.unroll lowered.tick ticks).trace mid output _ midValid start clockSpec
  have ran := Fmir.Schedule.Trace.exec (p := p) trace
  rw [len] at ran
  exact ⟨final, rows, decoded, len, trace, ran⟩

/-- Successful acyclic compilation rules out timeout. Any circuit result
therefore decodes to a finished FMIR observation and a matching Wasm exit. -/
public theorem spec_sound {bounds : List Nat} {m : Wasm.Module} {fid : Smir.FuncId}
    {wf : Wasm.Func} {mi : Wasm.ModuleInst} {p : Fmir.Program} {ticks : Nat}
    (lowered : Lowering p mi.initialMemory F Input Row)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : AcyclicPipeline.compile bounds m fid = some (p, ticks))
    (input : Input F) (output : Row F)
    (valid : (circuit lowered ticks).Assumptions input) (holds : (circuit lowered ticks).Spec input output) :
    ∃ final rows exit, lowered.tick.decode output = some final ∧
      Fmir.Schedule.Accepts p ticks ((lowered.arguments input).map StraightLine.toSmirVal)
        mi.initialMemory rows (Fmir.Schedule.result final) ∧
      Reachability.Reaches mi ⟨wf.body.toList, ⟨(lowered.arguments input).toArray, [], mi.initialMemory⟩⟩ exit ∧
      Reachability.ResultMatches exit (Fmir.Schedule.result final) := by
  obtain ⟨final, rows, decoded, len, trace, ran⟩ := spec_exec lowered input output valid holds
  have finished : Fmir.Schedule.result final ≠ .timeout := fun h =>
    AcyclicPipeline.compile_noTimeout compiled _ _ (ran.trans h)
  have accepted : Fmir.Schedule.Accepts p ticks _ mi.initialMemory rows (Fmir.Schedule.result final) :=
    ⟨len, finished, final, trace, rfl⟩
  obtain ⟨exit, reached, matched⟩ := (ScheduledPipeline.acyclic_equiv bounds m fid wf mi p ticks
    (lowered.arguments input) (Fmir.Schedule.result final) source instantiated compiled).mp ⟨rows, accepted⟩
  exact ⟨final, rows, exit, decoded, accepted, reached, matched⟩

/-- At the actual Clean constraint boundary, the decoded observation matches
Wasm, independently of which witness supplied the satisfying assignment. -/
public theorem constraints_sound {bounds : List Nat} {m : Wasm.Module} {fid : Smir.FuncId}
    {wf : Wasm.Func} {mi : Wasm.ModuleInst} {p : Fmir.Program} {ticks : Nat}
    (lowered : Lowering p mi.initialMemory F Input Row)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : AcyclicPipeline.compile bounds m fid = some (p, ticks))
    (offset : Nat) (env : Environment F) (vars : Var Input F) (input : Input F)
    (bound : eval env vars = input) (valid : (circuit lowered ticks).Assumptions input)
    (holds : ConstraintsHold.Soundness env (((circuit lowered ticks).main vars).operations offset)) :
    ∃ final exit,
      lowered.tick.decode (eval env ((circuit lowered ticks).output vars offset)) = some final ∧
      Reachability.Reaches mi ⟨wf.body.toList, ⟨(lowered.arguments input).toArray, [], mi.initialMemory⟩⟩ exit ∧
      Reachability.ResultMatches exit (Fmir.Schedule.result final) := by
  let c := circuit lowered ticks
  have spec := (c.soundness offset env vars input bound valid holds).1
  obtain ⟨final, _, exit, decoded, _, reached, matched⟩ :=
    spec_sound lowered source instantiated compiled input _ valid spec
  exact ⟨final, exit, decoded, reached, matched⟩

/-- The bounded pipeline can use a state-dependent rank rather than a
reverse-topological rank. Only inputs admitted by that certificate qualify. -/
public theorem bounded_constraints_sound {bounds : List Nat} {m : Wasm.Module} {out : Smir.Module}
    {fid : Smir.FuncId} {wf : Wasm.Func} {fn : Smir.Func} {mi : Wasm.ModuleInst}
    {p : Fmir.Program} {ticks : Nat} {admissible : List Smir.Value → ByteArray → Prop}
    (lowered : Lowering p mi.initialMemory F Input Row) (budget : BoundedPipeline.Budget fn ticks admissible)
    (translated : Smir.FromWasm.transModule bounds m = some out) (source : m.funcs[fid]? = some wf)
    (found : out.funcs[fid]? = some fn) (flattened : Fmir.FromSmir.lower fn = some p)
    (instantiated : m.instantiate = some mi)
    (offset : Nat) (env : Environment F) (vars : Var Input F) (input : Input F)
    (bound : eval env vars = input) (valid : (circuit lowered ticks).Assumptions input)
    (admitted : admissible ((lowered.arguments input).map StraightLine.toSmirVal) mi.initialMemory)
    (holds : ConstraintsHold.Soundness env (((circuit lowered ticks).main vars).operations offset)) :
    ∃ final exit,
      lowered.tick.decode (eval env ((circuit lowered ticks).output vars offset)) = some final ∧
      Reachability.Reaches mi ⟨wf.body.toList, ⟨(lowered.arguments input).toArray, [], mi.initialMemory⟩⟩ exit ∧
      Reachability.ResultMatches exit (Fmir.Schedule.result final) := by
  let c := circuit lowered ticks
  have spec := (c.soundness offset env vars input bound valid holds).1
  obtain ⟨final, rows, decoded, len, trace, ran⟩ := spec_exec lowered input _ valid spec
  have finished : Fmir.Schedule.result final ≠ .timeout := by
    intro timeout
    rw [Flatten.lower_exec fn p flattened out.funcs fid found, timeout] at ran
    exact budget.noTimeout out.funcs fid found _ _ admitted ran
  have accepted : Fmir.Schedule.Accepts p ticks _ mi.initialMemory rows (Fmir.Schedule.result final) :=
    ⟨len, finished, final, trace, rfl⟩
  obtain ⟨exit, reached, matched⟩ := (ScheduledPipeline.bounded_equiv bounds m out fid wf fn mi p ticks
    (lowered.arguments input) (Fmir.Schedule.result final) admissible budget translated source found
    flattened instantiated admitted).mp ⟨rows, accepted⟩
  exact ⟨final, exit, decoded, reached, matched⟩

/-- Witness generation appends to the seed and cannot change any input
wire below the starting offset. -/
public theorem witgen_agreesBelow {α : Type} (c : Circuit F α) (hint : ProverHint F) (init : Array F) :
    (ProverEnvironment.fromArray (c.witgen hint init) (fun _ _ => #[]) hint).AgreesBelow init.size
      (ProverEnvironment.fromArray init (fun _ _ => #[]) hint) := by
  intro i hi
  rw [Circuit.witgen_proverEnvironment, ProverEnvironment.fromArray_eq_fromList]
  change (FlatOperation.dynamicWitnesses (c.operations init.toList.length).toFlat hint init.toList)[i]?.getD 0 =
    init.toList[i]?.getD 0
  have inside : i < init.toList.length := by simpa using hi
  rw [FlatOperation.getElem?_dynamicWitnesses_of_lt inside, List.getElem?_eq_getElem inside]
  rfl

/-- If input evaluation reads only the seed, a binding established before
witness generation also holds in the generated environment. -/
public theorem witgen_preserves_input {α : Type} (c : Circuit F α) (vars : Var Input F)
    (input : Input F) (hint : ProverHint F) (init : Array F)
    (reads : ProverEnvironment.OnlyAccessedBelow init.size
      (fun env : ProverEnvironment F => eval env.toEnvironment vars))
    (bound : eval (ProverEnvironment.fromArray init (fun _ _ => #[]) hint).toEnvironment vars = input) :
    eval (ProverEnvironment.fromArray (c.witgen hint init) (fun _ _ => #[]) hint).toEnvironment vars = input :=
  (reads _ _ (witgen_agreesBelow c hint init)).trans bound

/-- Run Clean's executable witness interpreter for a circuit whose witness
programs read only earlier wires. Its output satisfies the actual Clean
constraints and the circuit specification. This says nothing about a Rust
witness implementation. -/
public theorem witness_correct (c : FormalCircuit F Input Row)
    (vars : Var Input F) (input : Input F) (hint : ProverHint F) (init : Array F)
    (computableWits : (c.main vars).ComputableWitnesses init.size)
    (valid : c.Assumptions input)
    (bound : eval (ProverEnvironment.fromArray ((c.main vars).witgen hint init)
      (fun _ _ => #[]) hint).toEnvironment vars = input) :
    let offset := init.size
    let env := ProverEnvironment.fromArray ((c.main vars).witgen hint init) (fun _ _ => #[]) hint
    ((c.main vars).operations offset).ConstraintsHold env.toEnvironment ∧
      c.Spec input (eval env.toEnvironment (c.output vars offset)) := by
  let offset := init.size
  let env := ProverEnvironment.fromArray ((c.main vars).witgen hint init) (fun _ _ => #[]) hint
  have localWits : env.UsesLocalWitnesses offset ((c.main vars).operations offset) :=
    Circuit.witgen_usesLocalWitnesses _ _ _ computableWits
  have consistent := c.subcircuitsConsistent vars offset
  have proverBound : eval env vars = input := by
    simpa only [circuit_norm] using bound
  have complete := c.completeness offset env vars
    (ProverEnvironment.can_replace_usesLocalWitnessesCompleteness consistent localWits) input proverBound valid
  obtain ⟨constraints, guarantees⟩ :=
    Circuit.can_replace_completeness_and_guarantees consistent localWits complete
  exact ⟨constraints, (c.soundness offset env.toEnvironment vars input bound valid
    (Circuit.can_replace_soundness constraints guarantees)).1⟩

/-- At any matching source exit, the generated witness satisfies the
constraints and decodes to the same exact return or trap. -/
public theorem witness_of_source {bounds : List Nat} {m : Wasm.Module} {fid : Smir.FuncId}
    {wf : Wasm.Func} {mi : Wasm.ModuleInst} {p : Fmir.Program} {ticks : Nat}
    (lowered : Lowering p mi.initialMemory F Input Row)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : AcyclicPipeline.compile bounds m fid = some (p, ticks))
    (vars : Var Input F) (input : Input F) (hint : ProverHint F) (init : Array F)
    (computableWits : ((circuit lowered ticks).main vars).ComputableWitnesses init.size)
    (valid : (circuit lowered ticks).Assumptions input)
    (bound : eval (ProverEnvironment.fromArray (((circuit lowered ticks).main vars).witgen hint init)
      (fun _ _ => #[]) hint).toEnvironment vars = input)
    (exit : Reachability.Exit) (res : Smir.Res)
    (reached : Reachability.Reaches mi ⟨wf.body.toList, ⟨(lowered.arguments input).toArray, [], mi.initialMemory⟩⟩ exit)
    (matched : Reachability.ResultMatches exit res) :
    let c := circuit lowered ticks
    let env := ProverEnvironment.fromArray ((c.main vars).witgen hint init) (fun _ _ => #[]) hint
    ((c.main vars).operations init.size).ConstraintsHold env.toEnvironment ∧
      ∃ final, lowered.tick.decode (eval env.toEnvironment (c.output vars init.size)) = some final ∧
        Fmir.Schedule.result final = res := by
  obtain ⟨constraints, spec⟩ := witness_correct (circuit lowered ticks) vars input hint init
    computableWits valid bound
  obtain ⟨final, _, _, decoded, accepted, _, _⟩ :=
    spec_sound lowered source instantiated compiled input _ valid spec
  obtain ⟨_, expected⟩ := (ScheduledPipeline.acyclic_equiv bounds m fid wf mi p ticks
    (lowered.arguments input) res source instantiated compiled).mpr ⟨exit, reached, matched⟩
  exact ⟨constraints, final, decoded,
    (Fmir.Schedule.accepts_sound accepted).symm.trans (Fmir.Schedule.accepts_sound expected)⟩

/-- An honest Clean witness also realizes each matching source exit at a
state-ranked budget. The same admission predicate is used in both directions. -/
public theorem bounded_witness_of_source {bounds : List Nat} {m : Wasm.Module} {out : Smir.Module}
    {fid : Smir.FuncId} {wf : Wasm.Func} {fn : Smir.Func} {mi : Wasm.ModuleInst}
    {p : Fmir.Program} {ticks : Nat} {admissible : List Smir.Value → ByteArray → Prop}
    (lowered : Lowering p mi.initialMemory F Input Row) (budget : BoundedPipeline.Budget fn ticks admissible)
    (translated : Smir.FromWasm.transModule bounds m = some out) (source : m.funcs[fid]? = some wf)
    (found : out.funcs[fid]? = some fn) (flattened : Fmir.FromSmir.lower fn = some p)
    (instantiated : m.instantiate = some mi)
    (vars : Var Input F) (input : Input F) (hint : ProverHint F) (init : Array F)
    (computableWits : ((circuit lowered ticks).main vars).ComputableWitnesses init.size)
    (valid : (circuit lowered ticks).Assumptions input)
    (admitted : admissible ((lowered.arguments input).map StraightLine.toSmirVal) mi.initialMemory)
    (bound : eval (ProverEnvironment.fromArray (((circuit lowered ticks).main vars).witgen hint init)
      (fun _ _ => #[]) hint).toEnvironment vars = input)
    (exit : Reachability.Exit) (res : Smir.Res)
    (reached : Reachability.Reaches mi ⟨wf.body.toList, ⟨(lowered.arguments input).toArray, [], mi.initialMemory⟩⟩ exit)
    (matched : Reachability.ResultMatches exit res) :
    let c := circuit lowered ticks
    let env := ProverEnvironment.fromArray ((c.main vars).witgen hint init) (fun _ _ => #[]) hint
    ((c.main vars).operations init.size).ConstraintsHold env.toEnvironment ∧
      ∃ final, lowered.tick.decode (eval env.toEnvironment (c.output vars init.size)) = some final ∧
        Fmir.Schedule.result final = res := by
  obtain ⟨constraints, spec⟩ := witness_correct (circuit lowered ticks) vars input hint init
    computableWits valid bound
  obtain ⟨final, _, decoded, _, _, ran⟩ := spec_exec lowered input _ valid spec
  obtain ⟨_, expected⟩ := (ScheduledPipeline.bounded_equiv bounds m out fid wf fn mi p ticks
    (lowered.arguments input) res admissible budget translated source found flattened instantiated admitted).mpr
      ⟨exit, reached, matched⟩
  exact ⟨constraints, final, decoded, ran.symm.trans (Fmir.Schedule.accepts_sound expected)⟩

end Revold.CleanLowering.CompiledClock
