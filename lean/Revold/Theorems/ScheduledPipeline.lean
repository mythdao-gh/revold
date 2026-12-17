module

public import Revold.Fmir.Schedule
public import Revold.Theorems.BoundedPipeline

set_option autoImplicit false

namespace Revold.Theorems.ScheduledPipeline

open Fmir.Schedule (Accepts accepts_finished accepts_iff)

private theorem accepts_run (m : Wasm.Module) (mi : Wasm.ModuleInst) (p : Fmir.Program)
    (ticks : Nat) (args : List Wasm.Value) (res : Smir.Res)
    (instantiated : m.instantiate = some mi) (finished : res ≠ .timeout) :
    (∃ states, Accepts p ticks (args.map StraightLine.toSmirVal) mi.initialMemory states res) ↔
      AcyclicPipeline.run m p ticks args = some res := by
  have ran : AcyclicPipeline.run m p ticks args =
      some (Fmir.exec p ticks (args.map StraightLine.toSmirVal) mi.initialMemory) := by
    rw [AcyclicPipeline.run, instantiated]
    rfl
  rw [ran, Option.some.injEq]
  exact accepts_iff finished

/-- The finite row contract is sound and complete for the actual compiler
output and its inferred budget, relative to the implemented Wasm evaluator. -/
public theorem acyclic_equiv (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (p : Fmir.Program) (ticks : Nat)
    (args : List Wasm.Value) (res : Smir.Res)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : AcyclicPipeline.compile bounds m fid = some (p, ticks)) :
    (∃ states, Accepts p ticks (args.map StraightLine.toSmirVal) mi.initialMemory states res) ↔
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ⟨args.toArray, [], mi.initialMemory⟩⟩ exit ∧
        Reachability.ResultMatches exit res := by
  by_cases finished : res = .timeout
  · subst res
    constructor
    · rintro ⟨_, accepted⟩
      exact (accepts_finished accepted rfl).elim
    · rintro ⟨_, _, ht⟩
      cases ht
  · exact (accepts_run m mi p ticks args res instantiated finished).trans
      (AcyclicPipeline.compile_equiv bounds m fid wf mi p ticks args res source instantiated compiled)

/-- The same row contract applies to cyclic dispatcher output with a
checked invariant and a uniform rank bound over the admitted inputs. -/
public theorem bounded_equiv (bounds : List Nat) (m : Wasm.Module) (out : Smir.Module)
    (fid : Smir.FuncId) (wf : Wasm.Func) (fn : Smir.Func) (mi : Wasm.ModuleInst)
    (p : Fmir.Program) (ticks : Nat) (args : List Wasm.Value) (res : Smir.Res)
    (admissible : List Smir.Value → ByteArray → Prop) (budget : BoundedPipeline.Budget fn ticks admissible)
    (translated : Smir.FromWasm.transModule bounds m = some out)
    (source : m.funcs[fid]? = some wf) (found : out.funcs[fid]? = some fn)
    (lowered : Fmir.FromSmir.lower fn = some p) (instantiated : m.instantiate = some mi)
    (input : admissible (args.map StraightLine.toSmirVal) mi.initialMemory) :
    (∃ states, Accepts p ticks (args.map StraightLine.toSmirVal) mi.initialMemory states res) ↔
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ⟨args.toArray, [], mi.initialMemory⟩⟩ exit ∧
        Reachability.ResultMatches exit res := by
  by_cases finished : res = .timeout
  · subst res
    constructor
    · rintro ⟨_, accepted⟩
      exact (accepts_finished accepted rfl).elim
    · rintro ⟨_, _, ht⟩
      cases ht
  · exact (accepts_run m mi p ticks args res instantiated finished).trans
      (BoundedPipeline.lower_equiv bounds m out fid wf fn mi p ticks args res admissible budget
        translated source found lowered instantiated input)

end Revold.Theorems.ScheduledPipeline
