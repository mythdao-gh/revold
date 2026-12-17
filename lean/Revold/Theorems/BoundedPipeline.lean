module

public import Revold.Theorems.AcyclicPipeline

set_option autoImplicit false

namespace Revold.Theorems.BoundedPipeline

/-- A certificate may rank the full runtime state, rather than just the
program counter. `entryBound` makes the same tick count valid for every
input admitted by `admissible`; it is not a runtime assertion. -/
public structure Budget (fn : Smir.Func) (ticks : Nat)
    (admissible : List Smir.Value → ByteArray → Prop) where
  invariant : Smir.BlockId → Smir.St → Prop
  rank : Smir.BlockId → Smir.St → Nat
  decreasing : TargetFuel.Ranked fn.blocks invariant rank
  entryBound : ∀ args mem, admissible args mem →
    invariant fn.entry ⟨Func.entryEnv fn args, mem⟩ ∧
      rank fn.entry ⟨Func.entryEnv fn args, mem⟩ + 1 ≤ ticks

/-- The fixed dispatcher budget does not time out on admitted inputs, even
when the static CFG contains cycles. -/
public theorem Budget.noTimeout {fn : Smir.Func} {ticks : Nat}
    {admissible : List Smir.Value → ByteArray → Prop} (budget : Budget fn ticks admissible)
    (funcs : Array Smir.Func) (fid : Smir.FuncId) (found : funcs[fid]? = some fn)
    (args : List Smir.Value) (mem : ByteArray) (input : admissible args mem) :
    Smir.execFunc funcs fid (2 * ticks) args mem ≠ .timeout := by
  obtain ⟨inside, bound⟩ := budget.entryBound args mem input
  exact budget.decreasing.execFunc funcs fid found args mem inside (2 * ticks) (by omega)

/-- Any non-timeout result reached at any fuel is also the result of this
certified run. Compare both executions at the larger of the two budgets. -/
public theorem Budget.exact {fn : Smir.Func} {ticks : Nat}
    {admissible : List Smir.Value → ByteArray → Prop} (budget : Budget fn ticks admissible)
    (funcs : Array Smir.Func) (fid : Smir.FuncId) (found : funcs[fid]? = some fn)
    (args : List Smir.Value) (mem : ByteArray) (input : admissible args mem)
    (res : Smir.Res) (finished : res ≠ .timeout) :
    Smir.execFunc funcs fid (2 * ticks) args mem = res ↔
      ∃ fuel, Smir.execFunc funcs fid fuel args mem = res := by
  constructor
  · exact fun ran => ⟨2 * ticks, ran⟩
  · rintro ⟨fuel, ran⟩
    have fixed := SmirFuel.execFunc_of_le funcs fid args mem (Nat.le_max_left (2 * ticks) fuel)
      rfl (budget.noTimeout funcs fid found args mem input)
    have other := SmirFuel.execFunc_of_le funcs fid args mem (Nat.le_max_right (2 * ticks) fuel)
      ran finished
    exact fixed.symm.trans other

/-- Extend the Wasm-to-FMIR theorem to cyclic control flow on the implemented
fragment, given a uniform entry bound and an invariant-preserving rank. The
source memory is initialized from the same module used by the translator. -/
public theorem lower_equiv (bounds : List Nat) (m : Wasm.Module) (out : Smir.Module)
    (fid : Smir.FuncId) (wf : Wasm.Func) (fn : Smir.Func) (mi : Wasm.ModuleInst)
    (p : Fmir.Program) (ticks : Nat) (args : List Wasm.Value) (res : Smir.Res)
    (admissible : List Smir.Value → ByteArray → Prop) (budget : Budget fn ticks admissible)
    (translated : Smir.FromWasm.transModule bounds m = some out)
    (source : m.funcs[fid]? = some wf) (found : out.funcs[fid]? = some fn)
    (lowered : Fmir.FromSmir.lower fn = some p) (instantiated : m.instantiate = some mi)
    (input : admissible (args.map StraightLine.toSmirVal) mi.initialMemory) :
    AcyclicPipeline.run m p ticks args = some res ↔
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ⟨args.toArray, [], mi.initialMemory⟩⟩ exit ∧
        Reachability.ResultMatches exit res := by
  have ran : AcyclicPipeline.run m p ticks args =
      some (Fmir.exec p ticks (args.map StraightLine.toSmirVal) mi.initialMemory) := by
    rw [AcyclicPipeline.run, instantiated]
    rfl
  rw [ran, Option.some.injEq, Flatten.lower_exec fn p lowered out.funcs fid found]
  by_cases finished : res = .timeout
  · subst res
    constructor
    · exact fun h => (budget.noTimeout out.funcs fid found _ _ input h).elim
    · rintro ⟨_, _, h⟩
      cases h
  · exact (budget.exact out.funcs fid found _ _ input res finished).trans
      (CompilerSites.transModule_equiv bounds m out fid wf _ mi ⟨args.toArray, [], mi.initialMemory⟩
        res translated source rfl finished)

end Revold.Theorems.BoundedPipeline
