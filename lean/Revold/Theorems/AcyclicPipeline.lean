module

public import Revold.Theorems.Flatten
public import Revold.Theorems.AcyclicFuel

set_option autoImplicit false

namespace Revold.Theorems.AcyclicPipeline

/-- Compile one indexed function of an accepted module to a dispatcher and
its checked tick budget. Refusal is distinct from an execution trap. -/
@[expose] public def compile (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId) :
    Option (Fmir.Program × Nat) := do
  let lowered ← Smir.FromWasm.transModule bounds m
  let fn ← lowered.funcs[fid]?
  let fuel ← AcyclicFuel.infer fn
  let program ← Fmir.FromSmir.lower fn
  some (program, fuel / 2)

/-- Run against the initialized memory of the source module. Instantiation
failure is not an execution result. -/
@[expose] public def run (m : Wasm.Module) (program : Fmir.Program) (ticks : Nat)
    (args : List Wasm.Value) : Option Smir.Res := do
  let mi ← m.instantiate
  some (Fmir.exec program ticks (args.map StraightLine.toSmirVal) mi.initialMemory)

private theorem infer_even {f : Smir.Func} {fuel : Nat} (h : AcyclicFuel.infer f = some fuel) :
    2 * (fuel / 2) = fuel := by
  unfold AcyclicFuel.infer AcyclicFuel.check at h
  split at h
  · cases h
    omega
  · contradiction

/-- Every program accepted by the compiler finishes at the inferred tick
budget. This holds for all arguments and memories, not just a sample run. -/
public theorem compile_noTimeout {bounds : List Nat} {m : Wasm.Module} {fid : Smir.FuncId}
    {p : Fmir.Program} {ticks : Nat} (compiled : compile bounds m fid = some (p, ticks))
    (args : List Smir.Value) (mem : ByteArray) : Fmir.exec p ticks args mem ≠ .timeout := by
  unfold compile at compiled
  cases hm : Smir.FromWasm.transModule bounds m with
  | none => simp [hm] at compiled
  | some lowered =>
    cases found : lowered.funcs[fid]? with
    | none => simp [hm, found] at compiled
    | some fn =>
      cases hf : AcyclicFuel.infer fn with
      | none => simp [hm, found, hf] at compiled
      | some fuel =>
        cases hp : Fmir.FromSmir.lower fn with
        | none => simp [hm, found, hf, hp] at compiled
        | some program =>
          simp [hm, found, hf, hp] at compiled
          obtain ⟨rfl, rfl⟩ := compiled
          rw [Flatten.lower_exec fn program hp lowered.funcs fid found, infer_even hf]
          exact AcyclicFuel.infer_sound hf lowered.funcs fid found args mem fuel (Nat.le_refl _)

/-- At the computed tick budget, the compiled dispatcher returns exactly
what the Wasm evaluator can observe: return values with final memory, or
an exact trap. This uses the initialized store for the same static module. -/
public theorem compile_equiv (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (program : Fmir.Program) (ticks : Nat)
    (args : List Wasm.Value) (res : Smir.Res)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : compile bounds m fid = some (program, ticks)) :
    run m program ticks args = some res ↔
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ⟨args.toArray, [], mi.initialMemory⟩⟩ exit ∧
        Reachability.ResultMatches exit res := by
  unfold compile at compiled
  cases hm : Smir.FromWasm.transModule bounds m with
  | none => simp [hm] at compiled
  | some lowered =>
    obtain ⟨_, fn, _, found, _⟩ := Smir.FromWasm.transModule_lookup bounds m lowered fid wf hm source
    cases hf : AcyclicFuel.infer fn with
    | none => simp [hm, found, hf] at compiled
    | some fuel =>
      cases hp : Fmir.FromSmir.lower fn with
      | none => simp [hm, found, hf, hp] at compiled
      | some p =>
        simp [hm, found, hf, hp] at compiled
        obtain ⟨rfl, rfl⟩ := compiled
        have ran : run m p (fuel / 2) args =
            some (Fmir.exec p (fuel / 2) (args.map StraightLine.toSmirVal) mi.initialMemory) := by
          rw [run, instantiated]
          rfl
        rw [ran, Option.some.injEq, Flatten.lower_exec fn p hp lowered.funcs fid found, infer_even hf]
        exact AcyclicFuel.transModule_equiv_at_budget bounds m lowered fid wf fn
          (args.map StraightLine.toSmirVal) mi ⟨args.toArray, [], mi.initialMemory⟩ res fuel
          hm source found rfl hf

end Revold.Theorems.AcyclicPipeline
