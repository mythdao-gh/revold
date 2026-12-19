module

public import Revold.Fmir.FromSmir
public import Revold.Smir.Relocate

set_option autoImplicit false

namespace Revold.Fmir.InlineFunc

open Smir (Instr Func FuncId ValId Ty)

/-- Relocate one call-free transfer into a combined dispatcher: slots move by
`base`, block addresses by `pc`, and a return is redirected to `landing`,
which binds the results back into the caller. -/
@[expose] public def shiftTransfer (base pc landing : Nat) : Transfer → Transfer
  | .jump dst args => .jump (pc + dst) (args.map (base + ·))
  | .branch cond yes ya no na =>
      .branch (base + cond) (pc + yes) (ya.map (base + ·)) (pc + no) (na.map (base + ·))
  | .select sel targets fallback args =>
      .select (base + sel) (targets.map (pc + ·)) (pc + fallback) (args.map (base + ·))
  | .selectChecked sel targets args =>
      .selectChecked (base + sel) (targets.map (fun t => t.map (pc + ·))) (args.map (base + ·))
  | .ret vals => .jump landing (vals.map (base + ·))

@[expose] public def shiftArm (base pc landing : Nat) (a : Arm) : Arm :=
  ⟨a.params.map (fun p => (base + p.1, p.2)), a.ops.map (Smir.Relocate.instr base),
    shiftTransfer base pc landing a.transfer⟩

@[expose] public def shiftArms (base pc landing : Nat) (p : Program) : Array Arm :=
  p.arms.map (shiftArm base pc landing)

/-- One direct call to a call-free callee, followed by a return block. -/
public structure Site where
  callerSlots : Nat
  callee : Program
  args : List ValId
  paramTypes : List Ty
  dsts : List ValId
  resultTypes : List Ty
  continuationOps : Array Instr
  results : List ValId

@[expose] public def Site.check (s : Site) : Bool :=
  s.args.all (· < s.callerSlots) &&
  decide (s.args.length = s.paramTypes.length ∧ s.paramTypes.length ≤ s.callee.nVals) &&
  s.dsts.all (· < s.callerSlots) && decide (s.dsts.Nodup ∧ s.dsts.length = s.resultTypes.length) &&
  s.callee.arms.all (fun a =>
    decide ((a.params.map Prod.fst).Nodup ∧ Smir.Relocate.fits s.callee.nVals a.ops = true))

/-- The callee's arms are spliced after the dispatch arm; every callee return
jumps to the landing arm, which binds results and runs the continuation. -/
@[expose] public def Site.emit (s : Site) : Program :=
  let landing := 1 + s.callee.arms.size
  ⟨0, s.callerSlots + s.callee.nVals,
    #[⟨[], #[], .jump 1 s.args⟩] ++ shiftArms s.callerSlots 1 landing s.callee ++
    #[⟨s.dsts.zip s.resultTypes, s.continuationOps, .ret s.results⟩]⟩

/-- Recognize the source shape from the actual SMIR module. The callee must be
call-free, which `FromSmir.lower` certifies. -/
@[expose] public def inspect (funcs : Array Func) (fid : FuncId) : Option Site := do
  let caller ← funcs[fid]?
  let 0 := caller.entry | none
  let [⟨[], #[], .call target args dsts 1 []⟩, ⟨[], continuationOps, .ret results⟩] :=
    caller.blocks.toList | none
  let calleeFunc ← funcs[target]?
  let callee ← Fmir.FromSmir.lower calleeFunc
  return ⟨caller.nVals, callee, args, calleeFunc.signature.params, dsts,
    calleeFunc.signature.results, continuationOps, results⟩

@[expose] public def lower (funcs : Array Func) (fid : FuncId) : Option Program := do
  let site ← inspect funcs fid
  if site.check then some site.emit else none

end Revold.Fmir.InlineFunc
