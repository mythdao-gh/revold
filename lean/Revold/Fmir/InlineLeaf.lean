module

public import Revold.Fmir.Run
public import Revold.Smir.Relocate

set_option autoImplicit false

namespace Revold.Fmir.InlineLeaf

open Smir (Instr Func ValId Ty)

/-- One direct call followed by a return block. The callee also has
one return block. This is the first splice supported by the inliner. -/
public structure Site where
  callerSlots : Nat
  calleeSlots : Nat
  args : List ValId
  paramTypes : List Ty
  calleeOps : Array Instr
  calleeResults : List ValId
  resultTypes : List Ty
  dsts : List ValId
  continuationOps : Array Instr
  results : List ValId

@[expose] public def Site.check (s : Site) : Bool :=
  s.args.all (· < s.callerSlots) &&
  decide (s.args.length = s.paramTypes.length ∧ s.paramTypes.length ≤ s.calleeSlots) &&
  Smir.Relocate.fits s.calleeSlots s.calleeOps &&
  s.calleeResults.all (· < s.calleeSlots) &&
  s.dsts.all (· < s.callerSlots) && decide (s.dsts.Nodup ∧ s.dsts.length = s.resultTypes.length) &&
  Smir.Relocate.fits s.callerSlots s.continuationOps && s.results.all (· < s.callerSlots)

/-- Separate typed edges initialize the callee and transfer the results.
The callee occupies the suffix of the dispatcher frame. -/
@[expose] public def Site.emit (s : Site) : Program :=
  ⟨0, s.callerSlots + s.calleeSlots, #[
    ⟨[], #[], .jump 1 s.args⟩,
    ⟨((List.range s.paramTypes.length).map (s.callerSlots + ·)).zip s.paramTypes,
      s.calleeOps.map (Smir.Relocate.instr s.callerSlots),
      .jump 2 (s.calleeResults.map (s.callerSlots + ·))⟩,
    ⟨s.dsts.zip s.resultTypes, s.continuationOps, .ret s.results⟩]⟩

/-- Recognize the source shape from the actual SMIR module, not from a
caller-provided claim about what its blocks contain. -/
@[expose] public def inspect (funcs : Array Func) (fid : Smir.FuncId) : Option Site := do
  let caller ← funcs[fid]?
  let 0 := caller.entry | none
  let [⟨[], ops, .call calleeId args dsts 1 []⟩, ⟨[], continuationOps, .ret results⟩] :=
    caller.blocks.toList | none
  if !ops.isEmpty then none else do
    let callee ← funcs[calleeId]?
    let 0 := callee.entry | none
    let [⟨[], body, .ret values⟩] := callee.blocks.toList | none
    return ⟨caller.nVals, callee.nVals, args, callee.signature.params, body, values, callee.signature.results,
      dsts, continuationOps, results⟩

@[expose] public def lower (funcs : Array Func) (fid : Smir.FuncId) : Option Program := do
  let site ← inspect funcs fid
  if site.check then some site.emit else none

end Revold.Fmir.InlineLeaf
