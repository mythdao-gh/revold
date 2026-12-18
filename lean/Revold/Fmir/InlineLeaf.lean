module

public import Revold.Fmir.Run
public import Revold.Smir.Relocate

set_option autoImplicit false

namespace Revold.Fmir.InlineLeaf

open Smir (Block BlockId Instr Func FuncId ValId Ty)

/-- One direct call to a leaf function. Each site gets a separate frame. -/
public structure Site where
  target : FuncId
  calleeSlots : Nat
  args : List ValId
  paramTypes : List Ty
  calleeOps : Array Instr
  calleeResults : List ValId
  resultTypes : List Ty
  dsts : List ValId

@[expose] public def Site.check (s : Site) (callerSlots : Nat) : Bool :=
  s.args.all (· < callerSlots) &&
  decide (s.args.length = s.paramTypes.length ∧ s.paramTypes.length ≤ s.calleeSlots) &&
  Smir.Relocate.fits s.calleeSlots s.calleeOps &&
  s.calleeResults.all (· < s.calleeSlots) &&
  s.dsts.all (· < callerSlots) && decide (s.dsts.Nodup ∧ s.dsts.length = s.resultTypes.length)

@[expose] public def Site.dispatch (s : Site) (pc : BlockId) (params : List (ValId × Ty))
    (ops : Array Instr) : Arm :=
  ⟨params, ops, .jump (pc + 1) s.args⟩

@[expose] public def Site.leaf (s : Site) (base pc : Nat) : Arm :=
  ⟨((List.range s.paramTypes.length).map (base + ·)).zip s.paramTypes,
    s.calleeOps.map (Smir.Relocate.instr base), .jump (pc + 2) (s.calleeResults.map (base + ·))⟩

/-- A linear caller CFG: calls to single-block leaf functions followed by a return. -/
public inductive Chain where
  | ret (ops : Array Instr) (results : List ValId)
  | call (ops : Array Instr) (site : Site) (tail : Chain)

@[expose] public def Chain.extraSlots : Chain → Nat
  | .ret .. => 0
  | .call _ s tail => s.calleeSlots + tail.extraSlots

@[expose] public def Chain.ticks : Chain → Nat
  | .ret .. => 1
  | .call _ _ tail => tail.ticks + 2

@[expose] public def Chain.arms : Chain → Nat → BlockId → List (ValId × Ty) → List Arm
  | .ret ops ids, _, _, params => [⟨params, ops, .ret ids⟩]
  | .call ops s tail, base, pc, params =>
    s.dispatch pc params ops :: s.leaf base pc ::
      tail.arms (base + s.calleeSlots) (pc + 2) (s.dsts.zip s.resultTypes)

@[expose] public def Chain.check (callerSlots : Nat) : Chain → Bool
  | .ret ops ids => Smir.Relocate.fits callerSlots ops && ids.all (· < callerSlots)
  | .call ops s tail => Smir.Relocate.fits callerSlots ops && s.check callerSlots && tail.check callerSlots

/-- Scan caller blocks in order. Non-sequential continuations, continuation
parameters and non-leaf callees are outside this lowering's domain. -/
@[expose] public def inspectFrom (funcs : Array Func) : BlockId → List Block → Option Chain
  | _, [] => none
  | pc, blk :: rest =>
    match blk, rest with
    | ⟨[], ops, .ret ids⟩, [] => some (.ret ops ids)
    | ⟨[], ops, .call target args dsts cont []⟩, _ =>
      if cont != pc + 1 then none else do
        let callee ← funcs[target]?
        let 0 := callee.entry | none
        let [⟨[], body, .ret ids⟩] := callee.blocks.toList | none
        let tail ← inspectFrom funcs (pc + 1) rest
        return .call ops ⟨target, callee.nVals, args, callee.signature.params, body, ids,
          callee.signature.results, dsts⟩ tail
    | _, _ => none

@[expose] public def lower (funcs : Array Func) (fid : FuncId) : Option Program := do
  let caller ← funcs[fid]?
  let 0 := caller.entry | none
  let chain ← inspectFrom funcs 0 caller.blocks.toList
  if chain.check caller.nVals then
    some ⟨0, caller.nVals + chain.extraSlots, (chain.arms caller.nVals 0 []).toArray⟩
  else none

end Revold.Fmir.InlineLeaf
