/-
Revold Theorems: chain segments.

A chain segment is a checked call site plus the `emitWith` landing jump into the
next segment. This module records that shape (`Seg`), its splice program, and
locates its landing arm (the arm just before the segment's end).
-/

module
public import Revold.Theorems.SegmentChain
public import Revold.Theorems.InlineFunc

set_option autoImplicit false

namespace Revold.Theorems.ChainSeg
open Revold.Smir
open Revold.Theorems.ArmShift
open Revold.Theorems.RunLocality
open Revold.Theorems.SegmentChain

/-- A chain segment: a site plus the `emitWith` landing jump into the next
segment, at the given slot offset and arm offset. -/
public structure Seg where
  site : Fmir.InlineFunc.Site
  landingDst : BlockId
  landingArgs : List ValId

/-- The segment's own splice program, with a jump landing arm. -/
@[expose] public def Seg.program (sg : Seg) : Fmir.Program :=
  Fmir.InlineFunc.emitWith sg.site.callee sg.site.callerSlots sg.site.callerSlots
    (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
    sg.site.continuationOps (.jump sg.landingDst sg.landingArgs)

/-- The landing arm of a segment's splice program. -/
public theorem seg_landing (sg : Seg) :
    sg.program.arms[sg.site.callee.arms.size + 1]? =
      some ⟨sg.site.dsts.zip sg.site.resultTypes, sg.site.continuationOps,
        .jump sg.landingDst sg.landingArgs⟩ := by
  unfold Seg.program
  exact Fmir.InlineFunc.emitWith_landing sg.site.callee sg.site.callerSlots
    sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
    sg.site.resultTypes sg.site.continuationOps (.jump sg.landingDst sg.landingArgs)

/-- The segment's arm count. -/
public theorem seg_program_size (sg : Seg) : sg.program.arms.size =
    sg.site.callee.arms.size + 2 := by
  unfold Seg.program Fmir.InlineFunc.emitWith
  simp
  omega

/-- A segment's landing arm at its index `size - 1`. -/
public theorem seg_landing_last (sg : Seg) :
    sg.program.arms[sg.program.arms.size - 1]? =
      some ⟨sg.site.dsts.zip sg.site.resultTypes, sg.site.continuationOps,
        .jump sg.landingDst sg.landingArgs⟩ := by
  rw [seg_program_size]
  have : sg.site.callee.arms.size + 2 - 1 = sg.site.callee.arms.size + 1 := by omega
  rw [this, seg_landing]



/-- A chain segment whose landing jump targets its own arm count continues in
the tail of the chain: its landing arm hands control to the next segment's
dispatch arm (index 0 of the tail). -/
public theorem seg_chain_landing_run (sg : Seg) (tail : List Fmir.Program) (n : Nat) (st : St)
    (hland : sg.landingDst = sg.program.arms.size) :
    Fmir.run (chainArms (sg.program :: tail)) (n + 1) (sg.program.arms.size - 1) st =
      (match Smir.runInstrsFrom st sg.site.continuationOps 0 with
       | .error t => .trap t
       | .ok next =>
         match (chainArms tail)[0]? with
         | none => .trap .unreachable
         | some arm =>
           match Smir.bindArgs arm.params sg.landingArgs next with
           | none => .trap .unreachable
           | some bound => Fmir.run (chainArms tail) n 0 bound) := by
  have hfound : sg.program.arms[sg.program.arms.size - 1]? =
      some ⟨sg.site.dsts.zip sg.site.resultTypes, sg.site.continuationOps,
        .jump sg.program.arms.size sg.landingArgs⟩ := by
    rw [seg_landing_last, ← hland]
  exact Revold.Theorems.SegmentChain.chain_landing_run_free sg.program.arms (chainArms tail)
    n st _ sg.site.continuationOps sg.landingArgs hfound

end Revold.Theorems.ChainSeg

