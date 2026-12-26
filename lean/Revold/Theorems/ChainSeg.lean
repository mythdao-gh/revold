/-
Revold Theorems: chain segments.

A chain segment is a checked call site plus the `emitWith` landing jump into the
next segment. This module records that shape (`Seg`), its splice program, and
locates its landing arm (the arm just before the segment's end).
-/

module
public import Revold.Theorems.SegmentChain
public import Revold.Theorems.Reaches
public import Revold.Theorems.InlineFunc

set_option autoImplicit false

namespace Revold.Theorems.ChainSeg
open Revold.Smir
open Revold.Theorems.ArmShift
open Revold.Theorems.RunLocality
open Revold.Theorems.SegmentChain
open Revold.Theorems.Reaches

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

/-- Two arm arrays agreeing below `m`, with one `PrefixClosed`, have the same
reaches inside the bound. -/
public theorem reaches_agree_below (a b : Array Fmir.Arm) (m : Nat)
    (hagree : ∀ i, i < m → a[i]? = b[i]?) (ha : PrefixClosed a m) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches a n pc st pc' st') (hpc : pc < m) :
    Reaches b n pc st pc' st' := by
  induction r with
  | zero => exact .zero (arms := b) _ _
  | @succ k pc0 st0 d s pc1 st1 hstep r' ih =>
    have hstepA : Fmir.step a pc0 st0 = .next d s := hstep
    have hstepB : Fmir.step b pc0 st0 = .next d s := by
      have h := step_agree_below_prefix a b m hagree ha pc0 hpc st0
      rw [← h]
      exact hstepA
    have hd : d < m := step_next_below_prefix a m ha pc0 hpc st0 d s hstepA
    exact .succ hstepB (ih hd)

/-- A reach of the head segment's interior (below its landing arm) is a reach of
the segment's own splice program. -/
public theorem reaches_chain_head (sg : Seg) (tail : List Fmir.Program) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches (chainArms (sg.program :: tail)) n pc st pc' st')
    (hclosed : PrefixClosed sg.program.arms (sg.program.arms.size - 1))
    (hbound : pc < sg.program.arms.size - 1) :
    Reaches sg.program.arms n pc st pc' st' :=
  reaches_agree_below (chainArms (sg.program :: tail)) sg.program.arms
    (sg.program.arms.size - 1)
    (fun i hi => by
      show (sg.program.arms ++ shiftArms sg.program.arms.size (chainArms tail))[i]? =
        sg.program.arms[i]?
      rw [Array.getElem?_append_left (by omega)])
    (by
      intro i arm hi found
      have hget : (chainArms (sg.program :: tail))[i]? = sg.program.arms[i]? := by
        show (sg.program.arms ++ shiftArms sg.program.arms.size (chainArms tail))[i]? =
          sg.program.arms[i]?
        rw [Array.getElem?_append_left (by omega)]
      rw [hget] at found
      exact hclosed i arm hi found)
    r hbound


/-- `emit` and `emitWith` agree on every arm below the landing arm: they differ
only in the landing transfer. -/
public theorem emit_agree_below (p : Fmir.Program) (cs base landing : Nat)
    (args : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (t : Fmir.Transfer)
    (i : Nat) (h : i < p.arms.size + 1) :
    (Fmir.InlineFunc.emit p cs base landing args dsts types cont results).arms[i]? =
      (Fmir.InlineFunc.emitWith p cs base landing args dsts types cont t).arms[i]? := by
  rw [Fmir.InlineFunc.emit_eq_emitWith]
  by_cases h0 : i = 0
  · subst h0
    rw [Fmir.InlineFunc.emitWith_entry, Fmir.InlineFunc.emitWith_entry]
  · have hj : i - 1 < p.arms.size := by omega
    have hidx : i - 1 + 1 = i := by omega
    have found : p.arms[i - 1]? = some p.arms[i - 1] := Array.getElem?_eq_getElem hj
    have e1 := Revold.Theorems.InlineFunc.armAtWith p cs base landing args dsts types cont
      (.ret results) (i - 1) (p.arms[i - 1]'hj) found
    have e2 := Revold.Theorems.InlineFunc.armAtWith p cs base landing args dsts types cont
      t (i - 1) (p.arms[i - 1]'hj) found
    rw [hidx] at e1 e2
    rw [e1, e2]


/-- The same segment as an `emit` (returning landing arm) and as its `emitWith`
(jump landing arm) program have the same interior reaches: an arm array prefix
below the landing arm agrees, and its targets stay inside it. -/
public theorem seg_interior_reaches (sg : Seg) {n : Nat} {pc : BlockId} {st : St}
    {pc' : BlockId} {st' : St}
    (hclosed : PrefixClosed sg.program.arms (sg.program.arms.size - 1))
    (r : Reaches sg.program.arms n pc st pc' st')
    (hbound : pc < sg.program.arms.size - 1) :
    Reaches (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots sg.site.callerSlots
        (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
        sg.site.continuationOps sg.site.results).arms n pc st pc' st' := by
  have hagree : ∀ i, i < sg.program.arms.size - 1 →
      sg.program.arms[i]? = (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots
        sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
        sg.site.resultTypes sg.site.continuationOps sg.site.results).arms[i]? := by
    intro i hi
    have hsize : sg.program.arms.size = sg.site.callee.arms.size + 2 := seg_program_size sg
    have := emit_agree_below sg.site.callee sg.site.callerSlots sg.site.callerSlots
      (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
      sg.site.continuationOps sg.site.results
      (.jump sg.landingDst sg.landingArgs) i (by omega)
    -- sg.program is emitWith
    exact this.symm
  exact reaches_agree_below sg.program.arms _ _ hagree hclosed r hbound


end Revold.Theorems.ChainSeg
