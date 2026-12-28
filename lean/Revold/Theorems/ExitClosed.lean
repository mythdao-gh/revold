/-
Revold Theorems: exit-closed arm arrays and segment reach transfer.

A chain segment's arm array is *not* `Closed` at its own size: its landing arm
jumps one past it (into the next segment). It is `ExitClosed` instead — every
arm below the bound has targets at most the bound. `step_agree_exit` is the
step-level agreement for two arrays that agree below the bound and on the
parameters at the bound (the boundary arm is only ever read for its parameters,
by `Fmir.jump`), and `seg_exitClosed` discharges the predicate for a checked
site's segment. On top of it: a segment's interior reach transfers between the
chain array, its own chained form, and its returning (`emit`) form, in both
directions.
-/

module
public import Revold.Theorems.ChainSeg
public import Revold.Theorems.SpliceReach

set_option maxHeartbeats 600000
set_option autoImplicit false

namespace Revold.Theorems.ExitClosed
open Revold.Smir
open Revold.Theorems.SegmentChain
open Revold.Theorems.ChainSeg

/-- Every arm below `m` has its targets at or below `m` (non-strict): a chain
segment's callee return arms jump *to* its landing arm. -/
@[expose] public def ExitClosed (arms : Array Fmir.Arm) (m : Nat) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), i < m → arms[i]? = some a →
    (Fmir.InlineFunc.transferTargets a.transfer).all (· ≤ m) = true

/-- Two arm arrays agree below `m`, agree on parameters at `m`, and agree on
whether arm `m` exists. -/
@[expose] public def AgreeUpTo (a b : Array Fmir.Arm) (m : Nat) : Prop :=
  (∀ i, i < m → a[i]? = b[i]?) ∧
  (∀ (x y : Fmir.Arm), a[m]? = some x → b[m]? = some y → x.params = y.params) ∧
  ((a[m]? = none) ↔ (b[m]? = none))

public theorem memTo {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : x ∈ a.toList := by
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h
  have hm : a[i] ∈ a := Array.getElem_mem hi
  rw [Array.mem_def] at hm
  simpa [he] using hm

/-- A jump agrees when the target index is below the agreement bound, or is the
bound itself with matching parameters. -/
public theorem jump_agree (a b : Array Fmir.Arm) (m : Nat) (hagree : AgreeUpTo a b m)
    (d : BlockId) (hd : d ≤ m) (args : List ValId) (st : St) :
    Fmir.jump a d args st = Fmir.jump b d args st := by
  have hbind : a[d]?.bind (fun arm => Smir.bindArgs arm.params args st) =
      b[d]?.bind (fun arm => Smir.bindArgs arm.params args st) := by
    by_cases hlt : d < m
    · rw [hagree.1 d hlt]
    · have heq : d = m := Nat.le_antisymm hd (Nat.le_of_not_lt hlt)
      subst heq
      cases ha : a[d]? with
      | none =>
        have hb : b[d]? = none := hagree.2.2.mp ha
        simp only [hb, Option.bind_none]
      | some x =>
        cases hb : b[d]? with
        | none =>
          have hn : a[d]? = none := hagree.2.2.mpr hb
          rw [ha] at hn
          cases hn
        | some y =>
          have hp := hagree.2.1 x y ha hb
          simp only [Option.bind_some, hp]
  unfold Fmir.jump
  rw [hbind]

public theorem step_agree_exit (a b : Array Fmir.Arm) (m : Nat)
    (hagree : AgreeUpTo a b m)
    (ha : ExitClosed a m)
    (pc : BlockId) (hpc : pc < m) (st : St) :
    Fmir.step a pc st = Fmir.step b pc st := by
  have hpc' : a[pc]? = b[pc]? := hagree.1 pc hpc
  unfold Fmir.step
  rw [hpc']
  cases hap : b[pc]? with
  | none => rfl
  | some arm =>
    simp only
    have hpa : a[pc]? = some arm := by rw [hpc']; exact hap
    have aa := ha pc arm hpc hpa
    cases hr : Smir.runInstrsFrom st arm.ops 0 with
    | error r => rfl
    | ok next =>
      cases ht : arm.transfer with
      | ret _ => rfl
      | jump dst args =>
        simp only [ht, Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
          Bool.and_true, decide_eq_true_eq] at aa ⊢
        exact jump_agree a b m hagree dst aa args next
      | branch c yes ya no na =>
        simp only [ht, Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at aa ⊢
        cases hv : next.env[c]? with
        | none => rfl
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            by_cases hz : (c' != 0) = true
            · simp only [hz, ite_true]
              exact jump_agree a b m hagree yes aa.1 ya next
            · simp only [hz, Bool.false_eq_true, ite_false]
              exact jump_agree a b m hagree no aa.2 na next
          | _ => rfl
      | select sel tgts fb args =>
        simp only [ht, Fmir.InlineFunc.transferTargets, List.all_append, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at aa ⊢
        cases hv : next.env[sel]? with
        | none => rfl
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            have hdyn : (tgts[c'.toNat]?.getD fb) ≤ m := by
              cases hg : tgts[c'.toNat]? with
              | none => simpa [hg] using aa.2
              | some d =>
                simp only [Option.getD_some]
                exact decide_eq_true_eq.mp (List.all_eq_true.mp aa.1 d (memTo hg))
            exact jump_agree a b m hagree _ hdyn args next
          | _ => rfl
      | selectChecked sel tgts args =>
        simp only [ht, Fmir.InlineFunc.transferTargets] at aa ⊢
        cases hv : next.env[sel]? with
        | none => rfl
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            cases hg : tgts[c'.toNat]? with
            | none => rfl
            | some t =>
              cases t with
              | error r => rfl
              | ok d =>
                have hd : d ≤ m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, memTo hg, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp aa d hmem)
                exact jump_agree a b m hagree d hd args next
          | _ => rfl

private theorem list_shift_le (l : List BlockId) (n : Nat)
    (h : l.all (fun x => decide (x < n)) = true) :
    (l.map (fun x => 1 + x)).all (fun y => decide (y ≤ n + 1)) = true := by
  rw [List.all_eq_true] at h ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hx' : x < n := decide_eq_true_eq.mp (h x hx)
  have h2 : x + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.le_of_lt hx') 1
  rw [Nat.add_comm 1 x]
  exact decide_eq_true h2

/-- `shiftTransfer` (block offset 1) shifts targets by one, and a `ret`'s empty
target list becomes the singleton landing jump. -/
public theorem transferTargets_shiftTransfer (cs landing : Nat) (t : Fmir.Transfer) :
    Fmir.InlineFunc.transferTargets (Fmir.InlineFunc.shiftTransfer cs 1 landing t) =
      match t with
      | .ret _ => [landing]
      | _ => (Fmir.InlineFunc.transferTargets t).map (fun x => 1 + x) := by
  cases t with
  | jump dst args => rfl
  | branch c yes ya no na => rfl
  | select sel tgts fb args =>
    simp only [Fmir.InlineFunc.shiftTransfer, Fmir.InlineFunc.transferTargets]
    rw [Array.toList_map, List.map_append, List.map_cons, List.map_nil]
  | selectChecked sel tgts args =>
    simp only [Fmir.InlineFunc.shiftTransfer, Fmir.InlineFunc.transferTargets]
    rw [Array.toList_map, Revold.Theorems.ArmShift.filterMap_shift]
  | ret vals => rfl

/-- Raising the bound of an `all (· ≤ m)` check preserves it. -/
public theorem all_le_mono (l : List BlockId) (m m' : Nat) (hle : m ≤ m')
    (h : l.all (fun x => decide (x ≤ m)) = true) :
    l.all (fun x => decide (x ≤ m')) = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have := decide_eq_true_eq.mp (h x hx)
  exact decide_eq_true (Nat.le_trans this hle)

/-- A target list all below `n` shifts to targets all at most `n + 1`; a `ret`
shifts to the landing jump, which must be at most `n + 1`. -/
public theorem shiftTargets_le (cs landing : Nat) (t : Fmir.Transfer) (n : Nat)
    (hland : landing ≤ n + 1)
    (h : (Fmir.InlineFunc.transferTargets t).all (· < n) = true) :
    (Fmir.InlineFunc.transferTargets (Fmir.InlineFunc.shiftTransfer cs 1 landing t)).all
      (· ≤ n + 1) = true := by
  rw [transferTargets_shiftTransfer cs landing t]
  cases t with
  | ret vals =>
    simp only [Fmir.InlineFunc.transferTargets, List.all_nil] at h
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    exact hland
  | jump dst args => exact list_shift_le _ n h
  | branch c yes ya no na => exact list_shift_le _ n h
  | select sel tgts fb args => exact list_shift_le _ n h
  | selectChecked sel tgts args => exact list_shift_le _ n h

/-- A checked site's chain segment is exit-closed at its arm count: every arm's
targets are at most the arm count (callee return arms jump to the landing arm,
which jumps one past it). -/
public theorem seg_exitClosed (sg : Seg) (checked : sg.site.check = true)
    (hland : sg.landingDst ≤ sg.program.arms.size) :
    ExitClosed sg.program.arms sg.program.arms.size := by
  have hgood := (Revold.Theorems.InlineFunc.good_of_check sg.site checked).2
  have hsize : sg.program.arms.size = sg.site.callee.arms.size + 2 := seg_program_size sg
  intro i a hi found
  have region := Revold.Theorems.InlineFunc.emitWith_region sg.site.callee
    sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
    sg.site.resultTypes sg.site.continuationOps (.jump sg.landingDst sg.landingArgs) i a found
  obtain h0 | ⟨j, b, hbfound, hij, rfl⟩ | hlast := region
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    have he := Revold.Theorems.InlineFunc.entry_bound_of_check sg.site checked
    simp only [hsize]
    rw [Nat.add_comm 1 sg.site.callee.entry]
    exact Nat.le_trans (Nat.succ_le_of_lt he) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  · subst hij
    have tin := hgood j b hbfound
    have h := shiftTargets_le sg.site.callerSlots (1 + sg.site.callee.arms.size) b.transfer
      sg.site.callee.arms.size (by omega) tin
    simp only [Fmir.InlineFunc.shiftArm]
    rw [hsize]
    exact all_le_mono _ _ _ (by omega) h
  · obtain ⟨rfl, rfl⟩ := hlast
    simp only [Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    exact hland

/-- A successor of an arm below `m` stays at most `m` under `ExitClosed`. -/
public theorem step_next_exit (a : Array Fmir.Arm) (m : Nat) (ha : ExitClosed a m)
    (pc : BlockId) (hpc : pc < m) (st : St) (dst : BlockId) (st' : St)
    (hs : Fmir.step a pc st = .next dst st') : dst ≤ m := by
  unfold Fmir.step at hs
  cases found : a[pc]? with
  | none => simp only [found] at hs; cases hs
  | some arm =>
    have tin := ha pc arm hpc found
    simp only [found] at hs
    cases hr : Smir.runInstrsFrom st arm.ops 0 with
    | error r => simp only [hr] at hs; cases hs
    | ok next =>
      simp only [hr] at hs
      have hj : ∀ (d : BlockId) (jargs : List ValId), d ≤ m →
          Fmir.jump a d jargs next = .next dst st' → d = dst := by
        intro d jargs _ hjump
        unfold Fmir.jump at hjump
        cases hd : a[d]? with
        | none => simp only [hd] at hjump; cases hjump
        | some arm2 =>
          simp only [hd, Option.bind_some] at hjump
          cases hb : Smir.bindArgs arm2.params jargs next with
          | none => simp only [hb] at hjump; cases hjump
          | some b => simp only [hb] at hjump; injection hjump with h1 _
      cases htr : arm.transfer with
      | ret vals => simp only [htr] at hs; cases hs
      | jump d jargs =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at tin
        have := hj d jargs tin hs
        rw [← this]; exact tin
      | branch cond yes ya no na =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq] at tin
        cases hcv : next.env[cond]? with
        | none => simp only [hcv] at hs; cases hs
        | some v =>
          cases v with
          | i32 cv =>
            by_cases hc : (cv != 0) = true
            · simp only [hcv, hc, ite_true] at hs
              have := hj yes ya tin.1 hs; rw [← this]; exact tin.1
            · simp only [hcv, hc] at hs
              have := hj no na tin.2 hs; rw [← this]; exact tin.2
          | i64 _ => simp only [hcv] at hs; cases hs
          | funcref _ => simp only [hcv] at hs; cases hs
          | externref _ => simp only [hcv] at hs; cases hs
      | select sel tgts fb args =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq] at tin
        obtain ⟨hall0, hfb⟩ := tin
        have hall : ∀ (t : BlockId), t ∈ tgts.toList → t ≤ m := fun t ht2 =>
          decide_eq_true_eq.mp (List.all_eq_true.mp hall0 t ht2)
        cases hsv : next.env[sel]? with
        | none => simp only [hsv] at hs; cases hs
        | some v =>
          cases v with
          | i32 c =>
            cases hh : tgts[c.toNat]? with
            | none =>
              simp only [hsv, hh, Option.getD] at hs
              have := hj fb args hfb hs; rw [← this]; exact hfb
            | some t =>
              simp only [hsv, hh, Option.getD_some] at hs
              have ht : t ≤ m := hall t (memTo hh)
              have := hj t args ht hs; rw [← this]; exact ht
          | i64 _ => simp only [hsv] at hs; cases hs
          | funcref _ => simp only [hsv] at hs; cases hs
          | externref _ => simp only [hsv] at hs; cases hs
      | selectChecked sel tgts args =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        cases hsv : next.env[sel]? with
        | none => simp only [hsv] at hs; cases hs
        | some v =>
          cases v with
          | i32 c =>
            cases hh : tgts[c.toNat]? with
            | none => simp only [hsv, hh, Option.getD] at hs; cases hs
            | some e =>
              cases e with
              | error r => simp only [hsv, hh, Option.getD_some] at hs; cases hs
              | ok d =>
                simp only [hsv, hh, Option.getD_some] at hs
                have hb : d ≤ m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, memTo hh, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp tin d hmem)
                have := hj d args hb hs; rw [← this]; exact hb
          | i64 _ => simp only [hsv] at hs; cases hs
          | funcref _ => simp only [hsv] at hs; cases hs
          | externref _ => simp only [hsv] at hs; cases hs

open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.SegmentChain
open Revold.Theorems.ChainSeg

/-- A reach of the head segment's interior lifts into the chain array (the
forward form of `reaches_chain_head`). -/
public theorem reaches_chain_lift (sg : Seg) (tail : List Fmir.Program) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches sg.program.arms n pc st pc' st')
    (hclosed : PrefixClosed sg.program.arms (sg.program.arms.size - 1))
    (hbound : pc < sg.program.arms.size - 1) :
    Reaches (chainArms (sg.program :: tail)) n pc st pc' st' := by
  have hagree : ∀ i, i < sg.program.arms.size - 1 →
      sg.program.arms[i]? = (chainArms (sg.program :: tail))[i]? := by
    intro i hi
    show sg.program.arms[i]? =
      (sg.program.arms ++ Revold.Theorems.ArmShift.shiftArms sg.program.arms.size (chainArms tail))[i]?
    rw [Array.getElem?_append_left (by omega)]
  induction r with
  | zero => exact .zero _ _
  | @succ k p0 st0 d s p1 st1 hstep r' ih =>
    have hstepB : Fmir.step (chainArms (sg.program :: tail)) p0 st0 = .next d s := by
      have h := step_agree_below_prefix sg.program.arms (chainArms (sg.program :: tail))
        (sg.program.arms.size - 1) hagree hclosed p0 hbound st0
      rw [← h]
      exact hstep
    have hd : d < sg.program.arms.size - 1 :=
      step_next_below_prefix sg.program.arms (sg.program.arms.size - 1) hclosed p0 hbound st0 d s hstep
    exact .succ hstepB (ih hd)

/-- An interior reach of a segment's returning (`emit`) form is a reach of its
chained (`emitWith`) form: the forward direction of `seg_interior_reaches`. -/
public theorem seg_emit_reaches (sg : Seg) {n : Nat} {pc : BlockId} {st : St}
    {pc' : BlockId} {st' : St}
    (hclosed : PrefixClosed sg.program.arms (sg.program.arms.size - 1))
    (r : Reaches (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots sg.site.callerSlots
        (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
        sg.site.continuationOps sg.site.results).arms n pc st pc' st')
    (hbound : pc < sg.program.arms.size - 1) :
    Reaches sg.program.arms n pc st pc' st' := by
  have hsize : sg.program.arms.size = sg.site.callee.arms.size + 2 := seg_program_size sg
  have hagree : ∀ i, i < sg.program.arms.size - 1 →
      (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots sg.site.callerSlots
        (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
        sg.site.continuationOps sg.site.results).arms[i]? = sg.program.arms[i]? := by
    intro i hi
    have := emit_agree_below sg.site.callee sg.site.callerSlots sg.site.callerSlots
      (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
      sg.site.continuationOps sg.site.results
      (.jump sg.landingDst sg.landingArgs) i (by omega)
    exact this
  -- the emit form inherits the prefix closure from the emitWith form
  have hclosedE : PrefixClosed (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots
      sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
      sg.site.resultTypes sg.site.continuationOps sg.site.results).arms
      (sg.program.arms.size - 1) := by
    intro i a hi found
    rw [hagree i hi] at found
    exact hclosed i a hi found
  exact reaches_agree_below _ sg.program.arms _ hagree hclosedE r hbound



/-- A reach all of whose *steps* are taken at indices below `m`. Its final state
may be at `m`: a chain segment's interior reach ends on the landing arm, whose
index is `m`. This is exactly what the splice simulation produces. -/
public inductive ReachesBelow (arms : Array Fmir.Arm) (m : Nat) :
    (n : Nat) → (pc : BlockId) → (st : St) → (pc' : BlockId) → (st' : St) → Prop
  | zero (pc : BlockId) (st : St) : ReachesBelow arms m 0 pc st pc st
  | succ {n : Nat} {pc : BlockId} {st : St} {d : BlockId} {s : St}
      {pc' : BlockId} {st' : St}
      (hpc : pc < m) (hstep : Fmir.step arms pc st = .next d s)
      (r : ReachesBelow arms m n d s pc' st') :
      ReachesBelow arms m (n + 1) pc st pc' st'

/-- Every bounded reach is a reach. -/
public theorem ReachesBelow.reaches {arms : Array Fmir.Arm} {m : Nat} :
    ∀ {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St},
      ReachesBelow arms m n pc st pc' st' → Reaches arms n pc st pc' st'
  | _, _, _, _, _, .zero _ _ => .zero _ _
  | _, _, _, _, _, .succ _ hstep r => .succ hstep r.reaches

/-- Append one more step below `m` to a bounded reach. -/
public theorem ReachesBelow.snoc {arms : Array Fmir.Arm} {m : Nat} :
    ∀ {n : Nat} {pc : BlockId} {st : St} {pc1 : BlockId} {st1 : St},
      ReachesBelow arms m n pc st pc1 st1 → pc1 < m →
      ∀ {d : BlockId} {s : St}, Fmir.step arms pc1 st1 = .next d s →
        ReachesBelow arms m (n + 1) pc st d s
  | _, _, _, _, _, .zero _ _, hpc1, _, _, h => .succ hpc1 h (.zero _ _)
  | _, _pc, _st, _, _, .succ hpc hstep r, hpc1, _, _, h =>
    .succ hpc hstep (ReachesBelow.snoc r hpc1 h)

/-- Two exit-closed arm arrays agreeing up to `m` and on the parameters at `m`
have the same bounded reaches. -/
public theorem ReachesBelow.agree (a b : Array Fmir.Arm) (m : Nat)
    (hagree : AgreeUpTo a b m) (ha : ExitClosed a m)
    {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : ReachesBelow a m n pc st pc' st') :
    ReachesBelow b m n pc st pc' st' := by
  induction r with
  | zero pc st => exact .zero pc st
  | @succ k pc st d s pc' st' hpc hstep r' ih =>
    exact .succ hpc (by
      have h := step_agree_exit a b m hagree ha pc hpc st
      rw [← h]; exact hstep) ih



/-- The `emit` form and the segment's chained form agree on every arm below the
landing arm, agree on the landing arm's *parameters*, and both have a landing
arm there — so they are `AgreeUpTo` at the landing index. -/
public theorem seg_agreeUpTo (sg : Seg) :
    AgreeUpTo (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots sg.site.callerSlots
        (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
        sg.site.continuationOps sg.site.results).arms
      sg.program.arms (sg.program.arms.size - 1) := by
  have hsize : sg.program.arms.size = sg.site.callee.arms.size + 2 := seg_program_size sg
  have hlandIdx : sg.program.arms.size - 1 = sg.site.callee.arms.size + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := emit_agree_below sg.site.callee sg.site.callerSlots sg.site.callerSlots
      (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
      sg.site.continuationOps sg.site.results (.jump sg.landingDst sg.landingArgs) i
      (by omega)
    exact this
  · intro x y hx hy
    rw [hlandIdx] at hx hy
    rw [Fmir.InlineFunc.emit_landing] at hx
    rw [seg_landing] at hy
    injection hx with hx'; injection hy with hy'
    rw [← hx', ← hy']
  · rw [hlandIdx]
    rw [Fmir.InlineFunc.emit_landing]
    rw [seg_landing]
    constructor <;> intro h <;> cases h

/-- A segment's arms *below* the landing arm have targets at most `size - 1`: a
callee return arm jumps exactly to the landing arm, and the landing arm itself
is out of range. -/
public theorem seg_exitClosed_below (sg : Seg) (checked : sg.site.check = true) :
    ExitClosed sg.program.arms (sg.program.arms.size - 1) := by
  have hgood := (Revold.Theorems.InlineFunc.good_of_check sg.site checked).2
  have hsize : sg.program.arms.size = sg.site.callee.arms.size + 2 := seg_program_size sg
  intro i a hi found
  have hi' : i < sg.program.arms.size := by omega
  have region := Revold.Theorems.InlineFunc.emitWith_region sg.site.callee
    sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
    sg.site.resultTypes sg.site.continuationOps (.jump sg.landingDst sg.landingArgs) i a found
  obtain h0 | ⟨j, b, hbfound, hij, rfl⟩ | hlast := region
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq]
    have he := Revold.Theorems.InlineFunc.entry_bound_of_check sg.site checked
    simp only [hsize] at ⊢
    have h1 : 1 + sg.site.callee.entry ≤ sg.site.callee.arms.size + 1 := by
      rw [Nat.add_comm 1 sg.site.callee.entry]
      exact Nat.le_trans (Nat.succ_le_of_lt he) (Nat.le_succ _)
    exact h1
  · subst hij
    have tin := hgood j b hbfound
    have h := shiftTargets_le sg.site.callerSlots (1 + sg.site.callee.arms.size) b.transfer
      sg.site.callee.arms.size (by omega) tin
    simp only [Fmir.InlineFunc.shiftArm]
    simp only [hsize]
    exact all_le_mono _ _ _ (by omega) h
  · -- the landing arm is at index size - 1, contradicting i < size - 1
    obtain ⟨rfl, rfl⟩ := hlast
    simp only [hsize] at hi
    omega

/-- `AgreeUpTo` is symmetric. -/
public theorem AgreeUpTo.symm {a b : Array Fmir.Arm} {m : Nat}
    (h : AgreeUpTo a b m) : AgreeUpTo b a m :=
  ⟨fun i hi => (h.1 i hi).symm,
   fun x y hx hy => (h.2.1 y x hy hx).symm,
   h.2.2.symm⟩

/-- Exit-closure transfers between arrays agreeing up to the bound. -/
public theorem ExitClosed.of_agree {a b : Array Fmir.Arm} {m : Nat}
    (h : AgreeUpTo a b m) (hb : ExitClosed b m) : ExitClosed a m := by
  intro i arm hi found
  rw [h.1 i hi] at found
  exact hb i arm hi found

/-- An `emit`-form bounded reach of a checked segment's interior is a reach of
the segment's chained program. -/
public theorem emit_reaches_chainSeg (sg : Seg) (checked : sg.site.check = true)
    {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (hbelow : ReachesBelow (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots
        sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
        sg.site.resultTypes sg.site.continuationOps sg.site.results).arms
        (sg.program.arms.size - 1) n pc st pc' st') :
    Reaches sg.program.arms n pc st pc' st' := by
  have hagree := seg_agreeUpTo sg
  have hexitB := seg_exitClosed_below sg checked
  have hexitE : ExitClosed (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots
      sg.site.callerSlots (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts
      sg.site.resultTypes sg.site.continuationOps sg.site.results).arms
      (sg.program.arms.size - 1) := ExitClosed.of_agree hagree hexitB
  exact (ReachesBelow.agree
    (Fmir.InlineFunc.emit sg.site.callee sg.site.callerSlots sg.site.callerSlots
      (1 + sg.site.callee.arms.size) sg.site.args sg.site.dsts sg.site.resultTypes
      sg.site.continuationOps sg.site.results).arms
    sg.program.arms _ hagree hexitE hbelow).reaches



/-! ### Bounded splice reaches and segment lifting -/

open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.SpliceReach
open Revold.Theorems.ExitClosed
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

/-- `1 + i < n + 1` when `i < n`. -/
public theorem one_add_lt {i n : Nat} (h : i < n) : 1 + i < n + 1 := by
  rw [Nat.add_comm 1 i]
  exact Nat.succ_lt_succ h

/-- A callee reach's first state has an in-range index, given its end state does. -/
public theorem reach_start_lt {arms : Array Fmir.Arm} {n : Nat} {pc : BlockId} {st : St}
    {pc' : BlockId} {st' : St} (r : Reaches arms n pc st pc' st')
    (hend : pc' < arms.size) : pc < arms.size := by
  cases r with
  | zero => exact hend
  | succ hstep _ => exact step_pc_lt arms hstep

/-- A callee reach lifted into its splice has all its steps below the landing
arm. -/
public theorem spliceReaches_below (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) {n : Nat} {bid : BlockId} {st : St}
    {bid' : BlockId} {st' : St}
    (r : Reaches p.arms n bid st bid' st') :
    bid < p.arms.size → st.env.size = p.nVals →
    ReachesBelow (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont
        results).arms (p.arms.size + 1) n (1 + bid)
      (Revold.Theorems.Relocate.embed before after st) (1 + bid')
      (Revold.Theorems.Relocate.embed before after st') := by
  induction r with
  | zero => intro _ _; exact .zero _ _
  | @succ k bid0 st0 d s bid1 st1 hstep r' ih =>
    intro hbid hsize
    have hstepB := spliceStepNext before after p eargs dsts types cont results good bid0 hbid st0
      hsize d s hstep
    have hd : d < p.arms.size := step_next_bound p.arms bid0 st0 d s hstep
    have hsize' : s.env.size = p.nVals := by
      have h := step_env_size p.arms bid0 st0 d s hstep
      rw [h]; exact hsize
    exact .succ (one_add_lt hbid) hstepB (ih hd hsize')

/-- A callee reach that stops on a `ret` arm, lifted into its splice: the whole
reach is bounded (all steps below the landing arm) and ends on the landing arm. -/
public theorem spliceReaches_ret_below (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) {n : Nat} {pc : BlockId} {st : St}
    {bid : BlockId} {callee : St}
    (r : Reaches p.arms n pc st bid callee)
    (initSize : st.env.size = p.nVals)
    (vals : List Value) (mem : ByteArray)
    (hret : Fmir.step p.arms bid callee = .ret vals mem)
    (dstsRoom : dsts.all (· < before.size) = true) (unique : dsts.Nodup)
    (arity : dsts.length = types.length)
    (typed : vals.map Value.ty = types)
    (bound : St) (hbind : Smir.bindDsts ⟨before, mem⟩ dsts vals = some bound) :
    ∃ (next : St),
      ReachesBelow (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont
          results).arms (p.arms.size + 1) (n + 1) (1 + pc)
        (Revold.Theorems.Relocate.embed before after st)
        (p.arms.size + 1) (Revold.Theorems.Relocate.embed bound.env after next) := by
  obtain ⟨a, next, vids, ha, tr, hr, hv, hm⟩ := step_ret_inv p.arms bid callee vals mem hret
  have hb : bid < p.arms.size := (Array.getElem?_eq_some_iff.mp ha).1
  have hpc : pc < p.arms.size := reach_start_lt r hb
  have found : p.arms[bid]? = some p.arms[bid] := Array.getElem?_eq_getElem hb
  have aeq : p.arms[bid] = a := by rw [found] at ha; injection ha
  subst aeq
  have roomSize : callee.env.size = p.nVals := by
    have h := Revold.Theorems.SpliceReach.reaches_env_size p.arms r
    rw [h]; exact initSize
  have fits : Smir.Relocate.fits callee.env.size p.arms[bid].ops = true := by
    rw [roomSize]; exact good.ops bid p.arms[bid] found
  have rc := returnCase before after p eargs dsts types cont results good bid callee next
    p.arms[bid] found fits hr roomSize vids tr dstsRoom unique arity
  have htyped' : (vids.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types := by
    rw [← hv]; exact typed
  have hbindN : Smir.bindDsts ⟨before, next.mem⟩ dsts
      (vids.map (fun id => next.env[id]?.getD (.i32 0))) = some bound := by
    rw [← hm, ← hv]; exact hbind
  have stepEq : Fmir.step
      (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
      (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (p.arms.size + 1) (Revold.Theorems.Relocate.embed bound.env after next) := by
    rw [rc]
    simp only [htyped', hbindN, ite_true]
  have hb2 : (1 + bid) < p.arms.size + 1 := one_add_lt hb
  have rr := spliceReaches_below (before := before) (after := after) (p := p) (eargs := eargs)
    (dsts := dsts) (types := types) (cont := cont) (results := results) (good := good)
    r hpc initSize
  exact ⟨next, ReachesBelow.snoc rr hb2 stepEq⟩

open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.SegmentChain
open Revold.Theorems.ChainSeg
open Revold.Theorems.ExitClosed

/-- A segment's arm array and its position in the chain array agree up to the
landing index: they agree below it, the landing arm is the same arm (same
parameters), and both have an arm there. -/
public theorem seg_agreeUpTo_chain (sg : Seg) (tail : List Fmir.Program) :
    AgreeUpTo sg.program.arms (chainArms (sg.program :: tail))
      (sg.program.arms.size - 1) := by
  have hget : ∀ i, i < sg.program.arms.size →
      sg.program.arms[i]? = (chainArms (sg.program :: tail))[i]? := by
    intro i hi
    show sg.program.arms[i]? =
      (sg.program.arms ++ Revold.Theorems.ArmShift.shiftArms sg.program.arms.size
        (chainArms tail))[i]?
    rw [Array.getElem?_append_left (by omega)]
  have hsize : chainArms (sg.program :: tail) =
      sg.program.arms ++ Revold.Theorems.ArmShift.shiftArms sg.program.arms.size
        (chainArms tail) := rfl
  refine ⟨fun i hi => hget i (by omega), ?_, ?_⟩
  · intro x y hx hy
    have hx' : sg.program.arms[sg.program.arms.size - 1]? = some x := hx
    have hy' : (chainArms (sg.program :: tail))[sg.program.arms.size - 1]? = some y := hy
    have hlt : sg.program.arms.size - 1 < sg.program.arms.size := by
      have := seg_program_size sg
      omega
    have heq := hget _ hlt
    have h1 : some x = some y := by
      rw [← hx', heq]
      exact hy'
    injection h1 with h
    rw [h]
  · constructor
    · intro h
      have hlt : sg.program.arms.size - 1 < sg.program.arms.size := by
        have := seg_program_size sg
        omega
      rw [hget _ hlt] at h
      exact h
    · intro h
      have hlt : sg.program.arms.size - 1 < sg.program.arms.size := by
        have := seg_program_size sg
        omega
      rw [hget _ hlt]
      exact h

/-- A segment's interior reach lifts into the chain array. The array agrees with
the segment below the landing index and is exit-closed there; the reach's steps
are all below the landing index. -/
public theorem reaches_chain_lift_below (sg : Seg) (tail : List Fmir.Program)
    (checked : sg.site.check = true) {n : Nat} {pc : BlockId} {st : St}
    {pc' : BlockId} {st' : St}
    (r : ReachesBelow sg.program.arms (sg.program.arms.size - 1) n pc st pc' st') :
    Reaches (chainArms (sg.program :: tail)) n pc st pc' st' := by
  have hagree := seg_agreeUpTo_chain sg tail
  have hexit := seg_exitClosed_below sg checked
  exact (ReachesBelow.agree sg.program.arms (chainArms (sg.program :: tail))
    (sg.program.arms.size - 1) hagree hexit r).reaches

end Revold.Theorems.ExitClosed
