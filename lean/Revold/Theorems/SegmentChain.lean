/-
Revold Theorems: laying a chain of segments side by side in one arm array.

`chainArms` concatenates a list of segment programs: the head keeps its own
block indices, later segments are shifted by the accumulated arm count so their
targets address their own slice. This module proves the chain's target bound and
the run equations for its head and its tail, which are the induction steps of
the multi-site driver.
-/

module
public import Revold.Theorems.Chain

set_option autoImplicit false

namespace Revold.Theorems.SegmentChain
open Revold.Smir
open Revold.Theorems.ArmShift
open Revold.Theorems.RunLocality


/-- Running `n + 1` ticks is one step followed by `n` more. -/
public theorem run_succ (arms : Array Fmir.Arm) (n : Nat) (pc : BlockId) (st : St) :
    Fmir.run arms (n + 1) pc st =
      (match Fmir.step arms pc st with
       | .next pc' st' => Fmir.run arms n pc' st'
       | .ret v mm => .ret v mm
       | .trap t => .trap t) := by
  simp only [Fmir.run]
  cases Fmir.step arms pc st <;> rfl

/-- Laying a list of segments side by side: the head segment keeps its own
offsets, the rest are shifted by the head's arm count (so their targets point
into their own slice of the combined array). -/
@[expose] public def chainArms : List Fmir.Program → Array Fmir.Arm
  | [] => #[]
  | s :: rest => s.arms ++ shiftArms s.arms.size (chainArms rest)

public theorem chainArms_size : ∀ (l : List Fmir.Program),
    (chainArms l).size = (l.map (fun p => p.arms.size)).sum
  | [] => rfl
  | s :: rest => by
    simp only [chainArms, Array.size_append, shiftArms_size, chainArms_size rest,
      List.map_cons, List.sum_cons]

/-- A list of targets below `m` stays below any larger bound. -/
public theorem all_lt_mono (l : List BlockId) (m m' : Nat) (h : l.all (· < m) = true)
    (le : m ≤ m') : l.all (· < m') = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h.1) le), ih h.2⟩

public theorem targetsBelow_of_le (arms : Array Fmir.Arm) (m m' : Nat)
    (h : TargetsBelow arms m) (le : m ≤ m') : TargetsBelow arms m' :=
  fun i a found => all_lt_mono _ m m' (h i a found) le

/-- Every segment keeps its targets inside itself ⇒ the whole chain does. -/
public theorem targetsBelow_chainArms : ∀ (l : List Fmir.Program),
    (∀ p ∈ l, TargetsBelow p.arms p.arms.size) →
      TargetsBelow (chainArms l) (chainArms l).size
  | [], _ => by
    intro i a found
    simp only [chainArms, Array.getElem?_empty] at found
    cases found
  | s :: rest, hall => by
    have hhead : TargetsBelow s.arms s.arms.size := hall s (List.mem_cons_self ..)
    have htail : ∀ p ∈ rest, TargetsBelow p.arms p.arms.size :=
      fun p hp => hall p (List.mem_cons_of_mem _ hp)
    have ih := targetsBelow_chainArms rest htail
    have hshift : TargetsBelow (shiftArms s.arms.size (chainArms rest))
        (s.arms.size + (chainArms rest).size) :=
      targetsBelow_shiftArms s.arms.size (chainArms rest) (chainArms rest).size ih
    have hsize : (chainArms (s :: rest)).size = s.arms.size + (chainArms rest).size := by
      simp only [chainArms, Array.size_append, shiftArms_size]
    intro i a found
    by_cases hi : i < s.arms.size
    · have hleft : (chainArms (s :: rest))[i]? = s.arms[i]? := by
        simp only [chainArms]
        exact Array.getElem?_append_left hi
      rw [hleft] at found
      exact all_lt_mono _ _ _ (hhead i a found) (by rw [hsize]; exact Nat.le_add_right _ _)
    · have hright : (chainArms (s :: rest))[i]? =
          (shiftArms s.arms.size (chainArms rest))[i - s.arms.size]? := by
        simp only [chainArms]
        exact Array.getElem?_append_right (Nat.le_of_not_lt hi)
      rw [hright] at found
      have t := hshift (i - s.arms.size) a found
      have : (Fmir.InlineFunc.transferTargets a.transfer).all
          (fun x => decide (x < (chainArms (s :: rest)).size)) = true := by
        rw [hsize]; exact t
      exact this


/-- The head segment of a chain runs as the segment alone. -/
public theorem run_chain_head (s : Fmir.Program) (rest : List Fmir.Program) (n : Nat)
    (pc : BlockId) (st : St) (hseg : TargetsBelow s.arms s.arms.size)
    (hpc : pc < s.arms.size) :
    Fmir.run (chainArms (s :: rest)) n pc st = Fmir.run s.arms n pc st := by
  have hclosed : Closed s.arms := hseg
  show Fmir.run (s.arms ++ shiftArms s.arms.size (chainArms rest)) n pc st =
    Fmir.run s.arms n pc st
  exact run_append_closed s.arms (shiftArms s.arms.size (chainArms rest)) hclosed n pc st hpc

/-- The tail of a chain, started at its offset, runs as the tail chain alone. -/
public theorem run_chain_tail (s : Fmir.Program) (rest : List Fmir.Program) (n : Nat)
    (j : BlockId) (st : St) (hseg : TargetsBelow s.arms s.arms.size)
    (hrest : ∀ p ∈ rest, TargetsBelow p.arms p.arms.size) (hj : j < (chainArms rest).size) :
    Fmir.run (chainArms (s :: rest)) n (s.arms.size + j) st =
      Fmir.run (chainArms rest) n j st := by
  have htail : TargetsBelow (chainArms rest) (chainArms rest).size :=
    targetsBelow_chainArms rest hrest
  have hpre : TargetsBelow s.arms (s.arms.size + (chainArms rest).size) :=
    targetsBelow_of_le s.arms _ _ hseg (Nat.le_add_right _ _)
  have h := Revold.Theorems.Chain.run_segment s.arms (chainArms rest) #[] n j st htail hpre hj
  have hnil : ((s.arms ++ shiftArms s.arms.size (chainArms rest)) ++ #[]) =
      s.arms ++ shiftArms s.arms.size (chainArms rest) := by
    simp only [Array.append_empty]
  rw [hnil] at h
  exact h


/-- A jump out of a segment into the shifted tail: the target index is
translated, and the bound state comes from the tail arm's params. -/
public theorem jump_chain_cross (seg post : Array Fmir.Arm) (j : BlockId)
    (args : List ValId) (st : St) :
    Fmir.jump (seg ++ shiftArms seg.size post) (seg.size + j) args st =
      (match post[j]? with
       | none => .trap .unreachable
       | some arm =>
         match Smir.bindArgs arm.params args st with
         | none => .trap .unreachable
         | some bound => .next (seg.size + j) bound) := by
  unfold Fmir.jump
  rw [Revold.Theorems.ArmShift.getElem?_append_shiftArms seg post j]
  cases h : post[j]? with
  | none => simp only [Option.map_none, Option.bind_none]
  | some arm =>
    simp only [Option.map_some, Option.bind_some, shiftArm]
    cases Smir.bindArgs arm.params args st with
    | none => rfl
    | some bound => rfl

/-- The step at a segment arm whose transfer jumps out of the segment: the
combined step continues with the translated jump into the tail. -/
public theorem step_chain_cross (seg post : Array Fmir.Arm) (pc : BlockId) (st : St)
    (arm : Fmir.Arm) (found : seg[pc]? = some arm) (j : BlockId) (args : List ValId)
    (htr : arm.transfer = .jump (seg.size + j) args) :
    Fmir.step (seg ++ shiftArms seg.size post) pc st =
      (match Smir.runInstrsFrom st arm.ops 0 with
       | .error r => .trap r
       | .ok next => Fmir.jump (seg ++ shiftArms seg.size post) (seg.size + j) args next) := by
  have hpc : (seg ++ shiftArms seg.size post)[pc]? = some arm := by
    rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp found).1]
    exact found
  unfold Fmir.step
  rw [hpc]
  dsimp only
  cases hr : Smir.runInstrsFrom st arm.ops 0 with
  | error r => rfl
  | ok next =>
    rw [htr]


/-- Each segment of a list paired with its cumulative arm offset. -/
@[expose] public def chainOffs : List Fmir.Program → Nat → List (Fmir.Program × Nat)
  | [], _ => []
  | s :: rest, off => (s, off) :: chainOffs rest (off + s.arms.size)

public theorem chainOffs_ge : ∀ (l : List Fmir.Program) (base : Nat) (s : Fmir.Program)
    (off : Nat), (s, off) ∈ chainOffs l base → base ≤ off
  | [], _, _, _, h => absurd h (List.not_mem_nil)
  | s0 :: rest, base, s, off, h => by
    simp only [chainOffs, List.mem_cons] at h
    rcases h with he | hmem
    · injection he with h1 h2
      omega
    · have := chainOffs_ge rest (base + s0.arms.size) s off hmem
      omega

/-- A segment's arms sit at its cumulative offset in the chain array, shifted by
that same offset. -/
public theorem chainArms_get : ∀ (l : List Fmir.Program) (base : Nat) (s : Fmir.Program)
    (off : Nat) (i : BlockId),
    (s, off) ∈ chainOffs l base → i < s.arms.size →
      (chainArms l)[off - base + i]? = (s.arms[i]?).map (shiftArm (off - base))
  | [], _, _, _, _, h, _ => absurd h (List.not_mem_nil)
  | s0 :: rest, base, s, off, i, h, hi => by
    have hoff := chainOffs_ge (s0 :: rest) base s off h
    simp only [chainOffs, List.mem_cons] at h
    have hhead : (chainArms (s0 :: rest)) = s0.arms ++
        shiftArms s0.arms.size (chainArms rest) := rfl
    rcases h with he | hmem
    · injection he with h1 h2
      have hzero : off - base = 0 := by omega
      subst h1
      have hmap0 : Option.map (shiftArm 0) (s.arms[i]?) = s.arms[i]? := by
        rw [show (shiftArm 0 : Fmir.Arm → Fmir.Arm) = id from funext shiftArm_zero]
        exact congrFun Option.map_id _
      rw [hzero, Nat.zero_add, hmap0, hhead, Array.getElem?_append_left hi]
    · have hb' := chainOffs_ge rest (base + s0.arms.size) s off hmem
      have hih := chainArms_get rest (base + s0.arms.size) s off i hmem hi
      have hidx : off - base + i = s0.arms.size + (off - (base + s0.arms.size) + i) := by
        omega
      rw [hhead, hidx]
      have hbound : s0.arms.size ≤ s0.arms.size + (off - (base + s0.arms.size) + i) := by
        omega
      rw [Array.getElem?_append_right (xs := s0.arms)
        (ys := shiftArms s0.arms.size (chainArms rest)) hbound]
      have hsub : s0.arms.size + (off - (base + s0.arms.size) + i) - s0.arms.size =
          off - (base + s0.arms.size) + i := by omega
      rw [hsub, shiftArms_getElem?, hih]
      have hfun : (shiftArm s0.arms.size ∘ shiftArm (off - (base + s0.arms.size))) =
          shiftArm (off - base) := by
        have hsplit : off - base = s0.arms.size + (off - (base + s0.arms.size)) := by omega
        rw [hsplit]
        funext a
        exact shiftArm_add s0.arms.size (off - (base + s0.arms.size)) a
      simp only [Option.map_map]
      rw [hfun]


/-- The head segment's landing arm steps into the tail segment's dispatch arm:
run the landing arm's continuation ops, then jump to the arm just past the
segment (`seg.size`), binding the next segment's arm parameters from `jargs`. -/
public theorem chain_landing_step (seg post : Array Fmir.Arm) (st : St)
    (params : List (ValId × Ty)) (cont : Array Instr) (jargs : List ValId)
    (found : seg[seg.size - 1]? = some ⟨params, cont, .jump seg.size jargs⟩) :
    Fmir.step (seg ++ shiftArms seg.size post) (seg.size - 1) st =
      (match Smir.runInstrsFrom st cont 0 with
       | .error r => .trap r
       | .ok next =>
         match post[0]? with
         | none => .trap .unreachable
         | some arm =>
           match Smir.bindArgs arm.params jargs next with
           | none => .trap .unreachable
           | some bound => .next seg.size bound) := by
  have h0 : seg.size = seg.size + 0 := (Nat.add_zero _).symm
  have h1 := step_chain_cross seg post (seg.size - 1) st
    ⟨params, cont, .jump (seg.size + 0) jargs⟩ found 0 jargs (by simp)
  rw [h1]
  cases hr : Smir.runInstrsFrom st cont 0 with
  | error r => rfl
  | ok next =>
    simp only
    have hjc := jump_chain_cross seg post 0 jargs next
    simp only [Nat.add_zero] at hjc
    exact hjc


/-- After the landing arm's jump, the chain continues at the tail's entry index. -/
public theorem run_shift_zero (seg post : Array Fmir.Arm) (n : Nat) (st : St)
    (hpost : TargetsBelow post post.size) :
    Fmir.run (seg ++ shiftArms seg.size post) n seg.size st =
      Fmir.run post n 0 st := by
  have h := run_shift seg post hpost n 0 st
  simpa only [Nat.add_zero] using h

/-- Running the landing arm of a chained segment: the continuation ops run, the
next segment's dispatch arm binds `jargs`, and the run continues in the tail. -/
public theorem chain_landing_run (seg post : Array Fmir.Arm) (n : Nat) (st : St)
    (params : List (ValId × Ty)) (cont : Array Instr) (jargs : List ValId)
    (found : seg[seg.size - 1]? = some ⟨params, cont, .jump seg.size jargs⟩)
    (hpost : TargetsBelow post post.size) :
    Fmir.run (seg ++ shiftArms seg.size post) (n + 1) (seg.size - 1) st =
      (match Smir.runInstrsFrom st cont 0 with
       | .error r => .trap r
       | .ok next =>
         match post[0]? with
         | none => .trap .unreachable
         | some arm =>
           match Smir.bindArgs arm.params jargs next with
           | none => .trap .unreachable
           | some bound => Fmir.run post n 0 bound) := by
  have hstep := chain_landing_step seg post st params cont jargs found
  simp only [Fmir.run, hstep]
  cases hr : Smir.runInstrsFrom st cont 0 with
  | error r => rfl
  | ok next =>
    simp only
    cases hp : post[0]? with
    | none => rfl
    | some arm =>
      simp only
      cases hb : Smir.bindArgs arm.params jargs next with
      | none => simp only
      | some bound =>
        simp only
        exact run_shift_zero seg post n bound hpost


/-- The landing arm of `emitWith` with a jump transfer: run the continuation
ops, bind the target arm's params from the jump args, then continue at the
target with `n` ticks. This is the chained analogue of `landingRun`. -/
public theorem emitWith_landing_run (p : Fmir.Program) (eargs dsts : List ValId)
    (types : List Ty) (cont : Array Instr) (dst : BlockId) (jargs : List ValId)
    (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true) (n : Nat) :
    Fmir.run (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
        types cont (.jump dst jargs)).arms
      (n + 1) (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      (match runInstrsFrom pre cont 0 with
       | .error t => .trap t
       | .ok next =>
         match (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
             types cont (.jump dst jargs)).arms[dst]? with
         | none => .trap .unreachable
         | some arm =>
           match Smir.bindArgs arm.params jargs (⟨next.env ++ past, next.mem⟩ : St) with
           | none => .trap .unreachable
           | some bound => Fmir.run (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size
               (p.arms.size + 1) eargs dsts types cont (.jump dst jargs)).arms n dst bound) := by
  rw [run_succ]
  rw [Revold.Theorems.InlineFunc.landingJumpStep p eargs dsts types cont dst jargs pre past fits]
  cases hr : runInstrsFrom pre cont 0 with
  | error t => rfl
  | ok next =>
    simp only
    cases hf : (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
        types cont (.jump dst jargs)).arms[dst]? with
    | none => rfl
    | some arm =>
      simp only
      cases hb : Smir.bindArgs arm.params jargs (⟨next.env ++ past, next.mem⟩ : St) with
      | none => rfl
      | some bound => simp only


/-- Shifting a transfer shifts each of its targets by the same offset. -/
public theorem transferTargets_shiftTargets (off : Nat) (t : Fmir.Transfer) :
    Fmir.InlineFunc.transferTargets (shiftTargets off t) =
      (Fmir.InlineFunc.transferTargets t).map (fun x => off + x) := by
  cases t with
  | jump dst args => rfl
  | branch c yes ya no na => rfl
  | select sel tgts fb args =>
    simp only [shiftTargets, Fmir.InlineFunc.transferTargets, List.map_append, List.map_cons,
      List.map_nil, Array.toList_map]
  | selectChecked sel tgts args =>
    simp only [shiftTargets, Fmir.InlineFunc.transferTargets, Array.toList_map]
    exact filterMap_shift off tgts.toList
  | ret vals => rfl


/-- Shifting a list of targets shifts the bound check by the same offset. -/
public theorem all_shift_lt (l : List BlockId) (off m : Nat)
    (h : (l.map (fun x => off + x)).all (fun y => decide (y < m)) = true) :
    l.all (fun x => decide (off + x < m)) = true := by
  have : (fun y => decide (y < m)) ∘ (fun x => off + x) =
      (fun x => decide (off + x < m)) := rfl
  rw [List.all_map] at h
  simpa only [Function.comp_def] using h

/-- Adding a constant to both the base and the offset preserves membership. -/
public theorem chainOffs_shift : ∀ (l : List Fmir.Program) (base c : Nat)
    (s : Fmir.Program) (off : Nat), (s, off) ∈ chainOffs l base →
      (s, off + c) ∈ chainOffs l (base + c)
  | [], _, _, _, _, h => absurd h (List.not_mem_nil)
  | s0 :: rest, base, c, s, off, h => by
    simp only [chainOffs, List.mem_cons] at h
    rcases h with he | hmem
    · injection he with h1 h2
      subst h1; subst h2
      simp only [chainOffs, List.mem_cons]
      left
      trivial
    · simp only [chainOffs, List.mem_cons]
      right
      have h' := chainOffs_shift rest (base + s0.arms.size) c s off hmem
      have e1 : base + c + s0.arms.size = base + s0.arms.size + c := by omega
      rw [e1]
      exact h'

/-- Every index of the combined chain array belongs to some segment, at that
segment's cumulative offset. -/
public theorem chainArms_cases : ∀ (l : List Fmir.Program) (base j : Nat),
    j - base < (chainArms l).size → base ≤ j →
    ∃ (s : Fmir.Program) (off i : Nat), (s, off) ∈ chainOffs l base ∧
      off + i = j ∧ i < s.arms.size
  | [], base, j, h, _ => by simp [chainArms] at h
  | s :: rest, base, j, h, hbj => by
    by_cases hj : j - base < s.arms.size
    · exact ⟨s, base, j - base, by simp [chainOffs], by omega, hj⟩
    · have htail : j - (base + s.arms.size) < (chainArms rest).size := by
        simp only [chainArms, Array.size_append, shiftArms_size] at h
        omega
      obtain ⟨s', off', i', hmem, heq, hi⟩ :=
        chainArms_cases rest (base + s.arms.size) j htail (by omega)
      refine ⟨s', off', i', ?_, heq, hi⟩
      simp only [chainOffs, List.mem_cons]
      right
      exact hmem

/-- A segment's targets all stay inside the combined chain, counted from its own
offset. -/
@[expose] public def ChainTargets (l : List Fmir.Program) : Prop :=
  ∀ (s : Fmir.Program) (off i : Nat) (a : Fmir.Arm),
    (s, off) ∈ chainOffs l 0 → s.arms[i]? = some a →
      (Fmir.InlineFunc.transferTargets a.transfer).all
        (fun t => decide (off + t < (chainArms l).size)) = true

/-- The combined chain is `Closed` when each segment's targets stay inside it. -/
public theorem closed_chainArms (l : List Fmir.Program) (ht : ChainTargets l) :
    Closed (chainArms l) := by
  intro j a found
  have hj : j < (chainArms l).size := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨s, off, i, hmem, heq, hi⟩ := chainArms_cases l 0 j (by simpa using hj) (by omega)
  have hget : (chainArms l)[j]? = (s.arms[i]?).map (shiftArm off) := by
    rw [← heq]
    have := chainArms_get l 0 s off i hmem hi
    simpa using this
  rw [hget] at found
  cases hs : s.arms[i]? with
  | none => simp only [hs] at found; cases found
  | some b =>
    simp only [hs, Option.map_some] at found
    injection found with ha
    subst ha
    have t := ht s off i b hmem hs
    show ((Fmir.InlineFunc.transferTargets (shiftTargets off b.transfer)).all
      fun x => decide (x < (chainArms l).size)) = true
    rw [transferTargets_shiftTargets, List.all_map]
    exact t


/-- Bound-free `chain_landing_run`: a chained segment's landing arm hands
control to the next segment's dispatch arm, with no target-bound hypothesis. -/
public theorem chain_landing_run_free (seg post : Array Fmir.Arm) (n : Nat) (st : St)
    (params : List (ValId × Ty)) (cont : Array Instr) (jargs : List ValId)
    (found : seg[seg.size - 1]? = some ⟨params, cont, .jump seg.size jargs⟩) :
    Fmir.run (seg ++ shiftArms seg.size post) (n + 1) (seg.size - 1) st =
      (match Smir.runInstrsFrom st cont 0 with
       | .error r => .trap r
       | .ok next =>
         match post[0]? with
         | none => .trap .unreachable
         | some arm =>
           match Smir.bindArgs arm.params jargs next with
           | none => .trap .unreachable
           | some bound => Fmir.run post n 0 bound) := by
  have hstep := chain_landing_step seg post st params cont jargs found
  simp only [Fmir.run, hstep]
  cases hr : Smir.runInstrsFrom st cont 0 with
  | error r => rfl
  | ok next =>
    simp only
    cases hp : post[0]? with
    | none => rfl
    | some arm =>
      simp only
      cases hb : Smir.bindArgs arm.params jargs next with
      | none => simp only
      | some bound =>
        simp only
        have h := run_shift_noBound seg post n 0 bound
        simpa only [Nat.add_zero] using h


private theorem mem_toList {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    x ∈ a.toList := by
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h
  have hm : a[i] ∈ a := Array.getElem_mem hi
  rw [Array.mem_def] at hm
  simpa [he] using hm

public theorem jump_agree_target (a b : Array Fmir.Arm) (d : BlockId) (args : List ValId)
    (st : St) (h : a[d]? = b[d]?) :
    Fmir.jump a d args st = Fmir.jump b d args st := by
  unfold Fmir.jump
  rw [h]

/-- Two arm arrays agreeing below `m`, whose arms below `m` only target indices
below `m`, step identically at any index below `m`. -/
public theorem step_agree_below (a b : Array Fmir.Arm) (m : Nat)
    (hagree : ∀ i, i < m → a[i]? = b[i]?)
    (ha : TargetsBelow a m)
    (pc : BlockId) (hpc : pc < m) (st : St) :
    Fmir.step a pc st = Fmir.step b pc st := by
  have hpc' : a[pc]? = b[pc]? := hagree pc hpc
  unfold Fmir.step
  rw [hpc']
  cases hap : b[pc]? with
  | none => rfl
  | some arm =>
    simp only
    have hpa : a[pc]? = some arm := by rw [hpc']; exact hap
    have aa := ha pc arm hpa
    cases hr : Smir.runInstrsFrom st arm.ops 0 with
    | error r => rfl
    | ok next =>
      cases ht : arm.transfer with
      | ret vals => rfl
      | jump dst args =>
        simp only [ht, Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
          Bool.and_true, decide_eq_true_eq] at aa ⊢
        exact jump_agree_target a b dst args next (hagree dst aa)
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
              exact jump_agree_target a b yes ya next (hagree yes aa.1)
            · simp only [hz, Bool.false_eq_true, ite_false]
              exact jump_agree_target a b no na next (hagree no aa.2)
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
            have hdyn : (tgts[c'.toNat]?.getD fb) < m := by
              cases hg : tgts[c'.toNat]? with
              | none => simpa [hg] using aa.2
              | some d =>
                simp only [Option.getD_some]
                exact decide_eq_true_eq.mp (List.all_eq_true.mp aa.1 d (mem_toList hg))
            exact jump_agree_target a b _ args next (hagree _ hdyn)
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
                have hd : d < m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, mem_toList hg, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp aa d hmem)
                exact jump_agree_target a b d args next (hagree d hd)
          | _ => rfl


/-- A step from an in-range arm of a `TargetsBelow m` array lands below `m`. -/
public theorem step_next_below (a : Array Fmir.Arm) (m : Nat) (ha : TargetsBelow a m)
    (pc : BlockId) (st : St) (dst : BlockId) (st' : St)
    (hs : Fmir.step a pc st = .next dst st') : dst < m := by
  unfold Fmir.step at hs
  cases found : a[pc]? with
  | none => simp only [found] at hs; cases hs
  | some arm =>
    have tin := ha pc arm found
    simp only [found] at hs
    cases hr : runInstrsFrom st arm.ops 0 with
    | error r => simp only [hr] at hs; cases hs
    | ok next =>
      simp only [hr] at hs
      have hj : ∀ (d : BlockId) (jargs : List ValId) (bound : d < m),
          Fmir.jump a d jargs next = .next dst st' → d = dst := by
        intro d jargs bound hjump
        unfold Fmir.jump at hjump
        cases hd : a[d]? with
        | none => simp only [hd] at hjump; cases hjump
        | some arm =>
          simp only [hd, Option.bind_some] at hjump
          cases hb : Smir.bindArgs arm.params jargs next with
          | none => simp only [hb] at hjump; cases hjump
          | some b => simp only [hb] at hjump; injection hjump with h1 _
      cases htr : arm.transfer with
      | ret vals => simp only [htr] at hs; cases hs
      | jump d jargs =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at tin
        have h := hj d jargs tin hs
        rw [← h]; exact tin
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
              have h := hj yes ya tin.1 hs; rw [← h]; exact tin.1
            · simp only [hcv, hc] at hs
              have h := hj no na tin.2 hs; rw [← h]; exact tin.2
          | i64 _ => simp only [hcv] at hs; cases hs
          | funcref _ => simp only [hcv] at hs; cases hs
          | externref _ => simp only [hcv] at hs; cases hs
      | select sel tgts fb args =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq] at tin
        obtain ⟨hall0, hfb⟩ := tin
        have hall : ∀ (t : BlockId), t ∈ tgts.toList → t < m := fun t ht2 =>
          decide_eq_true_eq.mp (List.all_eq_true.mp hall0 t ht2)
        cases hsv : next.env[sel]? with
        | none => simp only [hsv] at hs; cases hs
        | some v =>
          cases v with
          | i32 c =>
            cases hh : tgts[c.toNat]? with
            | none =>
              simp only [hsv, hh, Option.getD] at hs
              have h := hj fb args hfb hs; rw [← h]; exact hfb
            | some t =>
              simp only [hsv, hh, Option.getD_some] at hs
              have ht : t < m := hall t (mem_toList hh)
              have h := hj t args ht hs; rw [← h]; exact ht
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
                have hb : d < m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, mem_toList hh, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp tin d hmem)
                have h := hj d args hb hs; rw [← h]; exact hb
          | i64 _ => simp only [hsv] at hs; cases hs
          | funcref _ => simp only [hsv] at hs; cases hs
          | externref _ => simp only [hsv] at hs; cases hs

/-- Run-level: arrays agreeing below `m`, whose arms below `m` keep their
targets below `m`, run identically from any in-range start. -/
public theorem run_agree_below (a b : Array Fmir.Arm) (m : Nat)
    (hagree : ∀ i, i < m → a[i]? = b[i]?)
    (ha : TargetsBelow a m) (hb : TargetsBelow b m) :
    ∀ (n : Nat) (pc : BlockId) (st : St), pc < m →
      Fmir.run a n pc st = Fmir.run b n pc st := by
  intro n
  induction n with
  | zero => intro pc st _; rfl
  | succ n ih =>
    intro pc st hpc
    rw [run_succ, run_succ]
    have hstep : Fmir.step a pc st = Fmir.step b pc st :=
      step_agree_below a b m hagree ha pc hpc st
    rw [hstep]
    cases hs : Fmir.step b pc st with
    | next d s => exact ih d s (step_next_below b m hb pc st d s hs)
    | ret v mm => rfl
    | trap t => rfl


/-- Only the arms below `m` need their targets below `m`. The landing arm of a
chained segment may point past `m` and is ignored. -/
@[expose] public def PrefixClosed (arms : Array Fmir.Arm) (m : Nat) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), i < m → arms[i]? = some a →
    (Fmir.InlineFunc.transferTargets a.transfer).all (· < m) = true

public theorem prefixClosed_of_targetsBelow (arms : Array Fmir.Arm) (m : Nat)
    (h : TargetsBelow arms m) : PrefixClosed arms m :=
  fun i a _ found => h i a found

public theorem jump_agree_target2 (a b : Array Fmir.Arm) (d : BlockId) (args : List ValId)
    (st : St) (h : a[d]? = b[d]?) :
    Fmir.jump a d args st = Fmir.jump b d args st := by
  unfold Fmir.jump
  rw [h]

public theorem step_agree_below_prefix (a b : Array Fmir.Arm) (m : Nat)
    (hagree : ∀ i, i < m → a[i]? = b[i]?)
    (ha : PrefixClosed a m)
    (pc : BlockId) (hpc : pc < m) (st : St) :
    Fmir.step a pc st = Fmir.step b pc st := by
  have hpc' : a[pc]? = b[pc]? := hagree pc hpc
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
      | ret vals => rfl
      | jump dst args =>
        simp only [ht, Fmir.InlineFunc.transferTargets, List.all_cons, List.all_nil,
          Bool.and_true, decide_eq_true_eq] at aa ⊢
        exact jump_agree_target2 a b dst args next (hagree dst aa)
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
              exact jump_agree_target2 a b yes ya next (hagree yes aa.1)
            · simp only [hz, Bool.false_eq_true, ite_false]
              exact jump_agree_target2 a b no na next (hagree no aa.2)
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
            have hdyn : (tgts[c'.toNat]?.getD fb) < m := by
              cases hg : tgts[c'.toNat]? with
              | none => simpa [hg] using aa.2
              | some d =>
                simp only [Option.getD_some]
                exact decide_eq_true_eq.mp (List.all_eq_true.mp aa.1 d (mem_toList hg))
            exact jump_agree_target2 a b _ args next (hagree _ hdyn)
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
                have hd : d < m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, mem_toList hg, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp aa d hmem)
                exact jump_agree_target2 a b d args next (hagree d hd)
          | _ => rfl

public theorem step_next_below_prefix (a : Array Fmir.Arm) (m : Nat) (ha : PrefixClosed a m)
    (pc : BlockId) (hpc : pc < m) (st : St) (dst : BlockId) (st' : St)
    (hs : Fmir.step a pc st = .next dst st') : dst < m := by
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
      have hj : ∀ (d : BlockId) (jargs : List ValId) (bound : d < m),
          Fmir.jump a d jargs next = .next dst st' → d = dst := by
        intro d jargs bound hjump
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
        have h := hj d jargs tin hs
        rw [← h]; exact tin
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
              have h := hj yes ya tin.1 hs; rw [← h]; exact tin.1
            · simp only [hcv, hc] at hs
              have h := hj no na tin.2 hs; rw [← h]; exact tin.2
          | i64 _ => simp only [hcv] at hs; cases hs
          | funcref _ => simp only [hcv] at hs; cases hs
          | externref _ => simp only [hcv] at hs; cases hs
      | select sel tgts fb args =>
        simp only [htr] at hs
        simp only [htr, Fmir.InlineFunc.transferTargets] at tin
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq] at tin
        obtain ⟨hall0, hfb⟩ := tin
        have hall : ∀ (t : BlockId), t ∈ tgts.toList → t < m := fun t ht2 =>
          decide_eq_true_eq.mp (List.all_eq_true.mp hall0 t ht2)
        cases hsv : next.env[sel]? with
        | none => simp only [hsv] at hs; cases hs
        | some v =>
          cases v with
          | i32 c =>
            cases hh : tgts[c.toNat]? with
            | none =>
              simp only [hsv, hh, Option.getD] at hs
              have h := hj fb args hfb hs; rw [← h]; exact hfb
            | some t =>
              simp only [hsv, hh, Option.getD_some] at hs
              have ht : t < m := hall t (mem_toList hh)
              have h := hj t args ht hs; rw [← h]; exact ht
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
                have hb : d < m := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, mem_toList hh, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp tin d hmem)
                have h := hj d args hb hs; rw [← h]; exact hb
          | i64 _ => simp only [hsv] at hs; cases hs
          | funcref _ => simp only [hsv] at hs; cases hs
          | externref _ => simp only [hsv] at hs; cases hs

public theorem run_agree_below_prefix (a b : Array Fmir.Arm) (m : Nat)
    (hagree : ∀ i, i < m → a[i]? = b[i]?)
    (ha : PrefixClosed a m) :
    ∀ (n : Nat) (pc : BlockId) (st : St), pc < m →
      Fmir.run a n pc st = Fmir.run b n pc st := by
  intro n
  induction n with
  | zero => intro pc st _; rfl
  | succ n ih =>
    intro pc st hpc
    rw [run_succ, run_succ]
    have hstep : Fmir.step a pc st = Fmir.step b pc st :=
      step_agree_below_prefix a b m hagree ha pc hpc st
    have hb : PrefixClosed b m := by
      intro i arm hlt found
      have hget : b[i]? = a[i]? := (hagree i hlt).symm
      rw [hget] at found
      exact ha i arm hlt found
    rw [hstep]
    cases hs : Fmir.step b pc st with
    | next d s => exact ih d s (step_next_below_prefix b m hb pc hpc st d s hs)
    | ret v mm => rfl
    | trap t => rfl


end Revold.Theorems.SegmentChain
