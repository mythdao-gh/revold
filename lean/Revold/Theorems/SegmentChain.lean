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


end Revold.Theorems.SegmentChain
