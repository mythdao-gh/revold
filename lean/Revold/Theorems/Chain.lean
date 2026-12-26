/-
Revold Theorems: a chain of call-site segments laid side by side.

Each segment is an arm array of its own (a splice). Laying k segments in one
array means shifting each segment's block targets by its layout offset. This
module proves the per-segment run equation: a shifted segment sandwiched
between other segments runs exactly as the segment alone, given the prefix's
targets stay inside the prefix-plus-segment region and the segment is `Closed`
relative to itself.
-/

module
public import Revold.Theorems.ArmShift

set_option autoImplicit false

namespace Revold.Theorems.Chain
open Revold.Smir
open Revold.Theorems.ArmShift
open Revold.Theorems.RunLocality

/-- A list of targets below `m` is below any larger bound. -/
public theorem all_lt_mono (l : List BlockId) (m m' : Nat) (h : l.all (· < m) = true)
    (le : m ≤ m') : l.all (· < m') = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h.1) le), ih h.2⟩

public theorem targetsBelow_mono (arms : Array Fmir.Arm) (m m' : Nat)
    (h : TargetsBelow arms m) (le : m ≤ m') : TargetsBelow arms m' := by
  intro i a found
  exact all_lt_mono _ m m' (h i a found) le

public theorem targetsBelow_append (a b : Array Fmir.Arm) (m k : Nat)
    (ha : TargetsBelow a m) (hb : TargetsBelow b k) (hm : m ≤ a.size + k) :
    TargetsBelow (a ++ b) (a.size + k) := by
  intro i arm found
  by_cases hi : i < a.size
  · have hleft : (a ++ b)[i]? = a[i]? := Array.getElem?_append_left hi
    rw [hleft] at found
    exact all_lt_mono _ m (a.size + k) (ha i arm found) hm
  · have hright : (a ++ b)[i]? = b[i - a.size]? :=
      Array.getElem?_append_right (Nat.le_of_not_lt hi)
    rw [hright] at found
    exact all_lt_mono _ k (a.size + k) (hb (i - a.size) arm found) (Nat.le_add_left _ _)


/-- A run started outside an arm array traps once (or times out with no ticks). -/
public theorem run_out_of_range (arms : Array Fmir.Arm) (pc : BlockId) (st : St)
    (h : arms.size ≤ pc) : ∀ (n : Nat),
      Fmir.run arms n pc st = (match n with | 0 => .timeout | _ + 1 => .trap .unreachable)
  | 0 => rfl
  | n + 1 => by
    have hn : arms[pc]? = none := Array.getElem?_eq_none_iff.mpr h
    simp only [Fmir.run, Fmir.step, hn]

public theorem run_segment (pre seg post : Array Fmir.Arm) (n : Nat) (pc : BlockId) (st : St)
    (hseg : TargetsBelow seg seg.size)
    (hpre : TargetsBelow pre (pre.size + seg.size))
    (hpc : pc < seg.size) :
    Fmir.run ((pre ++ shiftArms pre.size seg) ++ post) n (pre.size + pc) st =
      Fmir.run seg n pc st := by
  have hsize : (pre ++ shiftArms pre.size seg).size = pre.size + seg.size := by
    simp [shiftArms_size]
  have hclosed : Closed (pre ++ shiftArms pre.size seg) := by
    intro i a found
    by_cases hi : i < pre.size
    · have hleft : (pre ++ shiftArms pre.size seg)[i]? = pre[i]? :=
        Array.getElem?_append_left hi
      rw [hleft] at found
      have t := hpre i a found
      have : (Fmir.InlineFunc.transferTargets a.transfer).all
          (fun x => decide (x < (pre ++ shiftArms pre.size seg).size)) = true := by
        rw [hsize]; exact t
      exact this
    · have hright : (pre ++ shiftArms pre.size seg)[i]? =
          (shiftArms pre.size seg)[i - pre.size]? :=
        Array.getElem?_append_right (Nat.le_of_not_lt hi)
      rw [hright] at found
      have t := targetsBelow_shiftArms pre.size seg seg.size hseg (i - pre.size) a found
      have : (Fmir.InlineFunc.transferTargets a.transfer).all
          (fun x => decide (x < (pre ++ shiftArms pre.size seg).size)) = true := by
        rw [hsize]; exact t
      exact this
  have hbound : pre.size + pc < (pre ++ shiftArms pre.size seg).size := by
    have : pre.size + pc < pre.size + seg.size := Nat.add_lt_add_left hpc pre.size
    rw [hsize]; exact this
  rw [run_append_closed (pre ++ shiftArms pre.size seg) post hclosed n (pre.size + pc) st hbound]
  exact run_shift pre seg hseg n pc st


end Revold.Theorems.Chain
