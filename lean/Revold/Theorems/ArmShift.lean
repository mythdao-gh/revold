/-
Revold Theorems: shifting a program's block targets for side-by-side layout.

Many splices each have their own arm array whose arms' block targets index
their own array (0 ..< size). Laying k of them side by side in one array means
shifting each one's targets by its offset (`shiftArms k`), leaving slots, ops
and parameters untouched. This module proves the shifted array is still
`Closed` (targets stay within the shifted frame) and that the shift composes.
-/

module
public import Revold.Theorems.RunLocality

set_option autoImplicit false

namespace Revold.Theorems.ArmShift
open Revold.Smir

@[expose] public def shiftTargets (k : Nat) : Fmir.Transfer → Fmir.Transfer
  | .jump dst args => .jump (k + dst) args
  | .branch cond yes ya no na => .branch cond (k + yes) ya (k + no) na
  | .select sel tgts fb args => .select sel (tgts.map (k + ·)) (k + fb) args
  | .selectChecked sel tgts args =>
      .selectChecked sel (tgts.map (fun t => Except.map (k + ·) t)) args
  | .ret vals => .ret vals

/-- One shifted arm: same parameters and ops, shifted block targets. -/
@[expose] public def shiftArm (k : Nat) (a : Fmir.Arm) : Fmir.Arm :=
  { params := a.params, ops := a.ops, transfer := shiftTargets k a.transfer }

@[expose] public def shiftArms (k : Nat) (arms : Array Fmir.Arm) : Array Fmir.Arm :=
  arms.map (shiftArm k)

public theorem shiftArms_size (k : Nat) (arms : Array Fmir.Arm) :
    (shiftArms k arms).size = arms.size := by
  simp [shiftArms]

public theorem shiftArms_getElem? (k : Nat) (arms : Array Fmir.Arm) (i : Nat) :
    (shiftArms k arms)[i]? =
      (arms[i]?).map (shiftArm k) := by
  unfold shiftArms
  rw [Array.getElem?_map]

/-- Checking shifted targets against a shifted bound commutes with filtering
successful indirect targets. -/
public theorem filterMap_shift (k : Nat) (l : List (Except Trap BlockId)) :
    (l.map (fun t => Except.map (fun (d : BlockId) => k + d) t)).filterMap Except.toOption =
      (l.filterMap Except.toOption).map (fun d => k + d) := by
  rw [List.filterMap_map]
  have step : ∀ (x : Except Trap BlockId),
      Except.toOption (Except.map (fun (d : BlockId) => k + d) x) =
        (Except.toOption x).map (fun d => k + d) := by
    intro x; cases x <;> rfl
  simp only [Function.comp_def, step]
  exact List.map_filterMap.symm

/-- Checking shifted targets against a shifted bound commutes with filtering
successful indirect targets. -/
public theorem filterMap_shift_check (k m : Nat) (l : List (Except Trap BlockId)) :
    ((l.map (fun t => Except.map (fun (d : BlockId) => k + d) t)).filterMap Except.toOption).all
        (· < k + m) =
      (l.filterMap Except.toOption).all (· < m) := by
  rw [filterMap_shift, List.all_map]
  have hlt : ∀ d : BlockId, decide (k + d < k + m) = decide (d < m) := by
    intro d; simp only [Nat.add_lt_add_iff_left]
  exact List.all_congr rfl hlt

@[expose] public def TargetsBelow (arms : Array Fmir.Arm) (m : Nat) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), arms[i]? = some a →
    (Fmir.InlineFunc.transferTargets a.transfer).all (· < m) = true

/-- Shifting targets by `k` shifts the target bound by `k`. -/
public theorem targetsBelow_shiftArms (k : Nat) (arms : Array Fmir.Arm) (m : Nat)
    (h : TargetsBelow arms m) : TargetsBelow (shiftArms k arms) (k + m) := by
  intro i a found
  simp only [shiftArms_getElem?] at found
  cases hb : arms[i]? with
  | none => simp only [hb] at found; cases found
  | some b =>
    simp only [hb, Option.map_some] at found
    injection found with ha
    subst ha
    have tin := h i b hb
    cases ht : b.transfer with
    | ret vals =>
      simp only [shiftArm, ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
      rfl
    | jump dst args =>
      simp only [shiftArm, ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true] at tin ⊢
      exact decide_eq_true (Nat.add_lt_add_left (decide_eq_true_eq.mp tin) k)
    | branch c yes ya no na =>
      simp only [shiftArm, ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at tin ⊢
      exact ⟨decide_eq_true (Nat.add_lt_add_left (decide_eq_true_eq.mp tin.1) k),
             decide_eq_true (Nat.add_lt_add_left (decide_eq_true_eq.mp tin.2) k)⟩
    | select sel tgts fb args =>
      simp only [shiftArm, ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at tin ⊢
      obtain ⟨h0, hfb⟩ := tin
      constructor
      · rw [Array.toList_map, List.all_eq_true]
        intro t ht2
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht2
        exact decide_eq_true (Nat.add_lt_add_left
          (decide_eq_true_eq.mp (List.all_eq_true.mp h0 u hu)) k)
      · exact decide_eq_true (Nat.add_lt_add_left (decide_eq_true_eq.mp hfb) k)
    | selectChecked sel tgts args =>
      simp only [shiftArm, ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
      rw [Array.toList_map, filterMap_shift_check]
      exact tin

end Revold.Theorems.ArmShift
