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

public theorem getElem?_append_shiftArms (pre : Array Fmir.Arm) (seg : Array Fmir.Arm) (j : Nat) :
    (pre ++ shiftArms pre.size seg)[pre.size + j]? = (seg[j]?).map (shiftArm pre.size) := by
  rw [Array.getElem?_append_right (Nat.le_add_right _ _)]
  have hidx : pre.size + j - pre.size = j := by omega
  rw [hidx, shiftArms_getElem?]

@[expose] public def shiftStep (k : Nat) : Fmir.Step → Fmir.Step
  | .next d s => .next (k + d) s
  | .ret v m => .ret v m
  | .trap t => .trap t

public theorem jump_shift (pre : Array Fmir.Arm) (arms : Array Fmir.Arm) (d : BlockId)
    (args : List ValId) (st : St) :
    Fmir.jump (pre ++ shiftArms pre.size arms) (pre.size + d) args st =
      shiftStep pre.size (Fmir.jump arms d args st) := by
  unfold Fmir.jump shiftStep
  rw [getElem?_append_shiftArms]
  cases h : arms[d]? with
  | none => simp only [Option.map_none, Option.bind_none]
  | some a =>
    simp only [Option.map_some, Option.bind_some, shiftArm]
    cases Smir.bindArgs a.params args st with
    | none => rfl
    | some bound => rfl

private theorem mem_of_getElem? {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : x ∈ a.toList := by
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h
  have hm : a[i] ∈ a := Array.getElem_mem hi
  rw [Array.mem_def] at hm
  simpa [he] using hm

public theorem step_shift (pre : Array Fmir.Arm) (arms : Array Fmir.Arm) (pc : BlockId)
    (st : St) (hclosed : TargetsBelow arms arms.size) :
    Fmir.step (pre ++ shiftArms pre.size arms) (pre.size + pc) st =
      shiftStep pre.size (Fmir.step arms pc st) := by
  unfold Fmir.step
  rw [getElem?_append_shiftArms]
  cases ha : arms[pc]? with
  | none => simp only [Option.map_none, shiftStep]
  | some arm =>
    simp only [Option.map_some, shiftArm]
    cases hr : Smir.runInstrsFrom st arm.ops 0 with
    | error reason => rfl
    | ok next =>
      have tin := hclosed pc arm ha
      cases ht : arm.transfer with
      | ret values => rfl
      | jump dst args =>
        simp only [ht, Fmir.InlineFunc.transferTargets] at tin ⊢
        simp only [List.all_cons, List.all_nil, Bool.and_true] at tin
        exact jump_shift pre arms dst args next
      | branch c yes ya no na =>
        simp only [ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at tin
        have hyes : yes < arms.size := decide_eq_true_eq.mp tin.1
        have hno : no < arms.size := decide_eq_true_eq.mp tin.2
        cases hcv : next.env[c]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            by_cases hz : (c' != 0) = true
            · simp only [hz, ite_true]
              exact jump_shift pre arms yes ya next
            · simp only [hz, Bool.false_eq_true, ite_false]
              exact jump_shift pre arms no na next
          | _ => simp only [shiftStep]
      | select sel tgts fb args =>
        simp only [ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at tin
        obtain ⟨hall, hfb⟩ := tin
        have hfb' : fb < arms.size := decide_eq_true_eq.mp hfb
        cases hsv : next.env[sel]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            have hdyn : (tgts[c'.toNat]?.getD fb) < arms.size := by
              cases hg : tgts[c'.toNat]? with
              | none => simpa [hg] using hfb'
              | some d =>
                simp only [Option.getD_some]
                exact decide_eq_true_eq.mp
                  (List.all_eq_true.mp hall d (mem_of_getElem? hg))
            have hmap : (tgts.map (fun x => pre.size + x))[c'.toNat]?.getD (pre.size + fb) =
                pre.size + (tgts[c'.toNat]?.getD fb) := by
              rw [Array.getElem?_map]
              cases hg : tgts[c'.toNat]? with
              | none => simp
              | some d => simp
            rw [hmap]
            exact jump_shift pre arms (tgts[c'.toNat]?.getD fb) args next
          | _ => simp only [shiftStep]
      | selectChecked sel tgts args =>
        simp only [ht, shiftTargets, Fmir.InlineFunc.transferTargets] at tin ⊢
        cases hsv : next.env[sel]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only [Array.getElem?_map]
            cases hg : tgts[c'.toNat]? with
            | none =>
              simp only [Option.map_none, Option.getD_none, shiftStep]
            | some t =>
              cases t with
              | error r =>
                simp only [Option.map_some, Option.getD_some, Except.map, shiftStep]
              | ok d =>
                simp only [Option.map_some, Option.getD_some, Except.map]
                have hd : d < arms.size := by
                  have hmem : d ∈ List.filterMap Except.toOption tgts.toList :=
                    List.mem_filterMap.mpr ⟨.ok d, mem_of_getElem? hg, rfl⟩
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp tin d hmem)
                exact jump_shift pre arms d args next
          | _ => simp only [shiftStep]


public theorem run_shift (pre : Array Fmir.Arm) (arms : Array Fmir.Arm)
    (hclosed : TargetsBelow arms arms.size) :
    ∀ (n : Nat) (pc : BlockId) (st : St),
      Fmir.run (pre ++ shiftArms pre.size arms) n (pre.size + pc) st =
        Fmir.run arms n pc st
  | 0, _, _ => rfl
  | n + 1, pc, st => by
    simp only [Fmir.run]
    rw [step_shift pre arms pc st hclosed]
    cases hs : Fmir.step arms pc st with
    | next d s =>
      simp only [shiftStep]
      exact run_shift pre arms hclosed n d s
    | ret v m => simp only [shiftStep]
    | trap t => simp only [shiftStep]


public theorem shiftTargets_zero : ∀ (t : Fmir.Transfer), shiftTargets 0 t = t
  | .jump dst args => by simp only [shiftTargets, Nat.zero_add]
  | .branch c yes ya no na => by simp only [shiftTargets, Nat.zero_add]
  | .select sel tgts fb args => by
    simp only [shiftTargets, Nat.zero_add]
    exact congrArg (fun a => Fmir.Transfer.select sel a fb args) (Array.map_id tgts)
  | .selectChecked sel tgts args => by
    simp only [shiftTargets]
    have hid : (fun t : Except Trap BlockId => Except.map (fun x => 0 + x) t) = id := by
      funext t; cases t with
      | error r => rfl
      | ok d => simp only [Except.map, Nat.zero_add, id_eq]
    rw [hid]
    exact congrArg (fun a => Fmir.Transfer.selectChecked sel a args) (Array.map_id tgts)
  | .ret vals => rfl

public theorem shiftArm_zero (a : Fmir.Arm) : shiftArm 0 a = a := by
  cases a with
  | mk params ops transfer => simp only [shiftArm, shiftTargets_zero]

public theorem shiftArms_zero (arms : Array Fmir.Arm) : shiftArms 0 arms = arms := by
  unfold shiftArms
  have h : (shiftArm 0 : Fmir.Arm → Fmir.Arm) = id := by funext a; exact shiftArm_zero a
  rw [h]
  exact Array.map_id arms

public theorem array_map_congr {α β : Type} {a : Array α} {f g : α → β}
    (h : ∀ i : Fin a.size, f a[i] = g a[i]) : a.map f = a.map g := by
  apply Array.ext
  · simp only [Array.size_map]
  · intro i h1 h2
    simp only [Array.getElem_map]
    exact h ⟨i, by simpa only [Array.size_map] using h1⟩

public theorem shiftTargets_add : ∀ (k m : Nat) (t : Fmir.Transfer),
    shiftTargets k (shiftTargets m t) = shiftTargets (k + m) t
  | k, m, .jump dst args => by
    simp only [shiftTargets, Nat.add_assoc]
  | k, m, .branch c yes ya no na => by
    simp only [shiftTargets, Nat.add_assoc]
  | k, m, .select sel tgts fb args => by
    simp only [shiftTargets, Nat.add_assoc]
    rw [Array.map_map]
    have harr : tgts.map ((fun x => k + x) ∘ fun x => m + x) =
        tgts.map (fun x => k + (m + x)) := by
      apply array_map_congr
      intro i
      simp only [Function.comp]
    rw [harr]
  | k, m, .selectChecked sel tgts args => by
    simp only [shiftTargets]
    rw [Array.map_map]
    have harr : tgts.map ((fun t => Except.map (fun x => k + x) t) ∘
        fun t => Except.map (fun x => m + x) t) =
        tgts.map (fun t => Except.map (fun x => (k + m) + x) t) := by
      apply array_map_congr
      intro i
      cases hx : tgts[i] with
      | error r => rfl
      | ok d => simp only [Function.comp, Except.map, Nat.add_assoc]
    rw [harr]
  | k, m, .ret vals => rfl

public theorem shiftArm_add (k m : Nat) (a : Fmir.Arm) :
    shiftArm k (shiftArm m a) = shiftArm (k + m) a := by
  cases a with
  | mk params ops transfer =>
    simp only [shiftArm, shiftTargets_add]

public theorem shiftArms_add (k m : Nat) (arms : Array Fmir.Arm) :
    shiftArms k (shiftArms m arms) = shiftArms (k + m) arms := by
  unfold shiftArms
  rw [Array.map_map]
  apply array_map_congr
  intro i
  exact shiftArm_add k m _


public theorem step_shift_noBound (pre : Array Fmir.Arm) (arms : Array Fmir.Arm) (pc : BlockId)
    (st : St) :
    Fmir.step (pre ++ shiftArms pre.size arms) (pre.size + pc) st =
      shiftStep pre.size (Fmir.step arms pc st) := by
  unfold Fmir.step
  rw [getElem?_append_shiftArms]
  cases ha : arms[pc]? with
  | none => simp only [Option.map_none, shiftStep]
  | some arm =>
    simp only [Option.map_some, shiftArm]
    cases hr : Smir.runInstrsFrom st arm.ops 0 with
    | error reason => rfl
    | ok next =>
      cases ht : arm.transfer with
      | ret values => rfl
      | jump dst args =>
        exact jump_shift pre arms dst args next
      | branch c yes ya no na =>
        simp only [shiftTargets]
        cases hcv : next.env[c]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            by_cases hz : (c' != 0) = true
            · simp only [hz, ite_true]
              exact jump_shift pre arms yes ya next
            · simp only [hz, Bool.false_eq_true, ite_false]
              exact jump_shift pre arms no na next
          | _ => simp only [shiftStep]
      | select sel tgts fb args =>
        simp only [shiftTargets]
        cases hsv : next.env[sel]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only
            have hmap : (tgts.map (fun x => pre.size + x))[c'.toNat]?.getD (pre.size + fb) =
                pre.size + (tgts[c'.toNat]?.getD fb) := by
              rw [Array.getElem?_map]
              cases hg : tgts[c'.toNat]? with
              | none => simp
              | some d => simp
            rw [hmap]
            exact jump_shift pre arms (tgts[c'.toNat]?.getD fb) args next
          | _ => simp only [shiftStep]
      | selectChecked sel tgts args =>
        simp only [shiftTargets]
        cases hsv : next.env[sel]? with
        | none => simp only [shiftStep]
        | some v =>
          cases v with
          | i32 c' =>
            simp only [Array.getElem?_map]
            cases hg : tgts[c'.toNat]? with
            | none => simp only [Option.map_none, Option.getD_none, shiftStep]
            | some t =>
              cases t with
              | error r =>
                simp only [Option.map_some, Option.getD_some, Except.map, shiftStep]
              | ok d =>
                simp only [Option.map_some, Option.getD_some, Except.map]
                exact jump_shift pre arms d args next
          | _ => simp only [shiftStep]

public theorem run_shift_noBound (pre : Array Fmir.Arm) (arms : Array Fmir.Arm) :
    ∀ (n : Nat) (pc : BlockId) (st : St),
      Fmir.run (pre ++ shiftArms pre.size arms) n (pre.size + pc) st =
        Fmir.run arms n pc st
  | 0, _, _ => rfl
  | n + 1, pc, st => by
    simp only [Fmir.run]
    rw [step_shift_noBound pre arms pc st]
    cases hs : Fmir.step arms pc st with
    | next d s =>
      simp only [shiftStep]
      exact run_shift_noBound pre arms n d s
    | ret v m => simp only [shiftStep]
    | trap t => simp only [shiftStep]


end Revold.Theorems.ArmShift
