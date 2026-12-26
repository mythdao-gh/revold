/-
Revold Theorems: FMIR run locality.

A run that stays inside a prefix of the arm array is unaffected by arms
appended after it. This is what a *chain* of call-site segments needs: the
segment for site `i` runs identically whether or not the arms of sites
`i+1 …` follow it in the combined program.
-/

module
public import Revold.Theorems.InlineFunc

set_option autoImplicit false

namespace Revold.Theorems.RunLocality
open Revold.Smir
open Revold.Theorems.InlineFunc

/-- Arms whose every transfer target stays inside the array. -/
@[expose] public def Closed (arms : Array Fmir.Arm) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), arms[i]? = some a →
    (Fmir.InlineFunc.transferTargets a.transfer).all (· < arms.size) = true

/-- Reading an arm below the prefix size ignores appended arms. -/
public theorem armAppend {α : Type} {xs ys : Array α} {i : Nat}
    (h : i < xs.size) : (xs ++ ys)[i]? = xs[i]? :=
  Array.getElem?_append_left h

/-- A `jump` to an in-range target ignores appended arms. -/
public theorem jump_append (p rest : Array Fmir.Arm) (dst : BlockId) (args : List ValId)
    (st : St) (bound : dst < p.size) :
    Fmir.jump (p ++ rest) dst args st = Fmir.jump p dst args st := by
  have h : (p ++ rest)[dst]? = p[dst]? := armAppend bound
  simp only [Fmir.jump, h]

private theorem mem_of_getElem? {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : x ∈ a.toList := by
  have hi : i < a.size := (Array.getElem?_eq_some_iff.mp h).1
  have he : a[i] = x := (Array.getElem?_eq_some_iff.mp h).2
  have hm : a[i] ∈ a := Array.getElem_mem hi
  rw [Array.mem_def] at hm
  simpa [he] using hm

/-- A step at an in-range arm, all of whose transfer targets stay in range, is
the same whether or not extra arms are appended. -/
public theorem step_append (p rest : Array Fmir.Arm) (pc : BlockId) (st : St)
    (closed : Closed p) (pcBound : pc < p.size) :
    Fmir.step (p ++ rest) pc st = Fmir.step p pc st := by
  have found : p[pc]? = some p[pc] := Array.getElem?_eq_getElem pcBound
  have tin := closed pc p[pc] found
  have hpc : (p ++ rest)[pc]? = p[pc]? := armAppend pcBound
  unfold Fmir.step
  rw [hpc]
  simp only [found]
  cases hr : runInstrsFrom st p[pc].ops 0 with
  | error r => rfl
  | ok next =>
    cases htr : p[pc].transfer with
    | jump dst jargs =>
      simp only [htr] at tin ⊢
      simp only [Fmir.InlineFunc.transferTargets] at tin
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at tin
      exact jump_append p rest dst jargs next tin
    | branch cond yes ya no na =>
      simp only [htr] at tin ⊢
      simp only [Fmir.InlineFunc.transferTargets] at tin
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq] at tin
      cases hcv : next.env[cond]? with
      | none => rfl
      | some v =>
        cases v with
        | i32 cv =>
          by_cases hc : (cv != 0) = true
          · simp only [hc, ite_true]
            exact jump_append p rest yes ya next tin.1
          · simp only [hc]
            exact jump_append p rest no na next tin.2
        | i64 _ => rfl
        | funcref _ => rfl
        | externref _ => rfl
    | select sel tgts fb args =>
      simp only [htr] at tin ⊢
      simp only [Fmir.InlineFunc.transferTargets] at tin
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at tin
      obtain ⟨hall0, hfb⟩ := tin
      have hall : ∀ (t : BlockId), t ∈ tgts.toList → t < p.size := fun t ht2 =>
        decide_eq_true_eq.mp (List.all_eq_true.mp hall0 t ht2)
      cases hsv : next.env[sel]? with
      | none => rfl
      | some v =>
        cases v with
        | i32 c =>
          cases hh : tgts[c.toNat]? with
          | none => simp only [hh, Option.getD]; exact jump_append p rest fb args next hfb
          | some t =>
            simp only [hh, Option.getD_some]
            exact jump_append p rest t args next (hall t (mem_of_getElem? hh))
        | i64 _ => rfl
        | funcref _ => rfl
        | externref _ => rfl
    | selectChecked sel tgts args =>
      simp only [htr] at tin ⊢
      cases hsv : next.env[sel]? with
      | none => rfl
      | some v =>
        cases v with
        | i32 c =>
          cases hh : tgts[c.toNat]? with
          | none => simp only [hh, Option.getD]
          | some e =>
            cases e with
            | error r => simp only [hh, Option.getD_some]
            | ok d =>
              simp only [hh, Option.getD_some]
              have hmem : d ∈ List.filterMap (fun t => Except.toOption t) tgts.toList :=
                List.mem_filterMap.mpr ⟨.ok d, mem_of_getElem? hh, rfl⟩
              exact jump_append p rest d args next
                (decide_eq_true_eq.mp (List.all_eq_true.mp tin d hmem))
        | i64 _ => rfl
        | funcref _ => rfl
        | externref _ => rfl
    | ret vals => rfl

/-- Run locality: appended arms never affect a run that stays inside the
prefix. This is the form a chain needs — the spliced segment runs identically
whether or not the next segment's arms follow it. -/
public theorem run_append (p rest : Array Fmir.Arm)
    (stepEq : ∀ (pc : BlockId) (st : St), pc < p.size →
      Fmir.step (p ++ rest) pc st = Fmir.step p pc st)
    (nextIn : ∀ (pc : BlockId) (st : St) (dst : BlockId) (st' : St), pc < p.size →
      Fmir.step p pc st = .next dst st' → dst < p.size) :
    ∀ (n : Nat) (pc : BlockId) (st : St), pc < p.size →
      Fmir.run (p ++ rest) n pc st = Fmir.run p n pc st := by
  intro n
  induction n with
  | zero => intro pc st _; simp only [Fmir.run]
  | succ n ih =>
    intro pc st bound
    rw [Fmir.run, Fmir.run, stepEq pc st bound]
    cases hs : Fmir.step p pc st with
    | next dst st' => exact ih dst st' (nextIn pc st dst st' bound hs)
    | ret vals mem => rfl
    | trap t => rfl

end Revold.Theorems.RunLocality
