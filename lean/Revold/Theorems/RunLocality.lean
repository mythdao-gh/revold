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
