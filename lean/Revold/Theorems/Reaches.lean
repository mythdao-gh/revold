/-
Revold Theorems: intermediate states of FMIR runs.

`Fmir.run` returns only a finished outcome, so it cannot express "after `n`
ticks we are at state `(pc', st')`". `Reaches` records exactly that, and
`run_of_reaches` turns it into a run equation. This is what the multi-site
driver needs to compose per-segment runs: segment `i` reaches the next segment's
dispatch in `kᵢ + 2` ticks, and the tail's run then continues from there.
-/

module
public import Revold.Theorems.SegmentChain

set_option autoImplicit false

namespace Revold.Theorems.Reaches
open Revold.Smir

/-- `Reaches arms n pc st pc' st'`: running `n` steps from `(pc, st)` lands exactly
on `(pc', st')`. Unlike `Fmir.run` (which returns a finished outcome), this
records intermediate states, so per-segment runs can be composed. -/
public inductive Reaches (arms : Array Fmir.Arm) : Nat → BlockId → St → BlockId → St → Prop
  | zero (pc : BlockId) (st : St) : Reaches arms 0 pc st pc st
  | succ {n : Nat} {pc : BlockId} {st : St} {d : BlockId} {s : St} {pc' : BlockId} {st' : St} :
      Fmir.step arms pc st = .next d s → Reaches arms n d s pc' st' →
        Reaches arms (n + 1) pc st pc' st'

/-- Reaching `(pc', st')` in `n` steps means the run at `n + m` ticks equals the
run from `(pc', st')` at `m` ticks. -/
public theorem run_of_reaches (arms : Array Fmir.Arm) :
    ∀ {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St},
      Reaches arms n pc st pc' st' → ∀ (m : Nat),
        Fmir.run arms (n + m) pc st = Fmir.run arms m pc' st'
  | _, _, _, _, _, r => by
    induction r with
    | zero => intro m; simp only [Nat.zero_add]
    | succ hstep _ ih =>
      intro m
      rw [Nat.add_right_comm]
      simp only [Fmir.run, hstep]
      exact ih m

public theorem reaches_trans {arms : Array Fmir.Arm} {n : Nat} {pc : BlockId} {st : St}
    {pc1 : BlockId} {st1 : St} (h1 : Reaches arms n pc st pc1 st1) :
    ∀ {m : Nat} {pc2 : BlockId} {st2 : St}, Reaches arms m pc1 st1 pc2 st2 →
      Reaches arms (n + m) pc st pc2 st2 := by
  induction h1 with
  | zero => intro m pc2 st2 h2; simpa only [Nat.zero_add] using h2
  | succ hstep _ ih =>
    intro m pc2 st2 h2
    rw [Nat.add_right_comm]
    exact Reaches.succ hstep (ih h2)


end Revold.Theorems.Reaches
