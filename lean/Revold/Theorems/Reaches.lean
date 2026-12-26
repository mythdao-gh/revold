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


/-- A single step that lands on `(d, s)` gives a `Reaches` of length 1. -/
public theorem reaches_one {arms : Array Fmir.Arm} {pc : BlockId} {st : St}
    {d : BlockId} {s : St} (h : Fmir.step arms pc st = .next d s) :
    Reaches arms 1 pc st d s :=
  Reaches.succ h (Reaches.zero d s)

/-- A run of `n` steps from `(pc, st)` that is still going (not finished) at `n`
ticks reaches some state. -/
public theorem reaches_of_run (arms : Array Fmir.Arm) :
    ∀ (n : Nat) (pc : BlockId) (st : St),
      (∃ d s, Reaches arms n pc st d s) ∨
      (∃ v m, Fmir.run arms n pc st = .ret v m) ∨
      (∃ t, Fmir.run arms n pc st = .trap t) ∨
      Fmir.run arms n pc st = .timeout
  | 0, pc, st => Or.inl ⟨pc, st, Reaches.zero pc st⟩
  | n + 1, pc, st => by
    cases hs : Fmir.step arms pc st with
    | next d s =>
      rcases reaches_of_run arms n d s with
        ⟨d', s', r⟩ | ⟨v, m, h⟩ | ⟨t, h⟩ | h
      · exact Or.inl ⟨d', s', Reaches.succ hs r⟩
      · right; left; exact ⟨v, m, by rw [Fmir.run, hs]; exact h⟩
      · right; right; left; exact ⟨t, by rw [Fmir.run, hs]; exact h⟩
      · right; right; right; rw [Fmir.run, hs]; exact h
    | ret v m => right; left; exact ⟨v, m, by simp only [Fmir.run, hs]⟩
    | trap t => right; right; left; exact ⟨t, by simp only [Fmir.run, hs]⟩


/-- Reaching a state and then stepping once reaches the step's target. -/
public theorem reaches_snoc {arms : Array Fmir.Arm} {n : Nat} {pc : BlockId} {st : St}
    {pc1 : BlockId} {st1 : St} (r : Reaches arms n pc st pc1 st1)
    {d : BlockId} {s : St} (h : Fmir.step arms pc1 st1 = .next d s) :
    Reaches arms (n + 1) pc st d s := by
  have := reaches_trans r (Reaches.succ h (Reaches.zero d s))
  simpa only [Nat.add_one] using this

/-- A run that reaches a state whose continuation is a finished outcome yields
that outcome at the combined tick count. -/
public theorem run_of_reaches_finished (arms : Array Fmir.Arm)
    {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches arms n pc st pc' st') (m : Nat) {o : Res}
    (h : Fmir.run arms m pc' st' = o) : Fmir.run arms (n + m) pc st = o := by
  rw [run_of_reaches arms r m, h]


/-- A reach of `n` steps means the run has not finished within `n` ticks, i.e.
it times out at exactly `n` ticks. -/
public theorem reaches_timeout (arms : Array Fmir.Arm) :
    ∀ {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St},
      Reaches arms n pc st pc' st' → Fmir.run arms n pc st = .timeout
  | n, pc, st, pc', st', r => by
    have h := run_of_reaches arms r 0
    simpa only [Nat.add_zero, Fmir.run] using h


/-- The converse: a run that times out at `n` ticks is a reach of `n` steps. -/
public theorem reaches_of_timeout (arms : Array Fmir.Arm) :
    ∀ (n : Nat) (pc : BlockId) (st : St),
      Fmir.run arms n pc st = .timeout →
        ∃ pc' st', Reaches arms n pc st pc' st'
  | 0, pc, st, _ => ⟨pc, st, Reaches.zero pc st⟩
  | n + 1, pc, st, h => by
    simp only [Fmir.run] at h
    cases hs : Fmir.step arms pc st with
    | next d s =>
      rw [hs] at h
      obtain ⟨pc', st', r⟩ := reaches_of_timeout arms n d s h
      exact ⟨pc', st', Reaches.succ hs r⟩
    | ret v m => rw [hs] at h; cases h
    | trap t => rw [hs] at h; cases h


/-- A reach of `n` steps restricts to a reach of any earlier tick count. -/
private theorem reaches_prefix_aux (arms : Array Fmir.Arm) :
    ∀ (n : Nat) (pc : BlockId) (st : St) (pc' : BlockId) (st' : St),
      Reaches arms n pc st pc' st' → ∀ (m : Nat), m ≤ n →
        ∃ pc1 st1, Reaches arms m pc st pc1 st1
  | n, pc, st, pc', st', r, m, hm => by
    induction r generalizing m with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨_, _, Reaches.zero _ _⟩
    | @succ k pc0 st0 d s pc1 st1 hstep r' ih =>
      cases m with
      | zero => exact ⟨_, _, Reaches.zero _ _⟩
      | succ m' =>
        obtain ⟨pc2, st2, r2⟩ := ih m' (by omega)
        exact ⟨pc2, st2, Reaches.succ hstep r2⟩

public theorem reaches_prefix (arms : Array Fmir.Arm) {n : Nat} {pc : BlockId} {st : St}
    {pc' : BlockId} {st' : St} (r : Reaches arms n pc st pc' st') (m : Nat) (hm : m ≤ n) :
    ∃ pc1 st1, Reaches arms m pc st pc1 st1 :=
  reaches_prefix_aux arms n pc st pc' st' r m hm


/-- Reach locality: a reach inside a `Closed` prefix is a reach of the prefix
alone. This is the reach-level counterpart of `run_append_closed`. -/
public theorem reaches_append_closed (p rest : Array Fmir.Arm) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches (p ++ rest) n pc st pc' st')
    (closed : Revold.Theorems.RunLocality.Closed p) (bound : pc < p.size) :
    Reaches p n pc st pc' st' := by
  induction r with
  | zero => exact Reaches.zero (arms := p) _ _
  | @succ k pc0 st0 d s pc1 st1 hstep r' ih =>
    have hstep' : Fmir.step p pc0 st0 = .next d s := by
      have h := Revold.Theorems.RunLocality.step_append p rest pc0 st0 closed bound
      rw [h] at hstep
      exact hstep
    have hd : d < p.size :=
      Revold.Theorems.RunLocality.step_next_lt p pc0 st0 closed bound d s hstep'
    exact Reaches.succ hstep' (ih hd)


/-- A reach of a segment lifts into a shifted copy of it, with indices
translated forward by the prefix's size. This is the reach-level form of
`run_shift_noBound`. -/
public theorem reaches_shift_of (pre arms : Array Fmir.Arm) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches arms n pc st pc' st') :
    Reaches (pre ++ Revold.Theorems.ArmShift.shiftArms pre.size arms) n (pre.size + pc) st
      (pre.size + pc') st' := by
  induction r with
  | zero => exact .zero _ _
  | @succ k pc0 st0 d s pc1 st1 hstep r' ih =>
    refine .succ ?_ ih
    rw [Revold.Theorems.ArmShift.step_shift_noBound pre arms pc0 st0, hstep]
    rfl


/-- A reach inside a `Closed` prefix is a reach of any array with arms appended
after it. This is the forward direction the multi-site driver needs (a segment's
interior reach lifts into the chain array). -/
public theorem reaches_append_of (p rest : Array Fmir.Arm) {n : Nat}
    {pc : BlockId} {st : St} {pc' : BlockId} {st' : St}
    (r : Reaches p n pc st pc' st')
    (closed : Revold.Theorems.RunLocality.Closed p) (bound : pc < p.size) :
    Reaches (p ++ rest) n pc st pc' st' := by
  induction r with
  | zero => exact .zero _ _
  | @succ k pc0 st0 d s pc1 st1 hstep r' ih =>
    have hstep' : Fmir.step (p ++ rest) pc0 st0 = .next d s := by
      rw [Revold.Theorems.RunLocality.step_append p rest pc0 st0 closed bound]
      exact hstep
    have hd : d < p.size :=
      Revold.Theorems.RunLocality.step_next_lt p pc0 st0 closed bound d s hstep
    exact .succ hstep' (ih hd)


end Revold.Theorems.Reaches
