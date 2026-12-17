module

public import Revold.Theorems.WasmControl

set_option autoImplicit false

namespace Revold.Wasm

/-- A fuel budget bounds the depth of the evaluator's recursion, not the
number of calls. A label can spawn both a body and a continuation at the
previous depth; this weight pays for both and leaves a strict decrease. -/
@[expose] public def fuelWeight (fuel : Nat) : Nat := 3 ^ fuel

private theorem fuelWeight_pos (fuel : Nat) : 0 < fuelWeight fuel := by
  unfold fuelWeight
  exact Nat.pow_pos (by decide)

private theorem fuelWeight_split (fuel : Nat) :
    fuelWeight fuel + fuelWeight fuel < fuelWeight (fuel + 1) := by
  have hp := fuelWeight_pos fuel
  have hs : fuelWeight (fuel + 1) = fuelWeight fuel * 3 := by
    simp only [fuelWeight, Nat.pow_succ]
  rw [hs]
  omega

/-- Charge for each continuation evaluation. Merely discarding a frame
(on an escaping branch, return, or trap) does not create a new evaluation. -/
public inductive FinishesAt (mi : ModuleInst) : List Frame → Res → Res → Nat → Prop where
  | done {out : Res} : out ≠ .timeout → FinishesAt mi [] out out 0
  | normal {k : Frame} {ks : List Frame} {st : St} {out : Res} {fuel cost : Nat} :
      FinishesAt mi ks (evalSeq fuel k.after mi st) out cost →
      FinishesAt mi (k :: ks) (.ok st) out (fuelWeight fuel + cost)
  | target {k : Frame} {ks : List Frame} {st : St} {out : Res} {fuel cost : Nat} :
      FinishesAt mi ks (evalSeq fuel k.label mi st) out cost →
      FinishesAt mi (k :: ks) (.br 0 st) out (fuelWeight fuel + cost)
  | skip {k : Frame} {ks : List Frame} {st : St} {out : Res} {n cost : Nat} :
      FinishesAt mi ks (.br n st) out cost → FinishesAt mi (k :: ks) (.br (n+1) st) out cost
  | ret {k : Frame} {ks : List Frame} {st : St} {out : Res} {cost : Nat} :
      FinishesAt mi ks (.ret st) out cost → FinishesAt mi (k :: ks) (.ret st) out cost
  | trap {k : Frame} {ks : List Frame} {t : Trap} {out : Res} {cost : Nat} :
      FinishesAt mi ks (.trap t) out cost → FinishesAt mi (k :: ks) (.trap t) out cost

/-- Rank for a finished source computation: the sum of the weights of the
residual evaluation and the continuation evaluations it actually takes. -/
public inductive ResumesAt (mi : ModuleInst) (code : List Instr) (ks : List Frame)
    (st : St) (out : Res) : Nat → Prop where
  | run (fuel : Nat) {cost : Nat} : FinishesAt mi ks (evalSeq fuel code mi st) out cost →
      ResumesAt mi code ks st out (fuelWeight fuel + cost)

public theorem ResumesAt.of_evalSeq {mi : ModuleInst} {code : List Instr} {st : St}
    {out : Res} (fuel : Nat) (h : evalSeq fuel code mi st = out) (done : out ≠ .timeout) :
    ResumesAt mi code [] st out (fuelWeight fuel) := by
  have fin : FinishesAt mi [] (evalSeq fuel code mi st) out 0 := by
    rw [h]
    exact .done done
  have run := ResumesAt.run fuel fin
  simpa only [Nat.add_zero] using run

/-- Every residual execution, even an empty sequence, has positive rank. -/
public theorem ResumesAt.rank_pos {mi : ModuleInst} {code : List Instr} {ks : List Frame}
    {st : St} {out : Res} {rank : Nat} (run : ResumesAt mi code ks st out rank) :
    0 < rank := by
  cases run with
  | run fuel _ => have := fuelWeight_pos fuel; omega

private theorem FinishesAt.notTimeout {mi : ModuleInst} {ks : List Frame} {r out : Res}
    {cost : Nat} (h : FinishesAt mi ks r out cost) : r ≠ .timeout := by
  cases h with
  | done h => exact h
  | _ => intro eq; cases eq

private theorem FinishesAt.trap_eq {mi : ModuleInst} {ks : List Frame} {t : Trap}
    {out : Res} {cost : Nat} (h : FinishesAt mi ks (.trap t) out cost) : out = .trap t := by
  induction ks with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | trap h => exact ih h

private theorem FinishesAt.ret_eq {mi : ModuleInst} {ks : List Frame} {st : St}
    {out : Res} {cost : Nat} (h : FinishesAt mi ks (.ret st) out cost) : out = .ret st := by
  induction ks with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | ret h => exact ih h

/-- For an empty residual sequence, either it returns at top level or the
next computation is the enclosing frame's fallthrough. -/
public theorem ResumesAt.empty {mi : ModuleInst} {st : St} {out : Res} {rank : Nat}
    (run : ResumesAt mi [] [] st out rank) : out = .ok st := by
  cases run with
  | run fuel fin =>
    rw [evalSeq_nil] at fin
    cases fin
    rfl

public theorem ResumesAt.fallthrough {mi : ModuleInst} {k : Frame} {ks : List Frame}
    {st : St} {out : Res} {rank : Nat} (run : ResumesAt mi [] (k :: ks) st out rank) :
    ∃ nextRank < rank, ResumesAt mi k.after ks st out nextRank := by
  cases run with
  | run fuel fin =>
    rw [evalSeq_nil] at fin
    cases fin with
    | @normal _ _ _ _ next cost h =>
      exact ⟨_, by have := fuelWeight_pos fuel; omega, .run next h⟩

private theorem FinishesAt.followBranch {mi : ModuleInst} {n : Nat} {ks : List Frame}
    {code : List Instr} {frames : List Frame} {st : St} {out : Res} {cost : Nat}
    (target : branchFrame n ks = some (code, frames))
    (fin : FinishesAt mi ks (.br n st) out cost) : ResumesAt mi code frames st out cost := by
  induction ks generalizing n with
  | nil => cases n <;> contradiction
  | cons k ks ih =>
    cases n with
    | zero =>
      simp only [branchFrame, Option.some.injEq, Prod.mk.injEq] at target
      obtain ⟨rfl, rfl⟩ := target
      cases fin with
      | target h => exact .run _ h
    | succ n => cases fin with | skip h => exact ih target h

public theorem ResumesAt.branch {mi : ModuleInst} {n : Nat} {ks frames : List Frame}
    {code rest : List Instr} {st : St} {out : Res} {rank : Nat}
    (target : branchFrame n ks = some (code, frames))
    (run : ResumesAt mi (.br n :: rest) ks st out rank) :
    ∃ nextRank < rank, ResumesAt mi code frames st out nextRank := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero =>
      rw [evalSeq.eq_def 0] at fin
      exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [evalSeq.eq_def (fuel+1)] at fin
      exact ⟨_, by have := fuelWeight_pos (fuel+1); omega, fin.followBranch target⟩

public theorem ResumesAt.tableBranch {mi : ModuleInst} {targets : Array Nat} {fallback : Nat}
    {ks tail : List Frame} {code rest : List Instr} {st : St} {out : Res} {rank : Nat}
    {c : UInt32} {tl : List Value} (stack : st.stack = .i32 c :: tl)
    (target : branchFrame (targets[c.toNat]?.getD fallback) ks = some (code, tail))
    (h : ResumesAt mi (.brTable targets fallback :: rest) ks st out rank) :
    ∃ r < rank, ResumesAt mi code tail { st with stack := tl } out r := by
  cases h with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [evalSeq_brTable_i32 _ _ _ _ _ _ _ _ stack] at fin
      exact ⟨_, by have := fuelWeight_pos (fuel+1); omega, fin.followBranch target⟩

public theorem ResumesAt.badTable {mi : ModuleInst} {targets : Array Nat} {fallback : Nat}
    {ks : List Frame} {rest : List Instr} {st : St} {out : Res} {rank : Nat}
    {v : Value} {tl : List Value} (stack : st.stack = v :: tl) (wrong : ∀ c, v ≠ .i32 c)
    (run : ResumesAt mi (.brTable targets fallback :: rest) ks st out rank) : out = .trap .unreachable := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [evalSeq.eq_def (fuel+1) (.brTable targets fallback :: rest) mi st] at fin
      dsimp only at fin
      rw [stack] at fin
      cases v with
      | i32 c => exact (wrong c rfl).elim
      | _ => exact fin.trap_eq

public theorem ResumesAt.explicitReturn {mi : ModuleInst} {ks : List Frame} {rest : List Instr}
    {st : St} {out : Res} {rank : Nat}
    (run : ResumesAt mi (.return_ :: rest) ks st out rank) : out = .ret st := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel => rw [evalSeq.eq_def (fuel+1)] at fin; exact fin.ret_eq

private theorem ResumesAt.enter {mi : ModuleInst} {code body : List Instr} {k : Frame}
    {ks : List Frame} {st next : St} {out : Res} {rank : Nat}
    (zero : evalSeq 0 code mi st = .timeout)
    (step : ∀ f, evalSeq (f+1) code mi st = (evalSeq f body mi next).onLabel
      (evalSeq f k.after mi) (evalSeq f k.label mi))
    (run : ResumesAt mi code ks st out rank) :
    ∃ nextRank < rank, ResumesAt mi body (k :: ks) next out nextRank := by
  cases run with
  | @run fuel cost fin =>
    cases fuel with
    | zero => rw [zero] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [step] at fin
      have decrease := fuelWeight_split fuel
      have pos := fuelWeight_pos fuel
      cases hb : evalSeq fuel body mi next with
      | timeout => rw [hb] at fin; exact (fin.notTimeout rfl).elim
      | ok s =>
        rw [hb] at fin
        refine ⟨fuelWeight fuel + (fuelWeight fuel + cost), by omega, .run fuel ?_⟩
        rw [hb]
        exact .normal (fuel := fuel) fin
      | br n s =>
        rw [hb] at fin
        cases n with
        | zero =>
          refine ⟨fuelWeight fuel + (fuelWeight fuel + cost), by omega, .run fuel ?_⟩
          rw [hb]
          exact .target (fuel := fuel) fin
        | succ n =>
          refine ⟨fuelWeight fuel + cost, by omega, .run fuel ?_⟩
          rw [hb]
          exact .skip fin
      | ret s =>
        rw [hb] at fin
        refine ⟨fuelWeight fuel + cost, by omega, .run fuel ?_⟩
        rw [hb]
        exact .ret fin
      | trap t =>
        rw [hb] at fin
        refine ⟨fuelWeight fuel + cost, by omega, .run fuel ?_⟩
        rw [hb]
        exact .trap fin

public theorem ResumesAt.enterBlock {mi : ModuleInst} {body : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {rank : Nat}
    (run : ResumesAt mi (.block body :: rest) ks st out rank) :
    ∃ nextRank < rank, ResumesAt mi body.toList (⟨rest, rest⟩ :: ks) st out nextRank := by
  apply ResumesAt.enter _ _ run
  · rw [evalSeq.eq_def 0]
  · intro f; rw [evalSeq]

public theorem ResumesAt.enterLoop {mi : ModuleInst} {body : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {rank : Nat}
    (run : ResumesAt mi (.loop body :: rest) ks st out rank) :
    ∃ nextRank < rank,
      ResumesAt mi body.toList (⟨rest, .loop body :: rest⟩ :: ks) st out nextRank := by
  apply ResumesAt.enter _ _ run
  · rw [evalSeq.eq_def 0]
  · intro f; rw [evalSeq]

public theorem ResumesAt.enterIf {mi : ModuleInst} {yes no : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {c : UInt32} {tl : List Value} {rank : Nat}
    (stack : st.stack = .i32 c :: tl) (run : ResumesAt mi (.if_ yes no :: rest) ks st out rank) :
    ∃ nextRank < rank, ResumesAt mi (if c == 0 then no.toList else yes.toList)
      (⟨rest, rest⟩ :: ks) { st with stack := tl } out nextRank := by
  apply ResumesAt.enter _ _ run
  · rw [evalSeq.eq_def 0]
  · intro f
    rw [evalSeq.eq_def (f+1) (.if_ yes no :: rest) mi st]
    simp only [stack]

public theorem ResumesAt.linearOk {mi : ModuleInst} {i : Instr} {rest : List Instr}
    {ks : List Frame} {st next : St} {out : Res} {rank : Nat}
    (linear : i.linear = true) (step : stepLinear st i = .ok next)
    (run : ResumesAt mi (i :: rest) ks st out rank) :
    ∃ nextRank < rank, ResumesAt mi rest ks next out nextRank := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [evalSeq_linear i rest mi st fuel linear, step] at fin
      have d := fuelWeight_split fuel
      exact ⟨_, by omega, .run fuel fin⟩

public theorem ResumesAt.linearError {mi : ModuleInst} {i : Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {t : Trap} {rank : Nat}
    (linear : i.linear = true) (step : stepLinear st i = .error t)
    (run : ResumesAt mi (i :: rest) ks st out rank) : out = .trap t := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel => rw [evalSeq_linear i rest mi st fuel linear, step] at fin; exact fin.trap_eq

/-- A wrong-width condition traps before selecting either arm. -/
public theorem ResumesAt.badIf {mi : ModuleInst} {yes no : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {rank : Nat} {v : Value} {tl : List Value}
    (stack : st.stack = v :: tl) (wrong : ∀ c, v ≠ .i32 c)
    (run : ResumesAt mi (.if_ yes no :: rest) ks st out rank) : out = .trap .unreachable := by
  cases run with
  | run fuel fin =>
    cases fuel with
    | zero => rw [evalSeq.eq_def 0] at fin; exact (fin.notTimeout rfl).elim
    | succ fuel =>
      rw [evalSeq.eq_def (fuel+1) (.if_ yes no :: rest) mi st] at fin
      dsimp only at fin
      rw [stack] at fin
      cases v with
      | i32 c => exact (wrong c rfl).elim
      | _ => exact fin.trap_eq

end Revold.Wasm
