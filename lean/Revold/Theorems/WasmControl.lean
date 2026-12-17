module

public import Revold.Wasm.Exec

set_option autoImplicit false

namespace Revold.Wasm

/-- Increasing the interpreter budget can turn a timeout into an outcome,
but cannot change an already finished outcome (including a branch). -/
private def Extends (old new : Res) : Prop := old = .timeout ∨ old = new

private theorem Extends.onCall {a b : Res} (h : Extends a b)
    (ty : FuncType) (caller : St) (below : List Value)
    (old new : St → Res) (k : ∀ st, Extends (old st) (new st)) :
    Extends (a.onCall ty caller below old) (b.onCall ty caller below new) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · cases a with
    | br n st =>
      cases n with
      | zero => simp only [Res.onCall]; split; exact k _; exact Or.inr rfl
      | succ => exact Or.inr rfl
    | ok st | ret st => simp only [Res.onCall]; split; exact k _; exact Or.inr rfl
    | _ => exact Or.inr rfl

private theorem Extends.invoke (callee : Except Trap (Func × FuncType)) (caller : St)
    (oldBody newBody : List Instr → St → Res) (oldNext newNext : St → Res)
    (body : ∀ code st, Extends (oldBody code st) (newBody code st))
    (next : ∀ st, Extends (oldNext st) (newNext st)) :
    Extends (invoke callee caller oldBody oldNext) (invoke callee caller newBody newNext) := by
  cases callee with
  | error => exact Or.inr rfl
  | ok pair =>
    obtain ⟨fn, ty⟩ := pair
    unfold Revold.Wasm.invoke
    dsimp only
    cases prepareCall ty caller with
    | none => exact Or.inr rfl
    | some pair =>
      obtain ⟨entry, below⟩ := pair
      exact (body fn.body.toList entry).onCall ty caller below oldNext newNext next

private theorem Extends.label {a b : Res} (h : Extends a b)
    (normalOld normalNew branchOld branchNew : St → Res)
    (normal : ∀ st, Extends (normalOld st) (normalNew st))
    (branch : ∀ st, Extends (branchOld st) (branchNew st)) :
    Extends (a.onLabel normalOld branchOld) (b.onLabel normalNew branchNew) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · cases a with
    | ok st => exact normal st
    | br n st => cases n; exact branch st; exact Or.inr rfl
    | _ => exact Or.inr rfl

private theorem evalSeq_succ_extends (mi : ModuleInst) (fuel : Nat) (code : List Instr) (ws : St) :
    Extends (evalSeq fuel code mi ws) (evalSeq (fuel + 1) code mi ws) := by
  induction fuel generalizing code ws with
  | zero =>
    cases code with
    | nil => exact Or.inr (by simp only [evalSeq_nil])
    | cons i rest => exact Or.inl (by rw [evalSeq.eq_def 0 (i :: rest) mi ws])
  | succ f ih =>
    cases code with
    | nil => exact Or.inr (by simp only [evalSeq_nil])
    | cons i rest =>
      by_cases linear : i.linear = true
      · rw [evalSeq_linear _ _ _ _ _ linear, evalSeq_linear _ _ _ _ _ linear]
        cases stepLinear ws i with
        | ok st => exact ih rest st
        | error t => exact Or.inr rfl
      · cases i <;> try simp [Instr.linear] at linear
        case block body =>
          rw [evalSeq.eq_3 mi ws f, evalSeq.eq_3 mi ws (f+1)]
          exact Extends.label (ih body.toList ws) _ _ _ _ (ih rest) (ih rest)
        case loop body =>
          rw [evalSeq.eq_4 mi ws f, evalSeq.eq_4 mi ws (f+1)]
          exact Extends.label (ih body.toList ws) _ _ _ _ (ih rest) (ih (.loop body :: rest))
        case if_ yes no =>
          rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]
          dsimp only
          cases ws.stack with
          | nil => exact Or.inr rfl
          | cons v vs =>
            cases v with
            | i32 c =>
              exact Extends.label
                (ih (if c == 0 then no.toList else yes.toList) { ws with stack := vs })
                _ _ _ _ (ih rest) (ih rest)
            | _ => exact Or.inr rfl
        case br => rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]; exact Or.inr rfl
        case brTable => rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]; exact Or.inr rfl
        case return_ => rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]; exact Or.inr rfl
        case call id =>
          rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]
          dsimp only
          exact Extends.invoke (mi.resolveFunc id) ws _ _ _ _ ih (ih rest)
        case callIndirect typeIdx tableIdx =>
          rw [evalSeq.eq_def (f+1), evalSeq.eq_def (f+1+1)]
          dsimp only
          cases ws.stack with
          | nil => exact Or.inr rfl
          | cons v vs =>
            cases v with
            | i32 slot =>
              exact Extends.invoke (mi.resolveIndirect typeIdx tableIdx slot.toNat)
                { ws with stack := vs } _ _ _ _ ih (ih rest)
            | _ => exact Or.inr rfl

/-- A non-timeout source execution has the same result at any larger fuel. -/
public theorem evalSeq_of_le (mi : ModuleInst) (code : List Instr) (ws : St)
    {fuel larger : Nat} {res : Res} (hle : fuel ≤ larger)
    (h : evalSeq fuel code mi ws = res) (finished : res ≠ .timeout) :
    evalSeq larger code mi ws = res := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction extra with
  | zero => exact h
  | succ extra ih =>
    have step := evalSeq_succ_extends mi (fuel + extra) code ws
    rw [ih] at step
    exact (step.resolve_left finished).symm

/-- An enclosing Wasm label has two continuations. Normal fallthrough
always takes `after`. Branch zero takes `label`, which restarts a loop
or skips to the suffix of a block or conditional. -/
public structure Frame where
  after : List Instr
  label : List Instr

/-- Evaluate an outcome through its enclosing labels. Each continuation can
use its own fuel witness. Timeout never supplies a witness. -/
@[expose] public def Finishes (mi : ModuleInst) : List Frame → Res → Res → Prop
  | [], r, out => r = out ∧ r ≠ .timeout
  | k :: ks, .ok st, out => ∃ fuel, Finishes mi ks (evalSeq fuel k.after mi st) out
  | k :: ks, .br 0 st, out => ∃ fuel, Finishes mi ks (evalSeq fuel k.label mi st) out
  | _ :: ks, .br (n+1) st, out => Finishes mi ks (.br n st) out
  | _ :: ks, .ret st, out => Finishes mi ks (.ret st) out
  | _ :: ks, .trap t, out => Finishes mi ks (.trap t) out
  | _ :: _, .timeout, _ => False

/-- Eventual evaluation of residual code within its lexical context. -/
@[expose] public def Resumes (mi : ModuleInst) (code : List Instr) (ks : List Frame)
    (st : St) (out : Res) : Prop :=
  ∃ fuel, Finishes mi ks (evalSeq fuel code mi st) out

public theorem Finishes.notTimeout {mi : ModuleInst} {ks : List Frame} {r out : Res}
    (h : Finishes mi ks r out) : r ≠ .timeout := by
  rintro rfl
  cases ks with
  | nil => exact h.2 rfl
  | cons => exact h

public theorem Finishes.trap (mi : ModuleInst) (ks : List Frame) (t : Trap) :
    Finishes mi ks (.trap t) (.trap t) := by
  induction ks with
  | nil => exact ⟨rfl, by intro h; cases h⟩
  | cons _ _ ih => exact ih

public theorem Finishes.ret (mi : ModuleInst) (ks : List Frame) (st : St) :
    Finishes mi ks (.ret st) (.ret st) := by
  induction ks with
  | nil => exact ⟨rfl, by intro h; cases h⟩
  | cons _ _ ih => exact ih

/-- Replay entry to a structured construct. The body and either continuation
may have used different budgets; enlarge both to the same budget. -/
private theorem resumes_enter (mi : ModuleInst) (code body : List Instr) (k : Frame)
    (ks : List Frame) (st bodySt : St) (out : Res)
    (step : ∀ f, evalSeq (f+1) code mi st = (evalSeq f body mi bodySt).onLabel
      (evalSeq f k.after mi) (evalSeq f k.label mi))
    (h : Resumes mi body (k :: ks) bodySt out) : Resumes mi code ks st out := by
  obtain ⟨f, ran⟩ := h
  cases he : evalSeq f body mi bodySt with
  | timeout => exact (ran.notTimeout he).elim
  | trap t =>
    rw [he] at ran
    exact ⟨f+1, by rw [step, he]; exact ran⟩
  | ret s =>
    rw [he] at ran
    exact ⟨f+1, by rw [step, he]; exact ran⟩
  | ok s =>
    rw [he] at ran
    obtain ⟨g, cont⟩ := ran
    have hb := evalSeq_of_le mi body bodySt (Nat.le_max_left f g) he (by intro h; cases h)
    have hc := evalSeq_of_le mi k.after s (Nat.le_max_right f g) rfl cont.notTimeout
    refine ⟨max f g + 1, ?_⟩
    rw [step, hb]
    change Finishes mi ks (evalSeq (max f g) k.after mi s) out
    rwa [hc]
  | br n s =>
    cases n with
    | succ n =>
      rw [he] at ran
      exact ⟨f+1, by rw [step, he]; exact ran⟩
    | zero =>
      rw [he] at ran
      obtain ⟨g, cont⟩ := ran
      have hb := evalSeq_of_le mi body bodySt (Nat.le_max_left f g) he (by intro h; cases h)
      have hc := evalSeq_of_le mi k.label s (Nat.le_max_right f g) rfl cont.notTimeout
      refine ⟨max f g + 1, ?_⟩
      rw [step, hb]
      change Finishes mi ks (evalSeq (max f g) k.label mi s) out
      rwa [hc]

public theorem Resumes.enterBlock {mi : ModuleInst} {body : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res}
    (h : Resumes mi body.toList (⟨rest, rest⟩ :: ks) st out) :
    Resumes mi (.block body :: rest) ks st out := by
  apply resumes_enter mi _ _ _ _ _ _ _ _ h
  intro f
  rw [evalSeq]

public theorem Resumes.enterLoop {mi : ModuleInst} {body : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res}
    (h : Resumes mi body.toList (⟨rest, .loop body :: rest⟩ :: ks) st out) :
    Resumes mi (.loop body :: rest) ks st out := by
  apply resumes_enter mi _ _ _ _ _ _ _ _ h
  intro f
  rw [evalSeq]

public theorem Resumes.enterIf {mi : ModuleInst} {yes no : Array Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {out : Res} {c : UInt32} {tl : List Value}
    (stack : st.stack = .i32 c :: tl)
    (h : Resumes mi (if c == 0 then no.toList else yes.toList)
      (⟨rest, rest⟩ :: ks) { st with stack := tl } out) :
    Resumes mi (.if_ yes no :: rest) ks st out := by
  apply resumes_enter mi _ _ _ _ _ _ _ _ h
  intro f
  rw [evalSeq.eq_def (f+1) (.if_ yes no :: rest) mi st]
  simp only [stack]

public theorem Resumes.fallthrough {mi : ModuleInst} {k : Frame} {ks : List Frame}
    {st : St} {out : Res} (h : Resumes mi k.after ks st out) :
    Resumes mi [] (k :: ks) st out := by
  refine ⟨0, ?_⟩
  rw [evalSeq_nil]
  exact h

public theorem Resumes.linearStep {mi : ModuleInst} {i : Instr} {rest : List Instr}
    {ks : List Frame} {st next : St} {out : Res}
    (linear : i.linear = true) (step : stepLinear st i = .ok next)
    (h : Resumes mi rest ks next out) : Resumes mi (i :: rest) ks st out := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f+1, ?_⟩
  rw [evalSeq_linear _ _ _ _ _ linear, step]
  exact hf

public theorem Resumes.linearTrap {mi : ModuleInst} {i : Instr} {rest : List Instr}
    {ks : List Frame} {st : St} {t : Trap}
    (linear : i.linear = true) (step : stepLinear st i = .error t) :
    Resumes mi (i :: rest) ks st (.trap t) := by
  refine ⟨1, ?_⟩
  rw [show (1 : Nat) = 0+1 from rfl, evalSeq_linear _ _ _ _ _ linear, step]
  exact Finishes.trap _ _ _

/-- Choose a lexical branch target, discarding the frames crossed. -/
@[expose] public def branchFrame : Nat → List Frame → Option (List Instr × List Frame)
  | 0, k :: ks => some (k.label, ks)
  | n+1, _ :: ks => branchFrame n ks
  | _, [] => none

public theorem Finishes.branch {mi : ModuleInst} {ks : List Frame} {n : Nat} {st : St}
    {out : Res} {code : List Instr} {tail : List Frame}
    (target : branchFrame n ks = some (code, tail)) (h : Resumes mi code tail st out) :
    Finishes mi ks (.br n st) out := by
  induction ks generalizing n with
  | nil => cases n <;> contradiction
  | cons k ks ih =>
    cases n with
    | zero =>
      simp only [branchFrame, Option.some.injEq, Prod.mk.injEq] at target
      obtain ⟨rfl, rfl⟩ := target
      exact h
    | succ n => exact ih target

public theorem Resumes.branch {mi : ModuleInst} {ks : List Frame} {n : Nat} {st : St}
    {out : Res} {code rest : List Instr} {tail : List Frame}
    (target : branchFrame n ks = some (code, tail)) (h : Resumes mi code tail st out) :
    Resumes mi (.br n :: rest) ks st out := by
  refine ⟨1, ?_⟩
  rw [evalSeq.eq_def 1 (.br n :: rest) mi st]
  exact Finishes.branch target h

/-- A well-typed table selector reduces to the selected lexical branch. -/
public theorem evalSeq_brTable_i32 (fuel : Nat) (targets : Array Nat) (fallback : Nat)
    (rest : List Instr) (mi : ModuleInst) (st : St) (c : UInt32) (tl : List Value)
    (stack : st.stack = .i32 c :: tl) :
    evalSeq (fuel+1) (.brTable targets fallback :: rest) mi st =
      .br (targets[c.toNat]?.getD fallback) { st with stack := tl } := by
  rw [evalSeq.eq_def (fuel+1)]
  dsimp only
  rw [stack]

public theorem Resumes.tableBranch {mi : ModuleInst} {targets : Array Nat} {fallback : Nat}
    {ks tail : List Frame} {code rest : List Instr} {st : St} {out : Res}
    {c : UInt32} {tl : List Value} (stack : st.stack = .i32 c :: tl)
    (target : branchFrame (targets[c.toNat]?.getD fallback) ks = some (code, tail))
    (h : Resumes mi code tail { st with stack := tl } out) :
    Resumes mi (.brTable targets fallback :: rest) ks st out := by
  refine ⟨1, ?_⟩
  rw [evalSeq_brTable_i32 0 _ _ _ _ _ _ _ stack]
  exact Finishes.branch target h

public theorem Resumes.explicitReturn (mi : ModuleInst) (ks : List Frame) (rest : List Instr)
    (st : St) : Resumes mi (.return_ :: rest) ks st (.ret st) := by
  refine ⟨1, ?_⟩
  rw [evalSeq.eq_def 1 (.return_ :: rest) mi st]
  exact Finishes.ret _ _ _

end Revold.Wasm
