/-
Revold Theorems: reach simulation for a spliced callee.

A callee whose arms form a `Good` program splices into its caller. `splicedAgrees`
states this as a run equation; a driver chaining several call sites needs the
*reach* form instead, since the run result has no intermediate states and a chain
must stop at each landing arm. `spliceStepNext` is the per-step form (a callee
successor step lifts to index `1 + d` in the embedded state) and `spliceReaches`
is its reach-level closure.
-/

module
public import Revold.Theorems.ChainSeg

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace Revold.Theorems.SpliceReach
open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

private theorem spliceStepJump (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId)
    (callee next : St) (a : Fmir.Arm) (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (target : BlockId) (jargs : List ValId) (tr : a.transfer = .jump target jargs)
    (b : Fmir.Arm) (bound : St) (targetFound : p.arms[target]? = some b)
    (boundArgs : Smir.bindArgs b.params jargs next = some bound) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (1 + target) (Revold.Theorems.Relocate.embed before after bound) := by
  have sp := spliced_step_arm before after p eargs dsts types cont results bid callee next a
    found fits ran
  rw [tr] at sp
  simp only [Fmir.InlineFunc.shiftTransfer] at sp
  have hj := jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont
    results target jargs next bound b targetFound
    (by
      have t := good.transferRoom bid a found
      rw [tr] at t
      simp only [Fmir.InlineFunc.transferVals] at t
      rw [Revold.Theorems.Relocate.runInstrs_size a.ops callee next ran, size]
      exact t)
    (by
      have t := (good.params target b targetFound).2
      rw [Revold.Theorems.Relocate.runInstrs_size a.ops callee next ran, size]
      exact t)
    boundArgs
  exact sp.trans hj


open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

private theorem spliceStepBranch (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId)
    (callee next : St) (a : Fmir.Arm) (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (tr : a.transfer = .branch cond yes ya no na)
    (d : BlockId) (st : St)
    (h : Fmir.step p.arms bid callee = .next d st) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (1 + d) (Revold.Theorems.Relocate.embed before after st) := by
  have nextSize := Revold.Theorems.Relocate.runInstrs_size a.ops callee next ran
  have condRoom : cond < next.env.size := by
    have tin := good.transferRoom bid a found
    rw [tr] at tin
    simp only [Fmir.InlineFunc.transferVals] at tin
    have hh := List.all_eq_true.mp tin cond (by simp)
    have hb : cond < p.nVals := decide_eq_true_eq.mp hh
    rw [nextSize, size]; exact hb
  unfold Fmir.step at h
  rw [found] at h
  dsimp only at h
  rw [ran] at h
  simp only [tr] at h
  cases read : next.env[cond]? with
  | none => rw [read] at h; cases h
  | some v =>
    cases v with
    | i32 c =>
      rw [read] at h
      have ex : ∃ b, p.arms[if (c != 0) = true then yes else no]? = some b := by
        by_cases hc : (c != 0) = true
        · have hh := h
          simp only [hc, ite_true] at hh
          unfold Fmir.jump at hh
          cases ha : p.arms[yes]? with
          | none => rw [ha] at hh; cases hh
          | some arm =>
            rw [ha] at hh
            simp only [Option.bind_some] at hh
            cases hb : Smir.bindArgs arm.params ya next with
            | none => rw [hb] at hh; cases hh
            | some bound =>
              rw [hb] at hh
              exact ⟨arm, by simpa only [hc, ite_true] using ha⟩
        · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
          have hh := h
          simp only [z, Bool.false_eq_true, ite_false] at hh
          unfold Fmir.jump at hh
          cases ha : p.arms[no]? with
          | none => rw [ha] at hh; cases hh
          | some arm =>
            rw [ha] at hh
            simp only [Option.bind_some] at hh
            cases hb : Smir.bindArgs arm.params na next with
            | none => rw [hb] at hh; cases hh
            | some bound =>
              rw [hb] at hh
              exact ⟨arm, by simpa only [z, Bool.false_eq_true, ite_false] using ha⟩
      obtain ⟨b, tfound⟩ := ex
      have sp := branchCase before after p eargs dsts types cont results good bid
        callee next a b found fits ran size cond yes no ya na tr condRoom c read tfound
      by_cases hc : (c != 0) = true
      · have tf : p.arms[yes]? = some b := by simpa only [hc, ite_true] using tfound
        have hh := h
        simp only [hc, ite_true] at hh
        unfold Fmir.jump at hh
        rw [tf] at hh
        simp only [Option.bind_some] at hh
        cases hb : Smir.bindArgs b.params ya next with
        | none =>
          rw [hb] at hh
          cases hh
        | some bound =>
          rw [hb] at hh
          injection hh with h1 h2
          subst h1
          rw [← h2]
          rw [sp]
          simp only [hc, ite_true, hb]
      · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
        have tf : p.arms[no]? = some b := by
          simpa only [z, Bool.false_eq_true, ite_false] using tfound
        have hh := h
        simp only [z, Bool.false_eq_true, ite_false] at hh
        unfold Fmir.jump at hh
        rw [tf] at hh
        simp only [Option.bind_some] at hh
        cases hb : Smir.bindArgs b.params na next with
        | none =>
          rw [hb] at hh
          cases hh
        | some bound =>
          rw [hb] at hh
          injection hh with h1 h2
          subst h1
          rw [← h2]
          rw [sp]
          simp only [z, Bool.false_eq_true, ite_false, hb]
    | _ => rw [read] at h; cases h


open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

private theorem spliceStepSelect (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId)
    (callee next : St) (a : Fmir.Arm) (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (sel : ValId) (targets : Array BlockId) (fallback : BlockId) (sargs : List ValId)
    (tr : a.transfer = .select sel targets fallback sargs)
    (d : BlockId) (st : St)
    (h : Fmir.step p.arms bid callee = .next d st) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (1 + d) (Revold.Theorems.Relocate.embed before after st) := by
  have nextSize := Revold.Theorems.Relocate.runInstrs_size a.ops callee next ran
  have selRoom : sel < next.env.size := by
    have tin := good.transferRoom bid a found
    rw [tr] at tin
    simp only [Fmir.InlineFunc.transferVals] at tin
    have hh := List.all_eq_true.mp tin sel (by simp)
    have hb : sel < p.nVals := decide_eq_true_eq.mp hh
    rw [nextSize, size]; exact hb
  unfold Fmir.step at h
  rw [found] at h
  dsimp only at h
  rw [ran] at h
  simp only [tr] at h
  cases read : next.env[sel]? with
  | none => rw [read] at h; cases h
  | some v =>
    cases v with
    | i32 c =>
      simp only [read] at h
      unfold Fmir.jump at h
      cases ha : p.arms[targets[c.toNat]?.getD fallback]? with
      | none => rw [ha] at h; simp only [Option.bind_none] at h; cases h
      | some b =>
        rw [ha] at h
        simp only [Option.bind_some] at h
        cases hb : Smir.bindArgs b.params sargs next with
        | none => rw [hb] at h; cases h
        | some bound =>
          rw [hb] at h
          injection h with h1 h2
          subst h1
          rw [← h2]
          have sp := selectCase before after p eargs dsts types cont results good bid
            callee next a b found fits ran size sel targets fallback sargs tr selRoom c read ha
          rw [sp]
          simp only [hb]
    | _ => rw [read] at h; cases h


open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

private theorem spliceStepChecked (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId)
    (callee next : St) (a : Fmir.Arm) (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (sel : ValId) (targets : Array (Except Trap BlockId)) (sargs : List ValId)
    (tr : a.transfer = .selectChecked sel targets sargs)
    (d : BlockId) (st : St)
    (h : Fmir.step p.arms bid callee = .next d st) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (1 + d) (Revold.Theorems.Relocate.embed before after st) := by
  have nextSize := Revold.Theorems.Relocate.runInstrs_size a.ops callee next ran
  have selRoom : sel < next.env.size := by
    have tin := good.transferRoom bid a found
    rw [tr] at tin
    simp only [Fmir.InlineFunc.transferVals] at tin
    have hh := List.all_eq_true.mp tin sel (by simp)
    have hb : sel < p.nVals := decide_eq_true_eq.mp hh
    rw [nextSize, size]; exact hb
  unfold Fmir.step at h
  rw [found] at h
  dsimp only at h
  rw [ran] at h
  simp only [tr] at h
  cases read : next.env[sel]? with
  | none => rw [read] at h; cases h
  | some v =>
    cases v with
    | i32 c =>
      simp only [read] at h
      cases hk : targets[c.toNat]?.getD (.error .undefinedElem) with
      | error t => rw [hk] at h; cases h
      | ok tg =>
        simp only [hk] at h
        unfold Fmir.jump at h
        cases ha : p.arms[tg]? with
        | none => simp only [ha, Option.bind_none] at h; cases h
        | some b =>
          simp only [ha, Option.bind_some] at h
          cases hb : Smir.bindArgs b.params sargs next with
          | none => simp only [hb] at h; cases h
          | some bound =>
            simp only [hb] at h
            injection h with h1 h2
            subst h1
            rw [← h2]
            have sp := selectCheckedCase before after p eargs dsts types cont results good bid
              callee next a found fits ran size sel targets sargs tr selRoom c read
              (fun t ht => by
                rw [hk] at ht
                injection ht with htg
                subst htg
                exact (Array.getElem?_eq_some_iff.mp ha).1)
            rw [sp]
            simp only [hk, ha, hb]
    | _ => rw [read] at h; cases h


open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

/-- Any callee successor step lifts into the spliced program. -/
public theorem spliceStepNext (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId) (hbound : bid < p.arms.size)
    (callee : St) (size : callee.env.size = p.nVals) (d : BlockId) (st : St)
    (h : Fmir.step p.arms bid callee = .next d st) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (1 + d) (Revold.Theorems.Relocate.embed before after st) := by
  have found : p.arms[bid]? = some p.arms[bid] := Array.getElem?_eq_getElem hbound
  have fits : Smir.Relocate.fits callee.env.size p.arms[bid].ops = true := by
    rw [size]; exact good.ops bid p.arms[bid] found
  cases hr : runInstrsFrom callee p.arms[bid].ops 0 with
  | error t =>
    unfold Fmir.step at h
    rw [found] at h
    dsimp only at h
    rw [hr] at h
    cases h
  | ok next =>
    cases tr : p.arms[bid].transfer with
    | jump target jargs =>
      have eq : Fmir.step p.arms bid callee =
          (match p.arms[target]? with
           | none => .trap .unreachable
           | some b =>
             match Smir.bindArgs b.params jargs next with
             | some bound => Fmir.Step.next target bound
             | none => .trap .unreachable) := by
        unfold Fmir.step
        rw [found]
        dsimp only
        rw [hr]
        simp only [tr, Fmir.jump]
        cases p.arms[target]? with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          cases Smir.bindArgs b.params jargs next with
          | none => rfl
          | some bound => rfl
      rw [eq] at h
      cases ha : p.arms[target]? with
      | none => rw [ha] at h; cases h
      | some b =>
        rw [ha] at h
        simp only at h
        cases hb : Smir.bindArgs b.params jargs next with
        | none => rw [hb] at h; cases h
        | some bound =>
          rw [hb] at h
          injection h with h1 h2
          subst h1
          rw [← h2]
          exact spliceStepJump before after p eargs dsts types cont
            results good bid callee next p.arms[bid] found fits hr size target jargs tr
            b bound ha hb
    | ret vals =>
      unfold Fmir.step at h
      rw [found] at h
      dsimp only at h
      rw [hr] at h
      simp only [tr] at h
      cases h
    | branch cond yes ya no na =>
      exact spliceStepBranch before after p eargs dsts types cont results
        good bid callee next p.arms[bid] found fits hr size cond yes no ya na tr d st h
    | select sel targets fallback sargs =>
      exact spliceStepSelect before after p eargs dsts types cont results
        good bid callee next p.arms[bid] found fits hr size sel targets fallback sargs tr d st h
    | selectChecked sel targets sargs =>
      exact spliceStepChecked before after p eargs dsts types cont results
        good bid callee next p.arms[bid] found fits hr size sel targets sargs tr d st h


open Revold.Smir
open Revold.Theorems.Reaches
open Revold.Theorems.InlineFunc
open Fmir.InlineFunc (emit)

private theorem step_env_size (arms : Array Fmir.Arm) (pc : BlockId) (st : St)
    (d : BlockId) (s : St) (h : Fmir.step arms pc st = .next d s) :
    s.env.size = st.env.size := by
  unfold Fmir.step at h
  cases ha : arms[pc]? with
  | none => rw [ha] at h; cases h
  | some arm =>
    rw [ha] at h
    dsimp only at h
    cases hr : runInstrsFrom st arm.ops 0 with
    | error t => rw [hr] at h; cases h
    | ok next =>
      rw [hr] at h
      have nextSize := Revold.Theorems.Relocate.runInstrs_size arm.ops st next hr
      cases tr : arm.transfer with
      | jump target jargs =>
        simp only [tr, Fmir.jump] at h
        cases ht : arms[target]? with
        | none => rw [ht] at h; simp only [Option.bind_none] at h; cases h
        | some b =>
          rw [ht] at h
          simp only [Option.bind_some] at h
          cases hb : Smir.bindArgs b.params jargs next with
          | none => rw [hb] at h; cases h
          | some bound =>
            rw [hb] at h
            injection h with _ h2
            subst h2
            rw [bindArgs_size b.params jargs next bound hb, nextSize]
      | branch cond yes ya no na =>
        simp only [tr] at h
        cases rd : next.env[cond]? with
        | none => rw [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            rw [rd] at h
            by_cases hc : (c != 0) = true
            · simp only [hc, ite_true, Fmir.jump] at h
              cases ht : arms[yes]? with
              | none => rw [ht] at h; simp only [Option.bind_none] at h; cases h
              | some b =>
                rw [ht] at h
                simp only [Option.bind_some] at h
                cases hb : Smir.bindArgs b.params ya next with
                | none => rw [hb] at h; cases h
                | some bound =>
                  rw [hb] at h
                  injection h with _ h2
                  subst h2
                  rw [bindArgs_size b.params ya next bound hb, nextSize]
            · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
              simp only [z, Bool.false_eq_true, ite_false, Fmir.jump] at h
              cases ht : arms[no]? with
              | none => rw [ht] at h; simp only [Option.bind_none] at h; cases h
              | some b =>
                rw [ht] at h
                simp only [Option.bind_some] at h
                cases hb : Smir.bindArgs b.params na next with
                | none => rw [hb] at h; cases h
                | some bound =>
                  rw [hb] at h
                  injection h with _ h2
                  subst h2
                  rw [bindArgs_size b.params na next bound hb, nextSize]
          | _ => rw [rd] at h; cases h
      | select sel targets fallback sargs =>
        simp only [tr] at h
        cases rd : next.env[sel]? with
        | none => rw [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            rw [rd] at h
            simp only [Fmir.jump] at h
            cases ht : arms[targets[c.toNat]?.getD fallback]? with
            | none => rw [ht] at h; simp only [Option.bind_none] at h; cases h
            | some b =>
              rw [ht] at h
              simp only [Option.bind_some] at h
              cases hb : Smir.bindArgs b.params sargs next with
              | none => rw [hb] at h; cases h
              | some bound =>
                rw [hb] at h
                injection h with _ h2
                subst h2
                rw [bindArgs_size b.params sargs next bound hb, nextSize]
          | _ => rw [rd] at h; cases h
      | selectChecked sel targets sargs =>
        simp only [tr] at h
        cases rd : next.env[sel]? with
        | none => rw [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            rw [rd] at h
            cases hk : targets[c.toNat]?.getD (.error .undefinedElem) with
            | error t => simp only [hk] at h; cases h
            | ok tg =>
              simp only [hk] at h
              simp only [Fmir.jump] at h
              cases ht : arms[tg]? with
              | none => rw [ht] at h; simp only [Option.bind_none] at h; cases h
              | some b =>
                rw [ht] at h
                simp only [Option.bind_some] at h
                cases hb : Smir.bindArgs b.params sargs next with
                | none => rw [hb] at h; cases h
                | some bound =>
                  rw [hb] at h
                  injection h with _ h2
                  subst h2
                  rw [bindArgs_size b.params sargs next bound hb, nextSize]
          | _ => rw [rd] at h; cases h
      | ret vals => simp only [tr] at h; cases h

private theorem step_pc_lt (arms : Array Fmir.Arm) {pc : BlockId} {st : St}
    {d : BlockId} {s : St} (h : Fmir.step arms pc st = .next d s) :
    pc < arms.size := by
  unfold Fmir.step at h
  cases ha : arms[pc]? with
  | none => rw [ha] at h; cases h
  | some arm => exact (Array.getElem?_eq_some_iff.mp ha).1

/-- A reach of a `Good` callee lifts into its splice: indices shift by one and
every state is embedded. -/
public theorem spliceReaches (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) {n : Nat} {bid : BlockId} {callee : St}
    {bid' : BlockId} {callee' : St}
    (r : Reaches p.arms n bid callee bid' callee') :
    callee.env.size = p.nVals →
    Reaches (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        n (1 + bid) (Revold.Theorems.Relocate.embed before after callee)
        (1 + bid') (Revold.Theorems.Relocate.embed before after callee') := by
  induction r with
  | zero => intro _; exact .zero _ _
  | @succ k p0 st0 d s p1 st1 hstep r' ih =>
    intro size
    have hb0 : p0 < p.arms.size := step_pc_lt p.arms hstep
    have hsize : s.env.size = p.nVals := by
      rw [step_env_size p.arms p0 st0 d s hstep]; exact size
    exact .succ
      (spliceStepNext before after p eargs dsts types cont results
        good p0 hb0 st0 size d s hstep)
      (ih hsize)

end Revold.Theorems.SpliceReach
