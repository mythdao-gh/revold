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

public theorem step_env_size (arms : Array Fmir.Arm) (pc : BlockId) (st : St)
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

public theorem step_pc_lt (arms : Array Fmir.Arm) {pc : BlockId} {st : St}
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

/-- A callee `ret` step corresponds to a spliced step onto the landing arm with
the caller's destinations bound, provided the result type check passes. -/
public theorem spliceStepRet (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (bid : BlockId)
    (callee next : St) (a : Fmir.Arm) (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (vids : List ValId) (tr : a.transfer = .ret vids)
    (dstsRoom : dsts.all (· < before.size) = true) (unique : dsts.Nodup)
    (arity : dsts.length = types.length)
    (typed : (vids.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types)
    (bound : St)
    (hbind : Smir.bindDsts ⟨before, next.mem⟩ dsts
      (vids.map (fun id => next.env[id]?.getD (.i32 0))) = some bound) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (p.arms.size + 1) (Revold.Theorems.Relocate.embed bound.env after next) := by
  have rc := returnCase before after p eargs dsts types cont results good bid callee next a
    found fits ran size vids tr dstsRoom unique arity
  rw [rc]
  simp only [typed, hbind, ite_true]


/-- A reach preserves the environment size. -/
public theorem reaches_env_size (arms : Array Fmir.Arm) :
    ∀ {n : Nat} {pc : BlockId} {st : St} {pc' : BlockId} {st' : St},
      Reaches arms n pc st pc' st' → st'.env.size = st.env.size
  | _, _, _, _, _, .zero _ _ => rfl
  | _, _, _, _, _, .succ hstep r' => by
    rw [reaches_env_size arms r', Revold.Theorems.SpliceReach.step_env_size arms _ _ _ _ hstep]

/-- A step that returns came from an arm whose transfer is a `ret`. -/
public theorem step_ret_inv (arms : Array Fmir.Arm) (pc : BlockId) (st : St)
    (vals : List Value) (mem : ByteArray)
    (h : Fmir.step arms pc st = .ret vals mem) :
    ∃ (a : Fmir.Arm) (next : St) (vids : List ValId),
      arms[pc]? = some a ∧ a.transfer = .ret vids ∧
      runInstrsFrom st a.ops 0 = .ok next ∧
      vals = vids.map (fun id => next.env[id]?.getD (.i32 0)) ∧
      mem = next.mem := by
  unfold Fmir.step at h
  cases ha : arms[pc]? with
  | none => simp only [ha] at h; cases h
  | some a =>
    simp only [ha] at h
    cases hr : runInstrsFrom st a.ops 0 with
    | error t => simp only [hr] at h; cases h
    | ok next =>
      simp only [hr] at h
      cases tr : a.transfer with
      | jump target jargs =>
        simp only [tr] at h
        unfold Fmir.jump at h
        cases ht : arms[target]? with
        | none => simp only [ht, Option.bind_none] at h; cases h
        | some b =>
          simp only [ht, Option.bind_some] at h
          cases hb : Smir.bindArgs b.params jargs next with
          | none => simp only [hb] at h; cases h
          | some bound => simp only [hb] at h; cases h
      | branch cond yes ya no na =>
        simp only [tr] at h
        cases rd : next.env[cond]? with
        | none => simp only [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            simp only [rd] at h
            by_cases hc : (c != 0) = true
            · simp only [hc, ite_true] at h
              unfold Fmir.jump at h
              cases ht : arms[yes]? with
              | none => simp only [ht, Option.bind_none] at h; cases h
              | some b =>
                simp only [ht, Option.bind_some] at h
                cases hb : Smir.bindArgs b.params ya next with
                | none => simp only [hb] at h; cases h
                | some bound => simp only [hb] at h; cases h
            · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
              simp only [z, Bool.false_eq_true, ite_false] at h
              unfold Fmir.jump at h
              cases ht : arms[no]? with
              | none => simp only [ht, Option.bind_none] at h; cases h
              | some b =>
                simp only [ht, Option.bind_some] at h
                cases hb : Smir.bindArgs b.params na next with
                | none => simp only [hb] at h; cases h
                | some bound => simp only [hb] at h; cases h
          | _ => simp only [rd] at h; cases h
      | select sel targets fallback sargs =>
        simp only [tr] at h
        cases rd : next.env[sel]? with
        | none => simp only [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            simp only [rd] at h
            simp only [Fmir.jump] at h
            cases ht : arms[targets[c.toNat]?.getD fallback]? with
            | none => simp only [ht, Option.bind_none] at h; cases h
            | some b =>
              simp only [ht, Option.bind_some] at h
              cases hb : Smir.bindArgs b.params sargs next with
              | none => simp only [hb] at h; cases h
              | some bound => simp only [hb] at h; cases h
          | _ => simp only [rd] at h; cases h
      | selectChecked sel targets sargs =>
        simp only [tr] at h
        cases rd : next.env[sel]? with
        | none => simp only [rd] at h; cases h
        | some v =>
          cases v with
          | i32 c =>
            simp only [rd] at h
            cases hk : targets[c.toNat]?.getD (.error .undefinedElem) with
            | error t => simp only [hk] at h; cases h
            | ok tg =>
              simp only [hk] at h
              simp only [Fmir.jump] at h
              cases ht : arms[tg]? with
              | none => simp only [ht, Option.bind_none] at h; cases h
              | some b =>
                simp only [ht, Option.bind_some] at h
                cases hb : Smir.bindArgs b.params sargs next with
                | none => simp only [hb] at h; cases h
                | some bound => simp only [hb] at h; cases h
          | _ => simp only [rd] at h; cases h
      | ret vids =>
        simp only [tr] at h
        injection h with hv hm
        exact ⟨a, next, vids, rfl, tr, hr, hv.symm, hm.symm⟩

/-- A callee reach that stops on a `ret` arm reaches the spliced landing arm one
step later, with the caller's destinations bound. -/
public theorem spliceReaches_ret (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) {n : Nat} {pc : BlockId} {st : St}
    {bid : BlockId} {callee : St}
    (r : Reaches p.arms n pc st bid callee)
    (initSize : st.env.size = p.nVals)
    (vals : List Value) (mem : ByteArray)
    (hret : Fmir.step p.arms bid callee = .ret vals mem)
    (dstsRoom : dsts.all (· < before.size) = true) (unique : dsts.Nodup)
    (arity : dsts.length = types.length)
    (typed : vals.map Value.ty = types)
    (bound : St) (hbind : Smir.bindDsts ⟨before, mem⟩ dsts vals = some bound) :
    ∃ next : St,
      Reaches (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (n + 1) (1 + pc) (Revold.Theorems.Relocate.embed before after st)
        (p.arms.size + 1) (Revold.Theorems.Relocate.embed bound.env after next) := by
  obtain ⟨a, next, vids, ha, tr, hr, hv, hm⟩ := step_ret_inv p.arms bid callee vals mem hret
  have hb : bid < p.arms.size := (Array.getElem?_eq_some_iff.mp ha).1
  have found : p.arms[bid]? = some p.arms[bid] := Array.getElem?_eq_getElem hb
  have aeq : p.arms[bid] = a := by rw [found] at ha; injection ha
  subst aeq
  have roomSize : callee.env.size = p.nVals := by
    have h := reaches_env_size p.arms r
    rw [h]; exact initSize
  have fits : Smir.Relocate.fits callee.env.size p.arms[bid].ops = true := by
    rw [roomSize]; exact good.ops bid p.arms[bid] found
  have rc := returnCase before after p eargs dsts types cont results good bid callee next
    p.arms[bid] found fits hr roomSize vids tr dstsRoom unique arity
  have htyped' : (vids.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types := by
    rw [← hv]; exact typed
  have hbindN : Smir.bindDsts ⟨before, next.mem⟩ dsts
      (vids.map (fun id => next.env[id]?.getD (.i32 0))) = some bound := by
    rw [← hm, ← hv]; exact hbind
  have stepEq : Fmir.step
      (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
      (1 + bid) (Revold.Theorems.Relocate.embed before after callee) =
      .next (p.arms.size + 1) (Revold.Theorems.Relocate.embed bound.env after next) := by
    rw [rc]
    simp only [htyped', hbindN, ite_true]
  refine ⟨next, ?_⟩
  exact reaches_snoc (spliceReaches before after p eargs dsts types cont results good r initSize)
    stepEq



end Revold.Theorems.SpliceReach
