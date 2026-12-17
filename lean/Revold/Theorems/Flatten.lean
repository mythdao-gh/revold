module

public import Revold.Fmir.FromSmir
public import Revold.Theorems.TargetFuel

set_option autoImplicit false

namespace Revold.Theorems.Flatten

open Revold.Smir (Block BlockId Func FuncId St Res Value ValId)
open Revold.Fmir (Arm Program Step)
open Revold.Fmir.FromSmir (arm callFree lower transfer)
open Revold.Theorems.TargetFuel (Visit visit)

private def asVisit : Step → Visit
  | .next dst st => .next dst st
  | .ret vals mem => .ret vals mem
  | .trap t => .trap t

private theorem jump_agrees (blocks : Array Block) (dst : BlockId)
    (args : List ValId) (st : St) :
    asVisit (Fmir.jump (blocks.map arm) dst args st) = TargetFuel.jump blocks dst args st := by
  simp only [Fmir.jump, TargetFuel.jump, Array.getElem?_map, Smir.bindParams]
  cases h : blocks[dst]? with
  | none => rfl
  | some blk =>
    change asVisit (match Smir.bindArgs blk.params args st with
      | some next => .next dst next
      | none => .trap .unreachable) = (match Smir.bindArgs blk.params args st with
      | some next => .next dst next
      | none => .trap .unreachable)
    cases Smir.bindArgs blk.params args st <;> rfl

private theorem step_agrees (blocks : Array Block) (pc : BlockId) (st : St)
    (checked : blocks.all (fun blk => callFree blk.term) = true) :
    visit blocks pc st = some (asVisit (Fmir.step (blocks.map arm) pc st)) := by
  unfold visit Fmir.step
  rw [Array.getElem?_map]
  cases found : blocks[pc]? with
  | none => rfl
  | some blk =>
    obtain ⟨inside, pick⟩ := Array.getElem_of_getElem? found
    have free := Array.all_iff_forall.mp checked pc inside ⟨Nat.zero_le _, inside⟩
    rw [pick] at free
    simp only [Option.map_some, arm]
    rw [Cfg.runInstrsFrom_zero]
    cases body : StraightLine.execFrom st blk.body.toList with
    | error t => rfl
    | ok next =>
      cases ht : blk.term with
      | jmp dst args =>
        simpa only [transfer, Option.some.injEq] using (jump_agrees blocks dst args next).symm
      | brIf cond yes ya no na =>
        simp only [transfer]
        cases next.env[cond]? with
        | none => rfl
        | some value =>
          cases value with
          | i32 c =>
            by_cases zero : (c != 0) = true
            · simp only [zero, ite_true, jump_agrees]
            · have z : (c != 0) = false := Bool.eq_false_iff.mpr zero
              simp only [z, Bool.false_eq_true, ite_false, jump_agrees]
          | _ => rfl
      | switch sel targets fallback args =>
        simp only [transfer]
        cases next.env[sel]? with
        | none => rfl
        | some value =>
          cases value with
          | i32 c =>
            simpa only [Option.some.injEq] using
              (jump_agrees blocks (targets[c.toNat]?.getD fallback) args next).symm
          | _ => rfl
      | ret vals => rfl
      | call _ _ _ _ _ | callIndirect _ _ _ _ _ _ _ =>
        rw [ht] at free
        contradiction

private theorem run_agrees (blocks : Array Block) (funcs : Array Func)
    (checked : blocks.all (fun blk => callFree blk.term) = true)
    (ticks : Nat) (pc : BlockId) (st : St) :
    Fmir.run (blocks.map arm) ticks pc st = Smir.execBlock blocks funcs (2 * ticks) pc st := by
  induction ticks generalizing pc st with
  | zero => exact (Cfg.execBlock_zero_timeout _ _ _ _).symm
  | succ ticks ih =>
    have h := step_agrees blocks pc st checked
    have run := TargetFuel.visit_exec blocks funcs pc st _ (2 * ticks) h
    rw [Nat.mul_succ, run, Fmir.run]
    cases Fmir.step (blocks.map arm) pc st with
    | next dst next => exact ih dst next
    | ret | trap => rfl

/-- Lowering preserves the exact result at two SMIR fuel units per FMIR tick.
This covers loops as well as straight-line paths but does not certify a
termination budget. In particular, timeout is not a translated trap. -/
public theorem lower_exec (f : Func) (p : Program) (lowered : lower f = some p)
    (funcs : Array Func) (fid : FuncId) (found : funcs[fid]? = some f)
    (ticks : Nat) (args : List Value) (mem : ByteArray) :
    Fmir.exec p ticks args mem = Smir.execFunc funcs fid (2 * ticks) args mem := by
  unfold lower at lowered
  split at lowered
  · next checked =>
    cases lowered
    rw [Func.execFunc_entry _ _ _ _ _ _ found]
    exact run_agrees f.blocks funcs checked ticks f.entry ⟨Func.entryEnv f args, mem⟩
  · contradiction

end Revold.Theorems.Flatten
