module

public import Revold.Theorems.Func

set_option autoImplicit false

namespace Revold.Theorems.SmirFuel

open Revold.Smir

private def Extends (a b : Res) : Prop := a = .timeout ∨ a = b

private theorem execCall_extends (blocks : Array Block) (funcs : Array Func)
    (st : St) (fid : FuncId) (args dsts : List ValId) (cont : BlockId) (contArgs : List ValId)
    (run more : Array Block → BlockId → St → Res)
    (h : ∀ bs bid s, Extends (run bs bid s) (more bs bid s)) :
    Extends (execCall blocks funcs st fid args dsts cont contArgs run)
      (execCall blocks funcs st fid args dsts cont contArgs more) := by
  unfold execCall
  cases hf : funcs[fid]? <;> cases ha : callArgs st args <;> dsimp only
  all_goals try exact Or.inr rfl
  rename_i callee vals
  by_cases valid : vals.size ≤ callee.nVals ∧ vals.toList.map Value.ty = callee.signature.params
  · rw [ite_eq_left valid, ite_eq_left valid]
    rcases h callee.blocks callee.entry (mkFrame callee vals st.mem) with timeout | same
    · rw [timeout]
      exact Or.inl rfl
    · rw [← same]
      cases run callee.blocks callee.entry (mkFrame callee vals st.mem) with
      | ret results mem =>
        dsimp only
        by_cases good : results.map Value.ty = callee.signature.results
        · rw [ite_eq_left good, ite_eq_left good]
          cases bindDsts {st with mem := mem} dsts results with
          | none => exact Or.inr rfl
          | some bound =>
            dsimp only
            cases bindParams blocks cont contArgs bound with
            | none => exact Or.inr rfl
            | some next => exact h blocks cont next
        · simp only [good]
          exact Or.inr rfl
      | _ => exact Or.inr rfl
  · simp only [valid]
    exact Or.inr rfl

private theorem term_extends (blocks : Array Block) (funcs : Array Func) (f : Nat)
    (ih : ∀ bs bid s, Extends (execBlock bs funcs f bid s) (execBlock bs funcs (f+1) bid s))
    (term : Terminator) (st : St) :
    Extends (execTerm blocks funcs (f+1) term st) (execTerm blocks funcs (f+1+1) term st) := by
  have jump (dst : BlockId) (args : List ValId) :
      Extends (match bindParams blocks dst args st with
        | none => .trap .unreachable | some s => execBlock blocks funcs f dst s)
        (match bindParams blocks dst args st with
        | none => .trap .unreachable | some s => execBlock blocks funcs (f+1) dst s) := by
    cases bindParams blocks dst args st with
    | none => exact Or.inr rfl
    | some s => exact ih blocks dst s
  unfold execTerm
  cases term <;> dsimp only
  case jmp dst args => exact jump dst args
  case ret => exact Or.inr rfl
  case call fid args dsts cont contArgs =>
    exact execCall_extends blocks funcs st fid args dsts cont contArgs _ _ ih
  case brIf cond yes ya no na =>
    cases st.env[cond]? with
    | none => exact Or.inr rfl
    | some v =>
      cases v with
      | i32 c => by_cases z : (c != 0) = true <;> simp only [z, ite_true] <;>
          first | exact jump yes ya | exact jump no na
      | _ => exact Or.inr rfl
  case switch id targets fallback args =>
    cases st.env[id]? with
    | none => exact Or.inr rfl
    | some v =>
      cases v with
      | i32 c =>
        dsimp only
        exact jump (match targets[c.toNat]? with | some b => b | none => fallback) args
      | _ => exact Or.inr rfl
  case callIndirect expected table selector args dsts cont contArgs =>
    cases st.env[selector]? with
    | none => exact Or.inr rfl
    | some v =>
      cases v with
      | i32 slot =>
        dsimp only
        cases table[slot.toNat]? with
        | none => exact Or.inr rfl
        | some elem =>
          cases elem with
          | none => exact Or.inr rfl
          | some fid =>
            dsimp only
            cases funcs[fid]? with
            | none => exact Or.inr rfl
            | some callee =>
              dsimp only
              by_cases sig : callee.signature = expected
              · simp only [sig, ite_true]
                exact execCall_extends blocks funcs st fid args dsts cont contArgs _ _ ih
              · simp only [sig]
                exact Or.inr rfl
      | _ => exact Or.inr rfl

private theorem exec_succ_extends (funcs : Array Func) (fuel : Nat) :
    (∀ bs bid s, Extends (execBlock bs funcs fuel bid s) (execBlock bs funcs (fuel+1) bid s)) ∧
    (∀ bs term s, Extends (execTerm bs funcs fuel term s) (execTerm bs funcs (fuel+1) term s)) := by
  induction fuel with
  | zero =>
    exact ⟨fun bs bid s => Or.inl (Cfg.execBlock_zero_timeout bs funcs bid s),
      fun bs term s => Or.inl (Cfg.execTerm_zero_timeout bs funcs term s)⟩
  | succ f ih =>
    refine ⟨?_, fun bs term s => term_extends bs funcs f ih.1 term s⟩
    intro bs bid s
    cases found : bs[bid]? with
    | none => unfold execBlock; rw [found]; exact Or.inr rfl
    | some blk =>
      rw [Cfg.execBlock_unfold bs funcs bid s blk found f,
        Cfg.execBlock_unfold bs funcs bid s blk found (f+1)]
      cases StraightLine.execFrom s blk.body.toList with
      | error => exact Or.inr rfl
      | ok next => exact ih.2 bs blk.term next

/-- Once a block run finishes, increasing fuel preserves its exact outcome,
including trap kind or return values and final memory. Calls are included. -/
public theorem execBlock_of_le (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) {fuel larger : Nat} {res : Res}
    (le : fuel ≤ larger) (ran : execBlock blocks funcs fuel bid st = res)
    (finished : res ≠ .timeout) : execBlock blocks funcs larger bid st = res := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction extra with
  | zero => exact ran
  | succ k ih =>
    have step := (exec_succ_extends funcs (fuel+k)).1 blocks bid st
    change execBlock blocks funcs (fuel+k) bid st = .timeout ∨
      execBlock blocks funcs (fuel+k) bid st = execBlock blocks funcs (fuel+k+1) bid st at step
    rw [ih] at step
    exact (step.resolve_left finished).symm

public theorem execFunc_of_le (funcs : Array Func) (fid : FuncId) (args : List Value) (mem : ByteArray)
    {fuel larger : Nat} {res : Res} (le : fuel ≤ larger)
    (ran : execFunc funcs fid fuel args mem = res) (finished : res ≠ .timeout) :
    execFunc funcs fid larger args mem = res := by
  cases found : funcs[fid]? with
  | none => simpa only [execFunc, found] using ran
  | some f =>
    rw [Func.execFunc_entry _ _ _ _ _ _ found] at ran ⊢
    exact execBlock_of_le _ _ _ _ le ran finished

end Revold.Theorems.SmirFuel
