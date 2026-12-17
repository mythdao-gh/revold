module

public import Revold.Theorems.Func

set_option autoImplicit false

namespace Revold.Theorems.TargetFuel

open Revold.Smir
open Revold.Theorems.StraightLine (execFrom)

/-- One call-free block visit either takes an edge or finishes. `none` in
`visit` denotes a terminator outside this fragment, not a runtime trap. -/
public inductive Visit where
  | next (bid : BlockId) (st : St)
  | ret (vals : List Value) (mem : ByteArray)
  | trap (t : Trap)

@[expose] public def jump (blocks : Array Block) (dst : BlockId) (args : List ValId) (st : St) : Visit :=
  match bindParams blocks dst args st with
  | some next => .next dst next
  | none => .trap .unreachable

@[expose] public def visit (blocks : Array Block) (bid : BlockId) (st : St) : Option Visit :=
  match blocks[bid]? with
  | none => some (.trap .unreachable)
  | some blk =>
    match execFrom st blk.body.toList with
    | .error t => some (.trap t)
    | .ok st' =>
      match blk.term with
      | .jmp dst args => some (jump blocks dst args st')
      | .brIf cond yes ya no na =>
        match st'.env[cond]? with
        | some (.i32 c) => some (if c != 0 then jump blocks yes ya st' else jump blocks no na st')
        | _ => some (.trap .unreachable)
      | .switch selector targets fallback args =>
        match st'.env[selector]? with
        | some (.i32 c) => some (jump blocks (targets[c.toNat]?.getD fallback) args st')
        | _ => some (.trap .unreachable)
      | .ret vals => some (.ret (vals.map fun v => st'.env[v]?.getD (.i32 0)) st'.mem)
      | _ => none

@[expose] public def Visit.resume (v : Visit) (blocks : Array Block) (funcs : Array Func)
    (fuel : Nat) : Res :=
  match v with
  | .next bid st => execBlock blocks funcs fuel bid st
  | .ret vals mem => .ret vals mem
  | .trap t => .trap t

/-- Each call-free visit can be replayed by the actual executor with two
units of budget and an arbitrary budget for its successor. -/
public theorem visit_exec (blocks : Array Block) (funcs : Array Func) (bid : BlockId)
    (st : St) (v : Visit) (fuel : Nat) (h : visit blocks bid st = some v) :
    execBlock blocks funcs (fuel + 2) bid st = v.resume blocks funcs fuel := by
  unfold visit at h
  split at h
  · rename_i missing
    cases h
    unfold execBlock
    rw [missing]
    rfl
  · rename_i blk found
    rw [Cfg.execBlock_unfold _ _ _ _ _ found (fuel + 1)]
    cases hb : execFrom st blk.body.toList with
    | error t =>
      rw [hb] at h
      cases h
      rfl
    | ok st' =>
      rw [hb] at h
      change execTerm blocks funcs (fuel + 1) blk.term st' = _
      cases ht : blk.term with
      | ret vals =>
        rw [ht] at h
        cases h
        exact Cfg.execTerm_ret_nil _ _ _ _ fuel
      | jmp dst args =>
        rw [ht] at h
        cases h
        unfold jump execTerm
        dsimp only
        cases bindParams blocks dst args st' <;> rfl
      | brIf cond yes ya no na =>
        rw [ht] at h
        unfold execTerm
        dsimp only at h ⊢
        cases he : st'.env[cond]? with
        | none => rw [he] at h; cases h; rfl
        | some w =>
          rw [he] at h
          cases w with
          | i32 c =>
            cases h
            by_cases hz : (c != 0) = true
            · simp only [hz, ite_true, jump]
              cases bindParams blocks yes ya st' <;> rfl
            · simp only [hz, jump]
              cases bindParams blocks no na st' <;> rfl
          | _ => cases h; rfl
      | switch selector targets fallback args =>
        rw [ht] at h
        unfold execTerm
        dsimp only at h ⊢
        cases he : st'.env[selector]? with
        | none => rw [he] at h; cases h; rfl
        | some w =>
          rw [he] at h
          cases w with
          | i32 c =>
            cases h
            unfold jump
            dsimp only
            cases bindParams blocks (targets[c.toNat]?.getD fallback) args st' <;> rfl
          | _ => cases h; rfl
      | _ => rw [ht] at h; contradiction

/-- Count actual visits, including repeated visits to the same block. -/
public inductive Trace (blocks : Array Block) : BlockId → St → Nat → Res → Prop where
  | ret {bid : BlockId} {st : St} {vals : List Value} {mem : ByteArray} :
      visit blocks bid st = some (.ret vals mem) → Trace blocks bid st 1 (.ret vals mem)
  | trap {bid : BlockId} {st : St} {t : Trap} :
      visit blocks bid st = some (.trap t) → Trace blocks bid st 1 (.trap t)
  | next {bid dst : BlockId} {st st' : St} {visits : Nat} {res : Res} :
      visit blocks bid st = some (.next dst st') → Trace blocks dst st' visits res →
      Trace blocks bid st (visits + 1) res

public theorem Trace.notTimeout {blocks : Array Block} {bid : BlockId} {st : St}
    {n : Nat} {r : Res} (h : Trace blocks bid st n r) : r ≠ .timeout := by
  induction h with
  | ret | trap => intro eq; cases eq
  | next _ _ ih => exact ih

public theorem Trace.exec {blocks : Array Block} {bid : BlockId} {st : St}
    {n : Nat} {r : Res} (h : Trace blocks bid st n r) (funcs : Array Func)
    (fuel : Nat) (budget : 2 * n ≤ fuel) : execBlock blocks funcs fuel bid st = r := by
  induction h generalizing fuel with
  | ret h | trap h =>
    obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra + 2 := ⟨fuel - 2, by omega⟩
    exact visit_exec _ _ _ _ _ _ h
  | next h _ ih =>
    obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra + 2 := ⟨fuel - 2, by omega⟩
    rw [visit_exec _ _ _ _ _ _ h, Visit.resume]
    exact ih extra (by omega)

/-- A verifier may discharge this interface with a potential over an
invariant on block entries. Unsupported calls are ruled out on reachable
states, and every reachable edge drops the potential. -/
public structure Ranked (blocks : Array Block) (inv : BlockId → St → Prop)
    (rank : BlockId → St → Nat) : Prop where
  step : ∀ bid st, inv bid st → ∃ v, visit blocks bid st = some v
  edge : ∀ bid st dst next, inv bid st → visit blocks bid st = some (.next dst next) →
    inv dst next ∧ rank dst next < rank bid st

/-- A decreasing potential bounds the count before running the interpreter.
This is an interface for a validator, not a check of loop-bound metadata. -/
public theorem Ranked.trace {blocks : Array Block} {inv : BlockId → St → Prop}
    {rank : BlockId → St → Nat} (h : Ranked blocks inv rank) (bid : BlockId) (st : St)
    (hinv : inv bid st) : ∃ n r, n ≤ rank bid st + 1 ∧ Trace blocks bid st n r := by
  generalize eq : rank bid st = k
  induction k using Nat.strongRecOn generalizing bid st with
  | ind k ih =>
    obtain ⟨v, hv⟩ := h.step bid st hinv
    cases v with
    | ret => exact ⟨1, _, Nat.le_add_left 1 k, .ret hv⟩
    | trap => exact ⟨1, _, Nat.le_add_left 1 k, .trap hv⟩
    | next dst next =>
      obtain ⟨hinv', lt⟩ := h.edge bid st dst next hinv hv
      obtain ⟨n, r, le, hn⟩ := ih (rank dst next) (eq ▸ lt) dst next hinv' rfl
      exact ⟨n+1, r, by omega, .next hv hn⟩

public theorem Ranked.execFunc {f : Func} {inv : BlockId → St → Prop}
    {rank : BlockId → St → Nat} (h : Ranked f.blocks inv rank) (funcs : Array Func)
    (fid : FuncId) (hf : funcs[fid]? = some f) (args : List Value) (mem : ByteArray)
    (initial : inv f.entry ⟨Func.entryEnv f args, mem⟩) (fuel : Nat)
    (budget : 2 * (rank f.entry ⟨Func.entryEnv f args, mem⟩ + 1) ≤ fuel) :
    execFunc funcs fid fuel args mem ≠ .timeout := by
  rw [Func.execFunc_entry _ _ _ _ _ _ hf]
  obtain ⟨n, r, le, tr⟩ := h.trace _ _ initial
  rw [tr.exec funcs fuel (by omega)]
  exact tr.notTimeout

end Revold.Theorems.TargetFuel
