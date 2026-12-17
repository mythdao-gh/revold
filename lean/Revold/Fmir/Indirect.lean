module

public import Revold.Fmir.Run

set_option autoImplicit false

namespace Revold.Fmir.Indirect

open Revold.Smir (BlockId Func FuncId FuncType Trap ValId)

/-- Resolve one immutable slot at compile time. A null slot and an absent
function have the same trap; a signature mismatch has its own trap. -/
@[expose] public def resolveSlot (funcs : Array Func) (expected : FuncType) :
    Option FuncId → Except Trap FuncId
  | none => .error .undefinedElem
  | some fid =>
    match funcs[fid]? with
    | none => .error .undefinedElem
    | some fn =>
      if fn.signature = expected then .ok fid else .error .indirectCallTypeMismatch

private theorem resolveIndirect_eq (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (slot : Nat) :
    Smir.resolveIndirect funcs expected table slot =
      resolveSlot funcs expected (table[slot]?.getD none) := by
  unfold Smir.resolveIndirect
  cases h : table[slot]? with
  | none => rfl
  | some target =>
    cases target with
    | none => rfl
    | some fid =>
      change (do
        let some fn := funcs[fid]? | throw .undefinedElem
        if fn.signature = expected then return fid else throw .indirectCallTypeMismatch) =
          resolveSlot funcs expected (some fid)
      simp only [resolveSlot]
      cases funcs[fid]? <;> rfl

/-- The runtime needs only the selector, not the function or type table.
A failed slot is data in the dispatch table, not an edge with arguments. -/
@[expose] public def targets (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (entry : FuncId → BlockId) : Array (Except Trap BlockId) :=
  table.map fun slot => (resolveSlot funcs expected slot).map entry

@[expose] public def lower (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (selector : ValId) (args : List ValId)
    (entry : FuncId → BlockId) : Transfer :=
  .selectChecked selector (targets funcs expected table entry) args

/-- Every unsigned selector recovers the original dispatch result. -/
public theorem lower_select (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (entry : FuncId → BlockId) (slot : Nat) :
    (targets funcs expected table entry)[slot]?.getD (.error .undefinedElem) =
      (Smir.resolveIndirect funcs expected table slot).map entry := by
  unfold targets
  rw [Array.getElem?_map, resolveIndirect_eq]
  cases table[slot]? <;> rfl

/-- At the actual dispatcher, a failed slot stops before any argument read
or destination lookup. A successful slot performs the selected edge. -/
public theorem step_lower (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (entry : FuncId → BlockId) (selector : ValId)
    (args : List ValId) (arms : Array Arm) (pc : BlockId) (arm : Arm) (st after : Smir.St)
    (found : arms[pc]? = some arm) (body : Smir.runInstrsFrom st arm.ops 0 = .ok after)
    (transfer : arm.transfer = lower funcs expected table selector args entry) :
    step arms pc st =
      match after.env[selector]? with
      | some (.i32 c) =>
        match Smir.resolveIndirect funcs expected table c.toNat with
        | .ok fid => jump arms (entry fid) args after
        | .error t => .trap t
      | _ => .trap .unreachable := by
  simp only [step, found]
  rw [body]
  rw [transfer]
  simp only [lower]
  cases after.env[selector]? with
  | none => rfl
  | some v =>
    cases v with
    | i32 c =>
      change (match (targets funcs expected table entry)[c.toNat]?.getD (.error .undefinedElem) with
        | .ok dst => jump arms dst args after
        | .error t => .trap t) = _
      rw [lower_select]
      dsimp only
      cases Smir.resolveIndirect funcs expected table c.toNat <;> rfl
    | _ => rfl

end Revold.Fmir.Indirect
