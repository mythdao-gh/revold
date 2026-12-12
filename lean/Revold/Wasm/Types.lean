/-
L0 seed: WebAssembly value and reference types.

Per PLAN.md §3.1 (L0 scope): everything except floats and SIMD. Numeric types
are the integer forms only; reference types are present because `call_indirect`
(table dispatch) is in scope. Float types are deliberately absent — their
omission is type-level, so a float opcode cannot even typecheck downstream.
-/
module

namespace Revold.Wasm

/-- WebAssembly value types in revold's L0 scope. No `F32`/`F64`, no `V128`. -/
public inductive ValType where
  | i32
  | i64
  | funcref
  | externref
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Function types: argument and result lists. -/
public structure FuncType where
  params : List ValType
  results : List ValType
deriving DecidableEq, Repr, Inhabited

end Revold.Wasm

