/-
Revold L0: the static module AST, before validation.

A module is self-contained in v1: no imports/exports, matching
spec/wasm-subset.md. Runtime instances (`ModuleInst`) live in State.lean;
instantiation converts the static module into a runtime instance.
-/
module

public import Revold.Wasm.Values
public import Revold.Wasm.Instr

set_option autoImplicit false

namespace Revold.Wasm

/-- Function types: argument and result lists. -/
public structure FuncType where
  params : List ValType
  results : List ValType
deriving DecidableEq, Repr, Inhabited

/-- Memory limits: minimum and optional maximum, in 64 KiB pages. -/
public structure Limits where
  min : Nat
  max : Option Nat
deriving DecidableEq, Repr, Inhabited

/-- A table of function references, for `call_indirect`. -/
public structure TableType where
  limits : Limits
  elemType : ValType  -- `funcref` in v1; typechecked at validation
deriving DecidableEq, Repr, Inhabited

/-- A data segment copied into linear memory during instantiation. -/
public structure DataSegment where
  offset : UInt32
  bytes : Array UInt8
  active : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- An element segment copied into a function-reference table during
instantiation. `tableIdx` selects the destination table. -/
public structure ElemSegment where
  tableIdx : Nat
  offset : UInt32
  funcs : Array Nat
  active : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- A static function: type index plus structured body. -/
public structure Func where
  typeIdx : Nat
  body : Array Instr
deriving Repr, Inhabited

/-- A static global: value plus mutability. -/
public structure Global where
  value : Value
  mutable : Bool
deriving Repr, Inhabited

/-- The static module: sections as arrays; a v1 module has exactly one
memory. -/
public structure Module where
  types : Array FuncType
  funcs : Array Func
  tables : Array TableType
  elems : Array ElemSegment
  memory : Limits
  globals : Array Global
  data : Array DataSegment := #[]
deriving Repr

/-- Check a declared signature without assuming that the module was validated. -/
@[expose] public def Module.hasSignature (m : Module) (fid : Nat) (expected : FuncType) : Bool :=
  match m.funcs[fid]?.bind (fun f => m.types[f.typeIdx]?) with
  | some sig => decide (sig = expected)
  | none => false

end Revold.Wasm
