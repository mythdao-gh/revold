/-
Revold L0: WebAssembly value types and trapping numeric semantics.

This is the *trusted* semantic core: everything downstream (SMIR, FMIR, the
Clean lowering) is proven against definitions here, so this file stays small,
total, and standard-library-only.

References: spec/wasm-subset.md (scope), WebAssembly core spec 2.0 §4.3
(numeric semantics: wrapping arithmetic, trapping division).
-/
module

public import Std.Data.HashMap

namespace Revold.Wasm

/-- Value types in revold's L0 scope. No `f32`/`f64`, no packed types. -/
public inductive ValType where
  | i32
  | i64
  | funcref
  | externref
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Runtime values. Integer values are stored in their natural unsigned
container (`UInt32`/`UInt64`); WASM signed interpretations (`div_s` etc.) cast
at the operation site, matching the core spec. -/
public inductive Value where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | funcref (f : Option Nat)
  | externref (e : Option Nat)
deriving DecidableEq, Repr, Inhabited

/-- The type of a value, for type-checking against `ValType`. -/
@[expose] public def Value.typeOf : Value → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .funcref _ => .funcref
  | .externref _ => .externref

/-- Trapping signed division over integers stored in unsigned containers:
converts to the signed interpretation, traps on divisor zero or on
`INT_MIN / -1` (whose result is not representable). `tdiv` is truncation
toward zero, exactly the WASM `div_s` convention. -/
public def Wasm.i32DivS (a b : UInt32) : Option UInt32 :=
  if b == 0 then none
  else if a == 0x80000000 && b == 0xFFFFFFFF then none
  else some ((a.toInt32 / b.toInt32).toUInt32)

/-- Trapping signed division over 64-bit integers (WASM `i64.div_s`). -/
public def Wasm.i64DivS (a b : UInt64) : Option UInt64 :=
  if b == 0 then none
  else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then none
  else some ((a.toInt64 / b.toInt64).toUInt64)

/-- Unsigned division: `none` on divisor zero. -/
public def Wasm.i32DivU (a b : UInt32) : Option UInt32 :=
  if b == 0 then none else some (a / b)

/-- Signed remainder: traps on divisor zero (`INT_MIN rem -1` is 0). -/
public def Wasm.i32RemS (a b : UInt32) : Option UInt32 :=
  if b == 0 then none else some ((a.toInt32 % b.toInt32).toUInt32)

/-- Unsigned remainder: `none` on divisor zero. -/
public def Wasm.i32RemU (a b : UInt32) : Option UInt32 :=
  if b == 0 then none else some (a % b)

/-- 64-bit unsigned division: `none` on divisor zero. -/
public def Wasm.i64DivU (a b : UInt64) : Option UInt64 :=
  if b == 0 then none else some (a / b)

/-- 64-bit signed remainder: traps on divisor zero. -/
public def Wasm.i64RemS (a b : UInt64) : Option UInt64 :=
  if b == 0 then none else some ((a.toInt64 % b.toInt64).toUInt64)

/-- 64-bit unsigned remainder: `none` on divisor zero. -/
public def Wasm.i64RemU (a b : UInt64) : Option UInt64 :=
  if b == 0 then none else some (a % b)

end Revold.Wasm
