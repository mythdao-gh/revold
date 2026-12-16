/-
Revold L1: Shared Module IR (SMIR).

A typed SSA module IR modeled on Volar IR's shape: functions are block CFGs
with *block parameters* (not phis), calls are terminators with an explicit
continuation block, and memory/globals are first-class storage ops. Loops
are CFG back edges carrying a static trip bound (validation rejects
unbounded back edges); the specialized array operations (`map`/`zip`/`fold`/
`generate`) arrive with the SMIR extension pass after the base translation
is proven.

This module is a compartment: it imports nothing from `Revold.Wasm` — the
L0→L1 translation lives in `Revold.Smir.FromWasm` and maps between the two
vocabularies.

Reference: PLAN.md §2.2 (IR ladder), spec/smir.md (this layer's SPEC).
-/
module

set_option autoImplicit false

namespace Revold.Smir

/-! ## Identifiers -/

/-- SSA value identifier. A function's values are `0 ..< nVals`. -/
public abbrev ValId := Nat
/-- Block identifier: index into `Func.blocks`. -/
public abbrev BlockId := Nat
/-- Function identifier: index into `Module.funcs`. -/
public abbrev FuncId := Nat
/-- Type-section identifier: index into `Module.types`. -/
public abbrev TypeId := Nat

/-! ## Types -/

/-- SMIR value types. No floats, no SIMD — same L0 scope, by construction. -/
public inductive Ty where
  | i32
  | i64
  | funcref
  | externref
deriving DecidableEq, Repr, Inhabited

/-- Function signature. -/
public structure FuncType where
  params : List Ty
  results : List Ty
deriving DecidableEq, Repr, Inhabited

/-! ## Instructions -/

/-- Integer binary operations. Trapping variants (`div`/`rem`) carry an
explicit `check` flag: `true` is the WASM semantics (trap on divisor zero
and, for signed division, the `INT_MIN / -1` overflow); `false` is the
wrapping hardware semantics kept for circuits. -/
public inductive BinOp where
  | add
  | sub
  | mul
  | divS (check : Bool)
  | divU (check : Bool)
  | remS (check : Bool)
  | remU (check : Bool)
  | and
  | or
  | xor
  | shl
  | shrS
  | shrU
deriving DecidableEq, Repr

/-- Pure SSA instruction: computes `dst` from existing values. `dst` is
fresh per block (SSA discipline is a validation property). -/
public inductive Instr where
  /-- push a 32-bit constant -/
  | const32 (v : UInt32) (dst : ValId)
  /-- push a 64-bit constant -/
  | const64 (v : UInt64) (dst : ValId)
  /-- i32 binary operation -/
  | bin (op : BinOp) (x y : ValId) (dst : ValId)
  /-- i64 binary operation -/
  | bin64 (op : BinOp) (x y : ValId) (dst : ValId)
  /-- i32 equality with zero -/
  | eqz (x : ValId) (dst : ValId)
  /-- i64 equality with zero; the result is i32 -/
  | eqz64 (x : ValId) (dst : ValId)
  /-- load a little-endian `u32` at effective address `addr + offset`;
  traps on out-of-bounds -/
  | load (offset : Nat) (addr : ValId) (dst : ValId)
  /-- store a little-endian `u32` at effective address `addr + offset`;
  traps on out-of-bounds -/
  | store (offset : Nat) (addr : ValId) (src : ValId)
deriving Repr

/-! ## Control flow -/

/-- Block terminator. -/
public inductive Terminator where
  /-- jump to a block, passing its parameters -/
  | jmp (target : BlockId) (args : List ValId)
  /-- conditional branch: `target` if the condition is nonzero, else fall
  through to `elseT` -/
  | brIf (cond : ValId) (target : BlockId) (args : List ValId)
    (elseT : BlockId) (elseArgs : List ValId)
  /-- multi-way branch on the scrutinee's value: `targets[value]` when in
  range, else `default` -/
  | switch (scrutinee : ValId) (targets : Array BlockId) (default : BlockId)
    (args : List ValId)
  /-- direct call: bind results to `dsts`, continue at `cont` -/
  | call (f : FuncId) (fnArgs : List ValId) (dsts : List ValId)
    (cont : BlockId) (contArgs : List ValId)
  /-- indirect call through the table: `fn` holds the function index (the
    table lookup itself is inlined by the L0→L1 translation); the expected
    type is `expectedType` (validation proved the check redundant) -/
  | callIndirect (expectedType : TypeId) (fn : ValId) (fnArgs : List ValId)
    (dsts : List ValId) (cont : BlockId) (contArgs : List ValId)
  /-- return from the function -/
  | ret (vals : List ValId)
deriving Repr, Inhabited

/-! ## Structure -/

/-- A block: typed parameters, straight-line instructions, one terminator.
Parameter count must equal the arity of every jump into the block
(validation). -/
public structure Block where
  params : List Ty
  body : Array Instr
  term : Terminator
deriving Repr, Inhabited

/-- A function: signature, SSA namespace size (`nVals`), entry block, block
array, and static loop bounds. `loopBounds` maps each loop-header block id
(a target of a back edge) to its maximum trip count; validation rejects
back edges whose header has no bound. -/
public structure Func where
  signature : FuncType
  nVals : Nat
  entry : BlockId
  blocks : Array Block
  loopBounds : List (BlockId × Nat)
deriving Repr, Inhabited

/-- A global's (constant) value: integers only at this stage. -/
public inductive SmirValue where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | funcref (f : Option Nat)
  | externref (e : Option Nat)
deriving Repr

/-- A static global: value plus mutability. -/
public structure Global where
  value : SmirValue
  mutable : Bool
deriving Repr

/-- The static module: type section, functions, a single linear memory
(v1), and globals. -/
public structure Module where
  types : Array FuncType
  funcs : Array Func
  memoryPages : Nat
  globals : Array Global
deriving Repr

end Revold.Smir
