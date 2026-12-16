/-
Revold L0: the WebAssembly instruction subset.

Scope (spec/wasm-subset.md): integer numeric ops, locals, structured control
(block/loop/if with br/br_if/br_table/return), direct and indirect calls.
No floats, no SIMD.
-/
module

set_option autoImplicit false

namespace Revold.Wasm

/-- Binary integer operations, shared by i32 and i64. -/
public inductive BinOp where
  | add | sub | mul
  | divS | divU | remS | remU
  | and | or | xor
  | shl | shrS | shrU
deriving DecidableEq, Repr

/-- Comparison operations, shared by i32 and i64. Result is an i32 0/1. -/
public inductive CmpOp where
  | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
deriving DecidableEq, Repr

public inductive Instr where
  /-- push a constant -/
  | i32Const (v : UInt32)
  | i64Const (v : UInt64)
  /-- binary numeric operations -/
  | i32Bin (op : BinOp)
  | i64Bin (op : BinOp)
  | i32Eqz
  | i64Eqz
  /-- structured control: `block`/`loop` bodies are instruction sequences;
  a label index refers to the enclosing construct -/
  | block (body : Array Instr)
  | loop (body : Array Instr)
  | if_ (thenBody : Array Instr) (elseBody : Array Instr)
  | br (label : Nat)
  | brTable (targets : Array Nat) (default : Nat)
  | return_
  /-- calls: direct, and indirect through a table with a type check -/
  | call (f : Nat)
  | callIndirect (typeIdx : Nat) (tableIdx : Nat)
  /-- memory: little-endian 4-byte load/store with a static offset -/
  | i32Load (offset : Nat)
  | i32Store (offset : Nat)
deriving Repr

-- Note: `Instr` is self-recursive (block/loop bodies), and this Lean
-- version's `DecidableEq` deriving declines nested recursion; instruction
-- equality is not needed for the evaluator.

/-- Instructions executed by the straight-line evaluator. -/
@[expose] public def Instr.linear : Instr → Bool
  | .i32Const _ | .i64Const _ | .i32Bin _ | .i64Bin _ | .i32Eqz | .i64Eqz
  | .i32Load _ | .i32Store _ => true
  | _ => false

end Revold.Wasm
