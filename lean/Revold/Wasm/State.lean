/-
Revold L0: runtime state structures for the instruction subset.

The operand stack is a `List Value`; locals an `Array Value`; the current
memory contents ride in `St` (a v1 module has a single memory). Trap reasons
mirror the core spec's trapping situations. The evaluator lives in
`Exec.lean`; termination there is guaranteed by a fuel parameter.
-/
module

public import Revold.Wasm.Instr
public import Revold.Wasm.Module
public import Revold.Wasm.Values

set_option autoImplicit false

namespace Revold.Wasm

/-- Trap reasons, mirroring the core spec's trapping situations. -/
public inductive Trap where
  | divByZero
  | intOverflow
  | unreachable
  | outOfBounds
  | undefinedElem
  | indirectCallTypeMismatch
  | callStackExhausted
deriving DecidableEq, Repr

/-- Interpreter state threaded through a sequence: locals, operand stack,
and current memory contents. -/
public structure St where
  locals : Array Value
  stack : List Value
  mem : ByteArray
deriving Inhabited

deriving instance Repr for ByteArray, Revold.Wasm.St

/-- Evaluation outcome of an instruction sequence. -/
public inductive Res where
  | ok (st : St)
  | trap (t : Trap)
  | timeout
  /-- branch to the `k`-th enclosing label, carrying the interpreter state -/
  | br (k : Nat) (st : St)
  /-- return from the current function, carrying the interpreter state -/
  | ret (st : St)
deriving Repr

/-- Runtime function and type indices plus nullable table slots. A table
slot contains a function index, which need not equal the slot index. -/
public structure ModuleInst where
  funcs : Array Func
  globals : Array Value
  types : Array FuncType := #[]
  tables : Array (Array (Option Nat)) := #[]
deriving Inhabited

end Revold.Wasm
