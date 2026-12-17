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
  initialMemory : ByteArray := default
deriving Inhabited

/-- Materialize the immutable function tables represented by the current AST.
Allocate null slots, then apply active element segments in source order. -/
@[expose] public def Module.tableSnapshot (m : Module) : Option (Array (Array (Option Nat))) := do
  let initial ← m.tables.mapM fun table =>
    let min := table.limits.min
    if table.elemType = .funcref ∧ min < 2^32 ∧
        (∀ upper ∈ table.limits.max, min ≤ upper ∧ upper < 2^32) then
      some (Array.replicate min none)
    else none
  m.elems.foldlM (init := initial) fun tables seg => do
    let table ← tables[seg.tableIdx]?
    let offset := seg.offset.toNat
    if seg.active ∧ offset + seg.funcs.size ≤ table.size ∧
        seg.funcs.all (fun fid => fid < m.funcs.size) then
      let updated := seg.funcs.zipIdx.foldl
        (fun acc (fid, i) => acc.set! (offset + i) (some fid)) table
      some (tables.set! seg.tableIdx updated)
    else none

/-- Allocate one zero-filled memory and copy its active data segments in
source order. The current AST does not model passive segments. -/
@[expose] public def Module.memorySnapshot (m : Module) : Option ByteArray := do
  let pages := m.memory.min
  if pages > 65536 ∨ (∃ upper ∈ m.memory.max, pages > upper ∨ upper > 65536) then none else
    m.data.foldlM (init := ByteArray.mk (Array.replicate (pages * 65536) 0)) fun mem seg =>
      let offset := seg.offset.toNat
      if seg.active ∧ offset + seg.bytes.size ≤ mem.size then
        some ((ByteArray.mk seg.bytes).copySlice 0 mem offset seg.bytes.size)
      else none

/-- Initialize the store for the represented AST subset. This does not run a
start function or validate function bodies. -/
@[expose] public def Module.instantiate (m : Module) : Option ModuleInst := do
  if !m.funcs.all (fun fn => fn.typeIdx < m.types.size) then none else
    let tables ← m.tableSnapshot
    let initialMemory ← m.memorySnapshot
    some { funcs := m.funcs, types := m.types, globals := m.globals.map Global.value, tables, initialMemory }

public theorem Module.instantiate_indices {m : Module} {mi : ModuleInst}
    (h : m.instantiate = some mi) : mi.funcs = m.funcs ∧ mi.types = m.types ∧
      m.tableSnapshot = some mi.tables ∧ m.memorySnapshot = some mi.initialMemory := by
  unfold Module.instantiate at h
  split at h
  · contradiction
  · cases ht : m.tableSnapshot with
    | none => simp [ht] at h
    | some tables =>
      cases hm : m.memorySnapshot with
      | none => simp [ht, hm] at h
      | some mem =>
        simp [ht, hm] at h
        cases h
        exact ⟨rfl, rfl, rfl, rfl⟩

end Revold.Wasm
