/-
Revold L0: the evaluator.

Big-step, fuel-driven execution of instruction sequences. The fuel is an
artifact of the interpreter (guaranteeing termination of `evalSeq` as a Lean
function); real program termination is a property of validated programs.

v1 simplifications (documented for the SMIR design review):
- Calls bind parameters to callee locals and start with an empty callee
  operand stack. Return restores the caller frame and keeps the new memory.
- `callIndirect` pops a selector, resolves a nullable table slot, and compares
  the callee signature with the declared expected signature.
- `brTable` selects on the popped index's value without bounds wraparound.
- `br`/`brTable`/`return_` carry the whole interpreter state, not a payload
  slice; label arities are a validation property.
-/
module

public import Revold.Wasm.State
public import Revold.Wasm.Values

set_option autoImplicit false

namespace Revold.Wasm

/-! ## Binary operation semantics -/

/-- Arithmetic (floor) shift right for 64-bit values stored as `UInt64`:
for the two's-complement interpretation, `shr_s` by `k` equals the floor of
division by `2^k`. Sign-fills only when the input's top bit is set. -/
@[expose] public def i64ShrS (a b : UInt64) : UInt64 :=
  -- arithmetic shift right over two's-complement bits: sign-fill the
  -- shifted-out high bits (same construction as the SMIR evaluator's
  -- `shrS64`, kept textually parallel for correspondence)
  let k := (b.toNat % 64)
  if k == 0 then a
  else
    let logical := a >>> (UInt64.ofNat k)
    let mask := if a.toNat ≥ 0x8000000000000000 then
                  (0xFFFFFFFFFFFFFFFF : UInt64) <<< (UInt64.ofNat (64 - k))
                else 0
    logical ||| mask

/-- Evaluate a binary operation, preserving the distinction between a zero
divisor, signed-division overflow, and invalid operand types. -/
@[expose] public def evalBin (op : BinOp) (a b : Value) : Except Trap Value :=
  match a, b with
  | .i32 a, .i32 b =>
    match op with
    | .add => .ok (.i32 (a + b))
    | .sub => .ok (.i32 (a - b))
    | .mul => .ok (.i32 (a * b))
    | .divS =>
      if b == 0 then .error .divByZero
      else if a == 0x80000000 && b == 0xFFFFFFFF then .error .intOverflow
      else .ok (.i32 ((a.toInt32 / b.toInt32).toUInt32))
    | .divU => if b == 0 then .error .divByZero else .ok (.i32 (a / b))
    | .remS => if b == 0 then .error .divByZero else .ok (.i32 ((a.toInt32 % b.toInt32).toUInt32))
    | .remU => if b == 0 then .error .divByZero else .ok (.i32 (a % b))
    | .and => .ok (.i32 (a &&& b))
    | .or => .ok (.i32 (a ||| b))
    | .xor => .ok (.i32 (a ^^^ b))
    | .shl => .ok (.i32 (a <<< (b % 32)))
    | .shrU => .ok (.i32 (a >>> (b % 32)))
    | .shrS => .ok (.i32 ((a.toInt32 >>> (b % 32).toInt32).toUInt32))
  | .i64 a, .i64 b =>
    match op with
    | .add => .ok (.i64 (a + b))
    | .sub => .ok (.i64 (a - b))
    | .mul => .ok (.i64 (a * b))
    | .divS =>
      if b == 0 then .error .divByZero
      else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then .error .intOverflow
      else .ok (.i64 ((a.toInt64 / b.toInt64).toUInt64))
    | .divU => if b == 0 then .error .divByZero else .ok (.i64 (a / b))
    | .remS => if b == 0 then .error .divByZero else .ok (.i64 ((a.toInt64 % b.toInt64).toUInt64))
    | .remU => if b == 0 then .error .divByZero else .ok (.i64 (a % b))
    | .and => .ok (.i64 (a &&& b))
    | .or => .ok (.i64 (a ||| b))
    | .xor => .ok (.i64 (a ^^^ b))
    | .shl => .ok (.i64 (a <<< (b % 64)))
    | .shrU => .ok (.i64 (a >>> (b % 64)))
    | .shrS => .ok (.i64 (i64ShrS a (b % 64)))
  | _, _ => .error .unreachable

/-! ## Sequence evaluation -/

/-- Read a little-endian `u32` at absolute address `addr`. -/
@[expose] public def readU32Le (mem : ByteArray) (addr : Nat) : UInt32 :=
  let b0 := mem.get! addr
  let b1 := mem.get! (addr + 1)
  let b2 := mem.get! (addr + 2)
  let b3 := mem.get! (addr + 3)
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- Write a little-endian `u32` at absolute address `addr`. -/
@[expose] public def writeU32Le (mem : ByteArray) (addr : Nat) (v : UInt32) : ByteArray :=
  let d1 := mem.data.set! addr (v.toUInt8)
  let d2 := d1.set! (addr + 1) ((v >>> 8).toUInt8)
  let d3 := d2.set! (addr + 2) ((v >>> 16).toUInt8)
  let d4 := d3.set! (addr + 3) ((v >>> 24).toUInt8)
  { data := d4 }

/-- One straight-line instruction. Control instructions are handled by
`evalSeq`, not by this function. -/
@[expose] public def stepLinear (st : St) (instr : Instr) : Except Trap St :=
  match instr with
  | .i32Const v => .ok { st with stack := .i32 v :: st.stack }
  | .i64Const v => .ok { st with stack := .i64 v :: st.stack }
  | .i32Bin op =>
    match st.stack with
    | .i32 b :: .i32 a :: tl =>
      (evalBin op (.i32 a) (.i32 b)).map fun r => { st with stack := r :: tl }
    | _ => .error .unreachable
  | .i64Bin op =>
    match st.stack with
    | .i64 b :: .i64 a :: tl =>
      (evalBin op (.i64 a) (.i64 b)).map fun r => { st with stack := r :: tl }
    | _ => .error .unreachable
  | .i32Eqz =>
    match st.stack with
    | .i32 v :: tl => .ok { st with stack := .i32 (if v == 0 then 1 else 0) :: tl }
    | _ => .error .unreachable
  | .i64Eqz =>
    match st.stack with
    | .i64 v :: tl => .ok { st with stack := .i32 (if v == 0 then 1 else 0) :: tl }
    | _ => .error .unreachable
  | .i32Load offset =>
    match st.stack with
    | .i32 a :: tl =>
      let ea := a.toNat + offset
      if ea + 4 ≤ st.mem.size then
        .ok { st with stack := .i32 (readU32Le st.mem ea) :: tl }
      else .error .outOfBounds
    | _ => .error .unreachable
  | .i32Store offset =>
    match st.stack with
    | .i32 v :: .i32 a :: tl =>
      let ea := a.toNat + offset
      if ea + 4 ≤ st.mem.size then
        .ok { st with stack := tl, mem := writeU32Le st.mem ea v }
      else .error .outOfBounds
    | _ => .error .unreachable
  | _ => .error .unreachable

/-- Resolve a structured label; a branch past it loses one level. -/
@[expose] public def Res.onLabel (r : Res) (normal branch : St → Res) : Res :=
  match r with
  | .ok st => normal st
  | .br 0 st => branch st
  | .br (n+1) st => .br n st
  | .ret st => .ret st
  | .trap t => .trap t
  | .timeout => .timeout

/-- The function index must point to a function with a declared type. -/
@[expose] public def ModuleInst.resolveFunc (mi : ModuleInst) (fid : Nat) :
    Except Trap (Func × FuncType) := do
  let some fn := mi.funcs[fid]? | throw .undefinedElem
  let some ty := mi.types[fn.typeIdx]? | throw .unreachable
  return (fn, ty)

/-- Resolve a nullable table entry and compare signatures, not type indices. -/
@[expose] public def ModuleInst.resolveIndirect (mi : ModuleInst) (typeIdx tableIdx slot : Nat) :
    Except Trap (Func × FuncType) := do
  let some expected := mi.types[typeIdx]? | throw .unreachable
  let some table := mi.tables[tableIdx]? | throw .undefinedElem
  let some (some fid) := table[slot]? | throw .undefinedElem
  let (fn, actual) ← mi.resolveFunc fid
  if actual = expected then return (fn, actual) else throw .indirectCallTypeMismatch

/-- Pop arguments in stack order and bind them to callee locals in declaration
order. The callee starts with an empty operand stack and the caller's memory. -/
@[expose] public def prepareCall (ty : FuncType) (caller : St) : Option (St × List Value) :=
  let args := (caller.stack.take ty.params.length).reverse
  if args.map Value.typeOf = ty.params then
    some (⟨args.toArray, [], caller.mem⟩, caller.stack.drop ty.params.length)
  else none

/-- Function fallthrough, explicit return, and a branch to the implicit
function label all return the declared results to the caller. -/
@[expose] public def Res.onCall (r : Res) (ty : FuncType) (caller : St)
    (below : List Value) (next : St → Res) : Res :=
  match r with
  | .ok st | .ret st | .br 0 st =>
    let results := st.stack.take ty.results.length
    if results.reverse.map Value.typeOf = ty.results then
      next { caller with stack := results ++ below, mem := st.mem }
    else .trap .unreachable
  | .br (_ + 1) _ => .trap .unreachable
  | .trap t => .trap t
  | .timeout => .timeout

/-- Dispatch a resolved call with independent body and continuation evaluators.
Keeping these callbacks explicit makes fuel monotonicity compositional. -/
@[expose] public def invoke (callee : Except Trap (Func × FuncType)) (caller : St)
    (body : List Instr → St → Res) (next : St → Res) : Res :=
  match callee with
  | .error t => .trap t
  | .ok (fn, ty) =>
    match prepareCall ty caller with
    | none => .trap .unreachable
    | some (entry, below) => (body fn.body.toList entry).onCall ty caller below next

/-- Evaluate an instruction sequence. Exhaustion mid-sequence yields
`.timeout`. -/
@[expose] public def evalSeq : Nat → List Instr → ModuleInst → St → Res
  | _, [], _, st => .ok st
  | 0, _, _, _ => .timeout
  | fuel+1, .block body :: rest, mi, st =>
      (evalSeq fuel body.toList mi st).onLabel (evalSeq fuel rest mi) (evalSeq fuel rest mi)
  | fuel+1, .loop body :: rest, mi, st =>
      (evalSeq fuel body.toList mi st).onLabel (evalSeq fuel rest mi)
        (evalSeq fuel (.loop body :: rest) mi)
  | fuel+1, .if_ tbody ebody :: rest, mi, st =>
      match st.stack with
      | .i32 c :: tl =>
        (evalSeq fuel (if c == 0 then ebody.toList else tbody.toList) mi { st with stack := tl }).onLabel
          (evalSeq fuel rest mi) (evalSeq fuel rest mi)
      | _ => .trap .unreachable
  | _+1, .br k :: _, _, st => .br k st
  | _+1, .brTable targets default :: _, _, st =>
      match st.stack with
      | .i32 c :: tl =>
        .br (match targets[c.toNat]? with | some t => t | none => default) { st with stack := tl }
      | _ => .trap .unreachable
  | _+1, .return_ :: _, _, st => .ret st
  | fuel+1, .call f :: rest, mi, st =>
      invoke (mi.resolveFunc f) st (fun code => evalSeq fuel code mi) (evalSeq fuel rest mi)
  | fuel+1, .callIndirect typeIdx tableIdx :: rest, mi, st =>
      match st.stack with
      | .i32 slot :: tl =>
        invoke (mi.resolveIndirect typeIdx tableIdx slot.toNat) { st with stack := tl }
          (fun code => evalSeq fuel code mi) (evalSeq fuel rest mi)
      | _ => .trap .unreachable
  | fuel+1, instr :: rest, mi, st =>
      match stepLinear st instr with
      | .ok st' => evalSeq fuel rest mi st'
      | .error t => .trap t

/-- The sequence evaluator executes a linear head before resuming its suffix. -/
public theorem evalSeq_linear (i : Instr) (rest : List Instr) (mi : ModuleInst)
    (st : St) (fuel : Nat) (h : i.linear = true) :
    evalSeq (fuel + 1) (i :: rest) mi st =
      match stepLinear st i with
      | .ok st' => evalSeq fuel rest mi st'
      | .error t => .trap t := by
  cases i <;> simp only [Instr.linear, Bool.false_eq_true] at h <;> rw [evalSeq] <;> simp

/-- An empty sequence finishes immediately, even with zero fuel. -/
public theorem evalSeq_nil (fuel : Nat) (mi : ModuleInst) (st : St) :
    evalSeq fuel [] mi st = .ok st := by
  rw [evalSeq]

/-- Entering an empty block resumes the suffix with the same state. -/
public theorem evalSeq_empty_block (fuel : Nat) (rest : List Instr) (mi : ModuleInst)
    (st : St) : evalSeq (fuel + 1) (.block #[] :: rest) mi st = evalSeq fuel rest mi st := by
  rw [evalSeq]
  simp only [evalSeq_nil, Res.onLabel]

end Revold.Wasm
