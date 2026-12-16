/-
Revold L1: the SMIR evaluator.

Fuel-driven execution of the block CFG. Termination is guaranteed by the
fuel; the Spec predicate (Smir/Spec.lean) relates executions to the loop
bounds that validation established.

v1 simplifications (documented for the SMIR design review):
- `call` binds the callee's results and continues at the continuation
  block; no operand-stack sharing across frames.
- `callIndirect` takes the function index directly in `fn` (the table
  lookup is inlined by the L0→L1 translation); the type check is a
  validation property, not an execution check.
- `br`/`brIf`/`switch` carry whole parameter lists, not stack slices.
- Unchecked division by zero yields 0 (wrapping hardware semantics).
-/
module

public import Revold.Smir.Types

set_option autoImplicit false

namespace Revold.Smir

/-! ## Runtime values -/

/-- Runtime value: integers in their natural unsigned container. -/
public inductive Value where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | funcref (f : Option Nat)
  | externref (e : Option Nat)
deriving DecidableEq, Repr, Inhabited

deriving instance Repr for ByteArray

/-- The static type of a runtime value. -/
public def Value.ty : Value → Ty
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .funcref _ => .funcref
  | .externref _ => .externref

/-- Trap reasons (SMIR's own vocabulary; the translation maps L0 traps
into these). -/
public inductive Trap where
  | divByZero
  | intOverflow
  | outOfBounds
  | undefinedElem
  | unreachable
deriving DecidableEq, Repr

/-- Result of a pure instruction step. -/
public inductive Res1 where
  | val (v : Value)
  | trap (t : Trap)
deriving Repr

/-! ## Machine state -/

/-- Machine state: the SSA environment (values `0 ..< env.size`) and the
current memory contents. -/
public structure St where
  env : Array Value
  mem : ByteArray
deriving Inhabited, Repr

/-- Evaluation outcome of a (sub)execution. `ret` carries the returning
function's result values for the caller's continuation to bind. -/
public inductive Res where
  | ok (st : St)
  | trap (t : Trap)
  | timeout
  | ret (vals : List Value)
deriving Repr

/-! ## Instruction semantics -/

/-- Arithmetic (floor) shift right over 64-bit two's-complement bits:
`shr_s` by `k` equals the floor of division by `2^k`. Sign-fills only when
the input's top bit is set (a positive value shifted right must stay
positive). -/
@[expose] public def shrS64 (a : UInt64) (b : UInt64) : UInt64 :=
  let k := (b.toNat % 64)
  if k == 0 then a
  else
    let logical := a >>> (UInt64.ofNat k)
    -- sign-fill: OR the mask in only when the top bit of `a` is set
    let mask := if a.toNat ≥ 0x8000000000000000 then
                  (0xFFFFFFFFFFFFFFFF : UInt64) <<< (UInt64.ofNat (64 - k))
                else 0
    logical ||| mask

/-- Evaluate a binary operation. `check`-flagged trapping variants use
the L0 trapping conventions (divisor zero; signed `INT_MIN / -1`). -/
@[expose] public def evalBin (op : BinOp) (x y : Value) : Res1 :=
  match x, y with
  | .i32 a, .i32 b =>
    match op with
    | .add => .val (.i32 (a + b))
    | .sub => .val (.i32 (a - b))
    | .mul => .val (.i32 (a * b))
    | .divS true =>
      if b == 0 then .trap .divByZero
      else if a == 0x80000000 && b == 0xFFFFFFFF then .trap .intOverflow
      else .val (.i32 ((a.toInt32 / b.toInt32).toUInt32))
    | .divU true => if b == 0 then .trap .divByZero else .val (.i32 (a / b))
    | .remS true => if b == 0 then .trap .divByZero else .val (.i32 ((a.toInt32 % b.toInt32).toUInt32))
    | .remU true => if b == 0 then .trap .divByZero else .val (.i32 (a % b))
    | .divS false => .val (.i32 (if b == 0 then 0 else (a.toInt32 / b.toInt32).toUInt32))
    | .divU false => .val (.i32 (if b == 0 then 0 else a / b))
    | .remS false => .val (.i32 (if b == 0 then 0 else (a.toInt32 % b.toInt32).toUInt32))
    | .remU false => .val (.i32 (if b == 0 then 0 else a % b))
    | .and => .val (.i32 (a &&& b))
    | .or => .val (.i32 (a ||| b))
    | .xor => .val (.i32 (a ^^^ b))
    | .shl => .val (.i32 (a <<< (b % 32)))
    | .shrU => .val (.i32 (a >>> (b % 32)))
    | .shrS => .val (.i32 ((a.toInt32 >>> (b % 32).toInt32).toUInt32))
  | .i64 a, .i64 b =>
    match op with
    | .add => .val (.i64 (a + b))
    | .sub => .val (.i64 (a - b))
    | .mul => .val (.i64 (a * b))
    | .divS true =>
      if b == 0 then .trap .divByZero
      else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then .trap .intOverflow
      else .val (.i64 ((a.toInt64 / b.toInt64).toUInt64))
    | .divU true => if b == 0 then .trap .divByZero else .val (.i64 (a / b))
    | .remS true => if b == 0 then .trap .divByZero else .val (.i64 ((a.toInt64 % b.toInt64).toUInt64))
    | .remU true => if b == 0 then .trap .divByZero else .val (.i64 (a % b))
    | .divS false => .val (.i64 (if b == 0 then 0 else (a.toInt64 / b.toInt64).toUInt64))
    | .divU false => .val (.i64 (if b == 0 then 0 else a / b))
    | .remS false => .val (.i64 (if b == 0 then 0 else (a.toInt64 % b.toInt64).toUInt64))
    | .remU false => .val (.i64 (if b == 0 then 0 else a % b))
    | .and => .val (.i64 (a &&& b))
    | .or => .val (.i64 (a ||| b))
    | .xor => .val (.i64 (a ^^^ b))
    | .shl => .val (.i64 (a <<< (b % 64)))
    | .shrU => .val (.i64 (a >>> (b % 64)))
    | .shrS => .val (.i64 (shrS64 a (b % 64)))
  | _, _ => .trap .unreachable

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

/-- Execute one pure instruction: binds `dst` in the environment, or traps. -/
@[expose] public def stepInstr (st : St) (instr : Instr) : Except Trap St :=
  match instr with
  | .const32 v dst => .ok { st with env := st.env.set! dst (.i32 v) }
  | .const64 v dst => .ok { st with env := st.env.set! dst (.i64 v) }
  | .bin op x y dst =>
    match st.env[x]?, st.env[y]? with
    | some (.i32 a), some (.i32 b) =>
      match evalBin op (.i32 a) (.i32 b) with
      | .val v => .ok { st with env := st.env.set! dst v }
      | .trap t => .error t
    | _, _ => .error .unreachable
  | .bin64 op x y dst =>
    match st.env[x]?, st.env[y]? with
    | some (.i64 a), some (.i64 b) =>
      match evalBin op (.i64 a) (.i64 b) with
      | .val v => .ok { st with env := st.env.set! dst v }
      | .trap t => .error t
    | _, _ => .error .unreachable
  | .eqz x dst =>
    match st.env[x]? with
    | some (.i32 v) => .ok { st with env := st.env.set! dst (.i32 (if v == 0 then 1 else 0)) }
    | _ => .error .unreachable
  | .eqz64 x dst =>
    match st.env[x]? with
    | some (.i64 v) => .ok { st with env := st.env.set! dst (.i32 (if v == 0 then 1 else 0)) }
    | _ => .error .unreachable
  | .load offset addr dst =>
    match st.env[addr]? with
    | some (.i32 a) =>
      let ea := a.toNat + offset
      if ea + 4 ≤ st.mem.size then
        .ok { st with env := st.env.set! dst (.i32 (readU32Le st.mem ea)) }
      else .error .outOfBounds
    | _ => .error .unreachable
  | .store offset addr src =>
    match st.env[addr]?, st.env[src]? with
    | some (.i32 a), some (.i32 v) =>
      let ea := a.toNat + offset
      if ea + 4 ≤ st.mem.size then
        .ok { st with mem := writeU32Le st.mem ea v }
      else .error .outOfBounds
    | _, _ => .error .unreachable

/-- Run a straight-line instruction array from index `i`. -/
@[expose] public def runInstrsFrom (st : St) (instrs : Array Instr) (i : Nat) : Except Trap St :=
  if i ≥ instrs.size then .ok st
  else
    match instrs[i]? with
    | none => .ok st
    | some instr =>
      match stepInstr st instr with
      | .ok st' => runInstrsFrom st' instrs (i + 1)
      | .error t => .error t

end Revold.Smir
