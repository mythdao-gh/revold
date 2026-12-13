/-
Revold L0: the evaluator.

Big-step, fuel-driven execution of instruction sequences. The fuel is an
artifact of the interpreter (guaranteeing termination of `evalSeq` as a Lean
function); real program termination is a property of validated programs.

v1 simplifications (documented for the SMIR design review):
- `call` shares the operand stack between caller and callee and restores the
  caller's locals afterwards; per-frame locals with parameter passing arrive
  with the SMIR layer, where the calling convention is fixed once.
- `callIndirect` pops the table index and dispatches directly; the type check
  is a validation property (proved at validation), not an execution check.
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
def i64ShrS (a b : UInt64) : UInt64 :=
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

/-- Evaluate a binary operation. Traps (via `none`) on division by zero or
the signed-division overflow `INT_MIN / -1`. -/
def evalBin (op : BinOp) (a b : Value) : Option Value :=
  match a, b with
  | .i32 a, .i32 b =>
    match op with
    | .add => some (.i32 (a + b))
    | .sub => some (.i32 (a - b))
    | .mul => some (.i32 (a * b))
    | .divS => Wasm.i32DivS a b |>.map (fun v => .i32 v)
    | .divU => Wasm.i32DivU a b |>.map (fun v => .i32 v)
    | .remS => Wasm.i32RemS a b |>.map (fun v => .i32 v)
    | .remU => Wasm.i32RemU a b |>.map (fun v => .i32 v)
    | .and => some (.i32 (a &&& b))
    | .or => some (.i32 (a ||| b))
    | .xor => some (.i32 (a ^^^ b))
    | .shl => some (.i32 (a <<< (b % 32)))
    | .shrU => some (.i32 (a >>> (b % 32)))
    | .shrS => -- arithmetic shift: sign-extend to 64 bits, shift, truncate
      some (.i32 (a.toInt32.toInt64.toUInt64 >>> (b % 32).toUInt64 |>.toUInt32))
  | .i64 a, .i64 b =>
    match op with
    | .add => some (.i64 (a + b))
    | .sub => some (.i64 (a - b))
    | .mul => some (.i64 (a * b))
    | .divS => Wasm.i64DivS a b |>.map (fun v => .i64 v)
    | .divU => Wasm.i64DivU a b |>.map (fun v => .i64 v)
    | .remS => Wasm.i64RemS a b |>.map (fun v => .i64 v)
    | .remU => Wasm.i64RemU a b |>.map (fun v => .i64 v)
    | .and => some (.i64 (a &&& b))
    | .or => some (.i64 (a ||| b))
    | .xor => some (.i64 (a ^^^ b))
    | .shl => some (.i64 (a <<< (b % 64)))
    | .shrU => some (.i64 (a >>> (b % 64)))
    | .shrS => -- arithmetic shift via wrapping negate-and-add is not needed:
               -- i64 shr_s on UInt64 bits equals a logical shift of the
               -- two's-complement bits only for the low bits; the v1
               -- evaluator computes it as a signed division by 2^k with
               -- floor rounding, per the core spec's arithmetic shift.
      some (.i64 (i64ShrS a (b % 64)))
  | _, _ => none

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

/-- Evaluate an instruction sequence. `fuel` bounds the number of evaluation
steps; exhaustion mid-sequence yields `.timeout`. -/
public def evalSeq : Nat → List Instr → ModuleInst → St → Res
  | _, [], _, st => .ok st
  | 0, _, _, _ => .timeout
  | fuel+1, .i32Const v :: rest, mi, st =>
      evalSeq fuel rest mi { st with stack := .i32 v :: st.stack }
  | fuel+1, .i64Const v :: rest, mi, st =>
      evalSeq fuel rest mi { st with stack := .i64 v :: st.stack }
  | fuel+1, .i32Bin op :: rest, mi, st =>
      match st.stack with
      | b :: a :: tl =>
        match evalBin op a b with
        | some r => evalSeq fuel rest mi { st with stack := r :: tl }
        | none => .trap .intOverflow
      | _ => .trap .unreachable
  | fuel+1, .i64Bin op :: rest, mi, st =>
      match st.stack with
      | b :: a :: tl =>
        match evalBin op a b with
        | some r => evalSeq fuel rest mi { st with stack := r :: tl }
        | none => .trap .intOverflow
      | _ => .trap .unreachable
  | fuel+1, .i32Eqz :: rest, mi, st =>
      match st.stack with
      | .i32 v :: tl => evalSeq fuel rest mi { st with stack := .i32 (if v == 0 then 1 else 0) :: tl }
      | _ => .trap .unreachable
  | fuel+1, .i64Eqz :: rest, mi, st =>
      match st.stack with
      | .i64 v :: tl => evalSeq fuel rest mi { st with stack := .i32 (if v == 0 then 1 else 0) :: tl }
      | _ => .trap .unreachable
  | fuel+1, .block body :: rest, mi, st =>
      match evalSeq fuel body.toList mi st with
      | .ok st' => evalSeq fuel rest mi st'
      | .br 0 st' => evalSeq fuel rest mi st'
      | .br (k+1) st' => .br k st'
      | r => r
  | fuel+1, .loop body :: rest, mi, st =>
      match evalSeq fuel body.toList mi st with
      | .ok st' => evalSeq fuel rest mi st'
      | .br 0 st' => evalSeq (fuel - 1) body.toList mi st'
      | .br (k+1) st' => .br k st'
      | r => r
  | fuel+1, .if_ tbody ebody :: rest, mi, st =>
      match st.stack with
      | .i32 c :: tl =>
        match evalSeq fuel (if c == 0 then ebody.toList else tbody.toList) mi { st with stack := tl } with
        | .ok st' => evalSeq fuel rest mi st'
        | .br 0 st' => evalSeq fuel rest mi st'
        | .br (k+1) st' => .br k st'
        | r => r
      | _ => .trap .unreachable
  | _+1, .br k :: _, _, st => .br k st
  | _+1, .brTable targets default :: _, _, st =>
      match st.stack with
      | .i32 c :: _ =>
        .br (match targets[c.toNat]? with | some t => t | none => default) st
      | _ => .trap .unreachable
  | _+1, .return_ :: _, _, st => .ret st
  | fuel+1, .call f :: rest, mi, st =>
      match mi.funcs[f]? with
      | none => .trap .undefinedElem
      | some fn =>
        match evalSeq fuel fn.body.toList mi st with
        | .ok st' => evalSeq fuel rest mi { st' with locals := st.locals }
        | r => r
  | fuel+1, .callIndirect _typeIdx _tableIdx :: rest, mi, st =>
      match st.stack with
      | .i32 f :: tl =>
        match mi.funcs[f.toNat]? with
        | none => .trap .undefinedElem
        | some fn =>
          match evalSeq fuel fn.body.toList mi { st with stack := tl } with
          | .ok st' => evalSeq fuel rest mi { st' with locals := st.locals }
          | r => r
      | _ => .trap .unreachable
  | fuel+1, .i32Load offset :: rest, mi, st =>
      match st.stack with
      | .i32 a :: tl =>
        let ea := a.toNat + offset
        if ea + 4 ≤ st.mem.size then
          evalSeq fuel rest mi { st with stack := .i32 (readU32Le st.mem ea) :: tl }
        else .trap .outOfBounds
      | _ => .trap .unreachable
  | fuel+1, .i32Store offset :: rest, mi, st =>
      match st.stack with
      | v :: .i32 a :: tl =>
        let val : UInt32 :=
          match v with
          | .i32 x => x
          | .i64 x => x.toUInt32
          | _ => 0
        let ea := a.toNat + offset
        if ea + 4 ≤ st.mem.size then
          evalSeq fuel rest mi { st with stack := tl, mem := writeU32Le st.mem ea val }
        else .trap .outOfBounds
      | _ => .trap .unreachable

/-- An empty sequence finishes immediately, even with zero fuel. -/
public theorem evalSeq_nil (fuel : Nat) (mi : ModuleInst) (st : St) :
    evalSeq fuel [] mi st = .ok st := by
  rw [evalSeq]

/-- Entering an empty block resumes the suffix with the same state. -/
public theorem evalSeq_empty_block (fuel : Nat) (rest : List Instr) (mi : ModuleInst)
    (st : St) : evalSeq (fuel + 1) (.block #[] :: rest) mi st = evalSeq fuel rest mi st := by
  rw [evalSeq]
  simp only [evalSeq_nil]

end Revold.Wasm
