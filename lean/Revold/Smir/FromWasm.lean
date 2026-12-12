/-
Revold L1: the L0 (WebAssembly) → SMIR translation, straight-line subset.

Translates stack-machine instruction sequences into SSA blocks. Control
instructions (`block`/`loop`/`if_`/`br`/`br_table`) are refused in v1 —
they arrive with the CFG translation. Every translate function is
`Option`-valued: `none` means the input contains instructions outside the
translated subset (a translation *refusal*, never a miscompilation).
-/
module

public import Revold.Wasm.Instr
public import Revold.Smir.Types

namespace Revold.Smir.FromWasm

/-- Translation accumulator: fresh-value counter, operand stack (ids of
pushed values, head = top), the block being emitted, and the blocks
finished so far. -/
public structure T where
  nextVal : Nat := 0
  stack : List ValId := []
  cur : Array Instr := #[]
  done : Array Block := #[]

/-- Allocate a fresh value id. -/
public def T.fresh (t : T) : ValId := t.nextVal

/-- Advance the counter after using `t.fresh`. -/
public def T.bump (t : T) : T := { t with nextVal := t.nextVal + 1 }

/-- Pop the top operand. -/
public def pop (stack : List ValId) : Option (ValId × List ValId) :=
  match stack with
  | v :: rest => some (v, rest)
  | [] => none

/-- Pop two operands; result is in push order `(first, second)`. -/
public def pop2 (stack : List ValId) : Option (ValId × ValId × List ValId) :=
  match pop stack with
  | none => none
  | some (y, rest) =>
    match pop rest with
    | none => none
    | some (x, rest') => some (x, y, rest')

/-- Map a Wasm `BinOp` to an SMIR `BinOp` (checked trapping semantics,
matching L0). -/
public def transBinOp (op : Wasm.BinOp) : BinOp :=
  match op with
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .divS => .divS true
  | .divU => .divU true
  | .remS => .remS true
  | .remU => .remU true
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .shl => .shl
  | .shrS => .shrS
  | .shrU => .shrU

/-- Translate one instruction of the straight-line subset; `none` =
outside the subset. -/
public def goInstr (t : T) (i : Wasm.Instr) : Option T :=
  match i with
  | .i32Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.fresh :: t.stack,
                  cur := t.cur.push (.const32 v t.fresh) }
  | .i64Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.fresh :: t.stack,
                  cur := t.cur.push (.const64 v t.fresh) }
  | .i32Bin op | .i64Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.fresh :: rest,
                    cur := t.cur.push (.bin (transBinOp op) x y t.fresh) }
  | .i32Eqz | .i64Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.fresh :: rest,
                    cur := t.cur.push (.eqz x t.fresh) }
  | .i32Load _offset =>
    -- load/store arrive with the memory-side translation pass
    none
  | _ => none

/-- Walk a body's instructions through `goInstr`. -/
public def goAll (body : Array Wasm.Instr) (i : Nat) (t : T) : Option T :=
  if i ≥ body.size then some t
  else
    match body[i]? with
    | none => none
    | some instr =>
      match goInstr t instr with
      | none => none
      | some t' => goAll body (i + 1) t'

/-- Translate a straight-line body: walk the instructions, then emit one
final block whose terminator returns the operand stack (bottom-up: the
first-pushed value is the first result). -/
public def transBody (body : Array Wasm.Instr) : Option (Array Block) :=
  match goAll body 0 ({ }) with
  | none => none
  | some t =>
    -- results: the operand stack read bottom-up
    let results := t.stack.reverse
    some (t.done.push { params := [], body := t.cur, term := .ret results })

end Revold.Smir.FromWasm
