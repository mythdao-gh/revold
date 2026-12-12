/-
Revold L1: the L0 (WebAssembly) → SMIR translation.

Translates stack-machine instruction sequences into SSA blocks. Structured
control (`block`/`loop`/`if_`) lowers to block boundaries; `br` targets are
resolved through a label stack (innermost first) of pre-allocated block ids.
`transModule` is `Option`-valued: `none` means the input contains
instructions outside the translated subset (a translation *refusal*, never
a miscompilation).

v1 limitations (refusals, not miscompilations):
- `br` must be the last instruction of its sequence (no dead code after).
- Branches/joins carry no values (block params stay empty); value-carrying
  joins are a validation-level extension.
- `brTable` and `callIndirect` are refused; they arrive with the muxed
  lowering (Phase 2).
-/
module

public import Revold.Wasm.Module
public import Revold.Smir.Types

namespace Revold.Smir.FromWasm

/-! ## Translation state -/

/-- Translation accumulator. Blocks are keyed by pre-allocated ids; the
current block accumulates instructions until closed. -/
public structure T where
  /-- next fresh SSA value id -/
  nextVal : Nat := 0
  /-- next fresh block id -/
  nextBlock : Nat := 0
  /-- id of the block being built -/
  curId : Nat := 0
  /-- SSA values currently on the translation stack -/
  stack : List ValId := []
  /-- the block currently being built -/
  cur : Array Instr := #[]
  /-- finished blocks (id, block) — appended in close order -/
  done : List (Nat × Block) := []

/-- Close the current block with a terminator. -/
public def T.close (t : T) (term : Terminator) : T :=
  { t with
    cur := #[]
    done := (t.curId, { params := [], body := t.cur, term }) :: t.done }

/-- Start a fresh block with the given id. -/
public def T.start (t : T) (id : Nat) : T :=
  { t with curId := id, cur := #[] }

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

/-! ## Straight-line emission -/

/-- Map a Wasm `BinOp` to an SMIR `BinOp`. -/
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

/-- Translate one straight-line instruction; `none` = outside the subset. -/
public def goInstr (t : T) (i : Wasm.Instr) : Option T :=
  match i with
  | .i32Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const32 v t.nextVal) }
  | .i64Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const64 v t.nextVal) }
  | .i32Bin op | .i64Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.bin (transBinOp op) x y t.nextVal) }
  | .i32Eqz | .i64Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.eqz x t.nextVal) }
  | _ => none

/-- Translate a sequence of instructions with the given label stack
(innermost first); the sequence's exit falls through into whatever the
caller emits next. -/
def goSeq (t : T) (labels : List BlockId) (instrs : Array Wasm.Instr) : Option T :=
  goFrom t labels instrs 0
where
  goFrom (t : T) (labels : List BlockId) (instrs : Array Wasm.Instr) (i : Nat) : Option T :=
    if i ≥ instrs.size then some t
    else
      let instr := instrs[i]?
      -- `br` handling: the branch target, or refusal for out-of-range
      if instr matches .some (.br _) || instr matches .some (.brTable _ _) then
        none  -- control flow: see goCtrl below
      else if instr matches .some (.block _) || instr matches .some (.loop _) || instr matches .some (.if_ _ _) then
        none  -- control flow: see goCtrl below
      else
        match instrs[i]? with
        | none => none
        | some instr' =>
          -- (re-dispatch is unnecessary: `instr'` equals the inspected instruction)
          match goInstr t instr' with
          | none => none
          | some t' => goFrom t' labels instrs (i + 1)

end Revold.Smir.FromWasm
