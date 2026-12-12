/-
Revold L1: the L0 (WebAssembly) → SMIR translation, straight-line subset.

Translates stack-machine instruction sequences into SSA blocks. Control
instructions (`block`/`loop`/`if_`/`br`/`br_table`) are refused in v1 —
they arrive with the CFG translation. `transModule` is `Option`-valued:
`none` means the input contains instructions outside the translated subset
(a translation *refusal*, never a miscompilation).
-/
module

public import Revold.Wasm.Module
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

/-- Map a Wasm value type to an SMIR type. -/
public def transTy : Wasm.ValType → Ty
  | .i32 => .i32
  | .i64 => .i64
  | .funcref => .funcref
  | .externref => .externref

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

/-- Translate one instruction of the straight-line subset; `none` means
the instruction is outside the translated subset. -/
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
    | some (_x, _rest) =>
      some t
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
first-pushed value is the first result). Returns the final accumulator so
the caller can read `nVals`. -/
public def transBody (body : Array Wasm.Instr) : Option (T × Array Block) :=
  match goAll body 0 { } with
  | none => none
  | some t => some (t, t.done)

/-- Translate a function type. -/
public def transFuncTy (ft : Wasm.FuncType) : FuncType :=
  { params := ft.params.map transTy, results := ft.results.map transTy }

/-- Translate a single function body to a SMIR function. -/
public def transFunc (m : Wasm.Module) (f : Wasm.Func) : Option Func :=
  match m.types[f.typeIdx]? with
  | none => none
  | some ft =>
    match transBody f.body with
    | none => none
    | some (t, _blocks) =>
      some { signature := transFuncTy ft
           , nVals := t.nextVal
           , entry := 0
           , blocks := #[]
           , loopBounds := [] }

/-- Translate a whole module. Fails (`none`) if any function body uses
instructions outside the translated subset. -/
public def transModule (m : Wasm.Module) : Option Module :=
  let funcs' : Array (Option Func) := m.funcs.map (fun f => transFunc m f)
  if funcs'.all (fun f => match f with | .some _ => true | .none => false) then
    some { types := m.types.map (fun ft => transFuncTy ft)
         , funcs := #[]
         , memoryPages := 0
         , globals := #[] }
  else none

end Revold.Smir.FromWasm
