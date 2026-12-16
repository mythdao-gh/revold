/-
Revold L1: the L0 (WebAssembly) → SMIR translation.

Translates stack-machine instruction sequences into SSA blocks. Structured
control (`block`/`loop`/`if_`) lowers to block boundaries and jumps; `br k`
targets are resolved through a label stack (innermost first): a `block`
label points at the after-block, a `loop` label at the loop header (the
back edge). Every translation function is `Option`-valued: `none` means a
translation *refusal*, never a miscompilation.

Termination: `goSeq` is fuel-bounded. Exceeding the fixed translation
budget is a refusal.

Refusals (documented, by design):
- `br`/`return_` must end their sequence (no dead code after).
- Block parameters stay empty. An explicit branch must reach its label
  with the label's original stack IDs. Multiple incoming edges must agree
  on the stack IDs; joins requiring distinct IDs are refused.
- `brTable`, `call`, `callIndirect`: refused here; they arrive with the
  muxed lowering (Phase 2).
- `loop` requires a static trip bound from `boundsSupply` (validation
  rejects unbounded back edges; the bound is an upper bound on iterations).
-/
module

public import Revold.Wasm.Module
public import Revold.Smir.Types

namespace Revold.Smir.FromWasm

/-! ## Translation state -/

/-- Translation accumulator. Blocks are keyed by pre-allocated ids. -/
public structure T where
  /-- next fresh SSA value id -/
  nextVal : Nat := 0
  /-- next fresh block id (the initial block already owns id 0) -/
  nextBlock : Nat := 1
  /-- id of the block being built -/
  curId : Nat := 0
  /-- SSA values currently on the translation stack -/
  stack : List ValId := []
  /-- the block currently being built -/
  cur : Array Instr := #[]
  /-- whether the current block has been terminated already -/
  closed : Bool := false
  /-- finished blocks (id, block) — in close order -/
  done : List (Nat × Block) := []
  /-- Targets of explicit `br` instructions emitted so far -/
  branchTargets : List BlockId := []
  /-- static trip bounds, popped one per `loop` encountered -/
  boundsSupply : List Nat := []
  /-- loop bounds collected so far (reversed) -/
  loopBoundsRev : List (BlockId × Nat) := []

instance : Inhabited T := ⟨{}⟩

/-- Close the current block with a terminator. -/
@[expose] public def T.close (t : T) (term : Terminator) : T :=
  { t with
    cur := #[]
    closed := true
    done := (t.curId, { params := [], body := t.cur, term }) :: t.done }

/-- Start building the block with the given id. -/
@[expose] public def T.start (t : T) (id : Nat) : T :=
  { t with curId := id, cur := #[], closed := false }

/-- Pop the top operand. -/
@[expose] public def pop (stack : List ValId) : Option (ValId × List ValId) :=
  match stack with
  | v :: rest => some (v, rest)
  | [] => none

/-- Pop two operands; result is in push order `(first, second)`. -/
@[expose] public def pop2 (stack : List ValId) : Option (ValId × ValId × List ValId) :=
  match pop stack with
  | none => none
  | some (y, rest) =>
    match pop rest with
    | none => none
    | some (x, rest') => some (x, y, rest')

/-! ## Straight-line emission -/

/-- Map a Wasm `BinOp` to an SMIR `BinOp`. -/
@[expose] public def transBinOp (op : Wasm.BinOp) : BinOp :=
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
@[expose] public def goInstr (t : T) (i : Wasm.Instr) : Option T :=
  match i with
  | .i32Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const32 v t.nextVal) }
  | .i64Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const64 v t.nextVal) }
  | .i32Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.bin (transBinOp op) x y t.nextVal) }
  | .i64Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.bin64 (transBinOp op) x y t.nextVal) }
  | .i32Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.eqz x t.nextVal) }
  | .i64Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.eqz64 x t.nextVal) }
  | .i32Load offset =>
    match pop t.stack with
    | none => none
    | some (addr, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.load offset addr t.nextVal) }
  | .i32Store offset =>
    match pop2 t.stack with
    | none => none
    | some (addr, v, rest) =>
      -- stores bind no value but still allocate the slot id for
      -- uniformity: every translated instruction bumps the counter by
      -- exactly one, keeping the fuel/size bookkeeping uniform. The
      -- operands are consumed: the stack continues from `rest`.
      some { t with nextVal := t.nextVal + 1, stack := rest,
                    cur := t.cur.push (.store offset addr v) }
  | _ => none

/-! ## Control flow -/

/-- Fuel budget for `goSeq`: the maximum number of instruction-tree nodes
visited per function. Exceeding it is a translation *refusal*, not a
miscompilation (real compilers have resource limits too). -/
public def wasmFuelBudget : Nat := 1048576

/-- Explicit `br` edges must preserve these stack IDs. -/
public structure Label where
  target : BlockId
  stack : List ValId

/-- Pick the continuation stack. With empty block parameters, two live
predecessors must have identical stack IDs. A closed arm contributes no
fallthrough edge. -/
def mergeStacks (left right : Option (List ValId)) (fallback : List ValId) :
    Option (List ValId) :=
  match left, right with
  | some xs, some ys => if xs == ys then some xs else none
  | some xs, none | none, some xs => some xs
  | none, none => some fallback

def fallthroughStack (t : T) : Option (List ValId) :=
  if t.closed then none else some t.stack

/-- Translate an instruction sequence.

`labels` is the label stack, innermost first. A `block` label targets its
exit, and a `loop` label targets its header. Each records the stack IDs
an explicit branch must supply, since branches do not bind parameters.

On normal completion (no `br`/`return_` at the end), the current block is
left open for the caller's fallthrough. If the sequence ended in a branch,
`closed` is set and the caller must start a fresh block. -/
public def goSeq (fuel : Nat) (t : T) (labels : List Label)
    (ins : List Wasm.Instr) : Option T :=
  match fuel with
  | 0 => none
  | fuel'+1 =>
    match ins with
    | [] => some t
    | .block body :: rest =>
      let afterId := t.nextBlock
      match goSeq fuel' { t with nextBlock := afterId + 1 }
          (⟨afterId, t.stack⟩ :: labels) body.toList with
      | none => none
      | some t2 =>
        let branchStack := if t2.branchTargets.contains afterId then some t.stack else none
        match mergeStacks (fallthroughStack t2) branchStack t.stack with
        | none => none
        | some stack =>
          let t3 := if t2.closed then t2.start afterId
                    else (t2.close (.jmp afterId [])).start afterId
          goSeq fuel' { t3 with stack := stack } labels rest
    | .loop body :: rest =>
      match t.boundsSupply with
      | [] => none
      | bound :: supply =>
        let headerId := t.nextBlock
        let afterId := t.nextBlock + 1
        let t0 : T := { t with nextBlock := afterId + 1, boundsSupply := supply,
                               loopBoundsRev := (headerId, bound) :: t.loopBoundsRev }
        let t1 := (t0.close (.jmp headerId [])).start headerId
        match goSeq fuel' t1 (⟨headerId, t.stack⟩ :: labels) body.toList with
        | none => none
        | some t2 =>
          let t3 : T := if t2.closed then t2.start afterId
                        else (t2.close (.jmp afterId [])).start afterId
          goSeq fuel' t3 labels rest
    | .if_ tbody ebody :: rest =>
      match pop t.stack with
      | none => none
      | some (cond, stackRest) =>
        let thenId := t.nextBlock
        let elseId := t.nextBlock + 1
        let afterId := t.nextBlock + 2
        let t0 : T := { t with nextBlock := afterId + 1, stack := stackRest }
        let t1 := (t0.close (.brIf cond thenId [] elseId [])).start thenId
        let armLabels := ⟨afterId, stackRest⟩ :: labels
        match goSeq fuel' t1 armLabels tbody.toList with
        | none => none
        | some t2 =>
          let t3 : T := if t2.closed then t2.start elseId
                        else (t2.close (.jmp afterId [])).start elseId
          -- Compile the else arm from the incoming stack. Keep the SSA and
          -- block counters from the then arm so allocated IDs are distinct.
          match goSeq fuel' { t3 with stack := stackRest } armLabels ebody.toList with
          | none => none
          | some t4 =>
            match mergeStacks (fallthroughStack t2) (fallthroughStack t4) stackRest with
            | none => none
            | some stack =>
              if t4.branchTargets.contains afterId && stack != stackRest then none
              else
                let t5 := if t4.closed then t4.start afterId
                          else (t4.close (.jmp afterId [])).start afterId
                goSeq fuel' { t5 with stack := stack } labels rest
    | .br k :: rest =>
      match rest, labels[k]? with
      | [], some label =>
        if t.stack == label.stack then
          some ({ t with branchTargets := label.target :: t.branchTargets }.close (.jmp label.target []))
        else none
      | _, _ => none
    | .return_ :: rest =>
      match rest with
      | [] => some (t.close (.ret t.stack.reverse))
      | _ => none
    | .brTable _ _ :: _ => none
    | .call _ :: _ => none
    | .callIndirect _ _ :: _ => none
    | instr :: rest =>
      match goInstr t instr with
      | none => none
      | some t1 => goSeq fuel' t1 labels rest

/-- On a linear head, the CFG emitter just appends one instruction. -/
public theorem goSeq_linear (fuel : Nat) (t : T) (labels : List Label)
    (i : Wasm.Instr) (rest : List Wasm.Instr) (hi : i.linear = true) :
    goSeq (fuel + 1) t labels (i :: rest) =
      match goInstr t i with
      | none => none
      | some t' => goSeq fuel t' labels rest := by
  cases i <;> simp only [Wasm.Instr.linear, Bool.false_eq_true] at hi <;> rw [goSeq] <;> first | rfl | simp

public theorem goSeq_nil (fuel : Nat) (t : T) (labels : List Label) :
    goSeq (fuel + 1) t labels [] = some t := by
  rw [goSeq]

public theorem goSeq_zero (t : T) (labels : List Label) (code : List Wasm.Instr) :
    goSeq 0 t labels code = none := by
  rw [goSeq]

/-! ## Block assembly and function/module translation -/

/-- Place finished blocks at their ids. Refuses if ids are not dense. -/
public def assemble (done : List (Nat × Block)) : Option (Array Block) :=
  let maxId := done.foldr (fun p m => max p.1 m) 0
  let n := maxId + 1
  let placed := done.foldl (fun a p => a.set! p.1 p.2) (List.replicate n default |>.toArray)
  let seen := done.foldl (fun s p => s.set! p.1 true) (List.replicate n false |>.toArray)
  if seen.all (fun b => b) then some placed else none

/-- Map a Wasm value type to an SMIR type. -/
public def transTy : Wasm.ValType → Ty
  | .i32 => .i32
  | .i64 => .i64
  | .funcref => .funcref
  | .externref => .externref

/-- Translate a function type. -/
public def transFuncTy (ft : Wasm.FuncType) : FuncType :=
  { params := ft.params.map transTy, results := ft.results.map transTy }

/-- Translate a global's constant value. -/
public def transSmirValue : Wasm.Value → SmirValue
  | .i32 v => .i32 v
  | .i64 v => .i64 v
  | .funcref f => .funcref f
  | .externref e => .externref e

/-- Translate a global. -/
public def transGlobal (g : Wasm.Global) : Global :=
  { value := transSmirValue g.value, mutable := g.mutable }

/-- Translate a single function. `bounds` supplies the static trip bound
for each `loop` encountered, in program order. -/
public def transFunc (bounds : List Nat) (ft : Wasm.FuncType) (f : Wasm.Func) : Option Func :=
  match goSeq wasmFuelBudget { curId := 0, boundsSupply := bounds } [] f.body.toList with
  | none => none
  | some t =>
    let t' := if t.closed then t else t.close (.ret t.stack.reverse)
    match assemble t'.done with
    | none => none
    | some blocks =>
      some { signature := transFuncTy ft
           , nVals := t'.nextVal
           , entry := 0
           , blocks := blocks
           , loopBounds := t'.loopBoundsRev.reverse }

/-- A refusal by the emitter is a refusal by the function translator. -/
public theorem transFunc_refused (bounds : List Nat) (ft : Wasm.FuncType) (wf : Wasm.Func)
    (h : goSeq wasmFuelBudget { boundsSupply := bounds } [] wf.body.toList = none) :
    transFunc bounds ft wf = none := by
  simp only [transFunc, h]

/-- A linear body starting at function entry emits no other blocks. Given
its emitter result, recover the exact function that `transFunc` returns. -/
public theorem transFunc_one_block (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (t : T)
    (emitted : goSeq wasmFuelBudget { boundsSupply := bounds } [] wf.body.toList = some t)
    (hclosed : t.closed = false) (hid : t.curId = 0) (hdone : t.done = [])
    (hloops : t.loopBoundsRev = []) :
    transFunc bounds ft wf =
      some { signature := transFuncTy ft, nVals := t.nextVal, entry := 0,
             blocks := #[⟨[], t.cur, .ret t.stack.reverse⟩], loopBounds := [] } := by
  have seen : (((Array.replicate (max 0 0 + 1) false).setIfInBounds 0 true).all (fun b => b) 0 1) = true := by
    apply Array.all_iff_forall.mpr
    intro i _ hi
    have : i = 0 := by omega
    subst i
    rfl
  unfold transFunc
  rw [emitted]
  simp only [hclosed, Bool.false_eq_true, ite_false]
  have hblocks : (T.close t (.ret t.stack.reverse)).done = [(0, ⟨[], t.cur, .ret t.stack.reverse⟩)] := by
    change (t.curId, _) :: t.done = _
    rw [hid, hdone]
  rw [hblocks]
  simp [T.close, hloops, assemble, seen]

/-- The first forward join does not alias the entry block. -/
public theorem transFunc_empty_block (bounds : List Nat) (ft : Wasm.FuncType)
    (typeIdx : Nat) :
    transFunc bounds ft ⟨typeIdx, #[.block #[]]⟩ =
      some { signature := transFuncTy ft, nVals := 0, entry := 0,
             blocks := #[⟨[], #[], .jmp 1 []⟩, ⟨[], #[], .ret []⟩], loopBounds := [] } := by
  have hseen : (((Array.replicate 2 false).setIfInBounds 1 true).setIfInBounds 0 true).all
      (fun b => b) 0 2 = true := by
    apply Array.all_iff_forall.mpr
    intro i _ hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  simp [transFunc, wasmFuelBudget, goSeq, T.close, T.start, assemble, hseen,
    mergeStacks, fallthroughStack]

/-- Translate a whole module. Fails (`none`) if any function is refused
(or lacks a valid type index). -/
public def transModule (bounds : List Nat) (m : Wasm.Module) : Option Module :=
  let funcs' : Array (Option Func) := m.funcs.map (fun f =>
    match m.types[f.typeIdx]? with
    | none => none
    | some ft => transFunc bounds ft f)
  if funcs'.all (fun fo => match fo with | .some _ => true | .none => false) then
    some { types := m.types.map transFuncTy
         , funcs := funcs'.map (fun fo => match fo with | .some g => g | .none => default)
         , memoryPages := m.memory.min
         , globals := m.globals.map transGlobal }
  else none

end Revold.Smir.FromWasm
