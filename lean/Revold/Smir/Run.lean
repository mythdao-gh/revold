/-
Revold L1: the SMIR block-CFG evaluator.

Executes a whole `Func` over its block CFG: enter the entry block, run its
straight-line instructions, dispatch on the terminator (jmp / brIf / switch
/ call with continuation / ret). One unit of fuel is charged for each
block entry and one for each terminator dispatch. A call-free return
through N blocks needs 2*N fuel. A validated static fuel bound remains
an open proof obligation.

v1 simplifications (documented for the FMIR design review):
- `call` runs the callee to completion (its own fuel), binds the callee's
  `ret` values to the caller's `dsts`, then continues at `cont` with
  `contArgs` bound as the continuation block's parameters. Callee locals
  live in a fresh environment; memory is passed in and returned. The Wasm
  translator does not yet emit calls.
- `callIndirect` looks up a selector in an immutable table and checks
  the selected function's complete signature.
- No global reads/writes yet (globals are constants in v1; mutable globals
  arrive with the memory-side extension).
-/
module

public import Revold.Smir.Types
public import Revold.Smir.Exec

set_option autoImplicit false

namespace Revold.Smir

/-! ## Block-CFG execution -/

/-! ## Environment helpers -/

/-- Bind call arguments: map argument value ids to values. -/
@[expose] public def callArgs (st : St) (args : List ValId) : Option (Array Value) :=
  match args.mapM (fun v => st.env[v]?) with
  | none => none
  | some l => some l.toArray

/-- A callee receives caller memory, but owns an environment of exactly
its declared size, with arguments in the first slots. -/
@[expose] public def mkFrame (f : Func) (args : Array Value) (mem : ByteArray) : St :=
  let env := (List.replicate f.nVals (.i32 0) |>.toArray)
  let env := (List.range args.size).foldl (fun e i => e.setIfInBounds i args[i]!) env
  ⟨env, mem⟩

/-- Bind values to destination slots. -/
@[expose] public def bindDsts (st : St) (dsts : List ValId) (vals : List Value) : Option St :=
  if dsts.length == vals.length && dsts.all (fun id => id < st.env.size) then
    let env := dsts.zip vals |>.foldl (fun e p => e.setIfInBounds p.1 p.2) st.env
    some { st with env := env }
  else none

/-- Read every argument before writing any parameter slot. Reject missing
arguments, wrong types, and duplicate or out-of-bounds destinations. -/
@[expose] public def bindArgs (params : List (ValId × Ty)) (args : List ValId)
    (st : St) : Option St := do
  let vals ← args.mapM fun id => st.env[id]?
  let dsts := params.map Prod.fst
  if vals.map Value.ty = params.map Prod.snd ∧ dsts.Nodup then
    bindDsts st dsts vals
  else none

@[expose] public def bindParams (blocks : Array Block) (bid : BlockId) (args : List ValId)
    (st : St) : Option St := do
  let blk ← blocks[bid]?
  bindArgs blk.params args st


/-- Execution budget for the CFG walker: one unit each for block entry and
terminator dispatch. -/
public abbrev CfgFuel := Nat

/-- Invoke an already resolved function index. The budget measures depth:
the callee and continuation both run at the remaining depth. -/
@[expose] public def execCall (blocks : Array Block) (funcs : Array Func)
    (caller : St) (fid : FuncId) (args dsts : List ValId)
    (cont : BlockId) (contArgs : List ValId)
    (run : Array Block → BlockId → St → Res) : Res :=
  match funcs[fid]?, callArgs caller args with
  | none, _ => .trap .undefinedElem
  | some callee, some vals =>
    if vals.size ≤ callee.nVals ∧ vals.toList.map Value.ty = callee.signature.params then
      match run callee.blocks callee.entry (mkFrame callee vals caller.mem) with
      | .ret results mem =>
        if results.map Value.ty = callee.signature.results then
          match bindDsts {caller with mem := mem} dsts results with
          | none => .trap .unreachable
          | some bound =>
            match bindParams blocks cont contArgs bound with
            | none => .trap .unreachable
            | some next => run blocks cont next
        else .trap .unreachable
      | .timeout => .timeout
      | .trap t => .trap t
      | .ok _ => .trap .unreachable
    else .trap .unreachable
  | _, _ => .trap .unreachable

/-- Resolve a nullable table slot and check the selected function's signature. -/
@[expose] public def resolveIndirect (funcs : Array Func) (expected : FuncType)
    (table : Array (Option FuncId)) (slot : Nat) : Except Trap FuncId := do
  let some (some fid) := table[slot]? | throw .undefinedElem
  let some callee := funcs[fid]? | throw .undefinedElem
  if callee.signature = expected then return fid else throw .indirectCallTypeMismatch

mutual

/-- Run one block's straight-line body, then dispatch on its terminator.

`blocks` is the function's block array; `funcs` the module's (for calls);
`fuel` bounds block entries and terminator dispatches. The result is the function's outcome:
`.ret vals mem` on return, `.trap t`, or `.timeout` on fuel exhaustion. -/
@[expose] public def execBlock
    (blocks : Array Block) (funcs : Array Func) (fuel : CfgFuel)
    (bid : BlockId) (st : St) : Res :=
  match fuel with
  | 0 => .timeout
  | fuel'+1 =>
    match blocks[bid]? with
    | none => .trap .unreachable
    | some blk =>
      match runInstrsFrom st blk.body 0 with
      | .error t => .trap t
      | .ok st' => execTerm blocks funcs fuel' blk.term st'
termination_by fuel
/-- Dispatch one terminator. -/
@[expose] public def execTerm
    (blocks : Array Block) (funcs : Array Func) (fuel : CfgFuel)
    (term : Terminator) (st : St) : Res :=
  match fuel with
  | 0 => .timeout
  | fuel'+1 =>
    match term with
    | .jmp bid args =>
      match bindParams blocks bid args st with
      | none => .trap .unreachable
      | some st' => execBlock blocks funcs fuel' bid st'
    | .brIf cond bid args elseBid elseArgs =>
      match st.env[cond]? with
      | some (.i32 c) =>
        if c != 0 then
          match bindParams blocks bid args st with
          | none => .trap .unreachable
          | some st' => execBlock blocks funcs fuel' bid st'
        else
          match bindParams blocks elseBid elseArgs st with
          | none => .trap .unreachable
          | some st' => execBlock blocks funcs fuel' elseBid st'
      | _ => .trap .unreachable
    | .switch scrut targets default args =>
      match st.env[scrut]? with
      | some (.i32 c) =>
        let bid := targets[c.toNat]?.getD default
        match bindParams blocks bid args st with
        | none => .trap .unreachable
        | some st' => execBlock blocks funcs fuel' bid st'
      | _ => .trap .unreachable
    | .call f fnArgs dsts cont contArgs =>
      execCall blocks funcs st f fnArgs dsts cont contArgs
        (fun bs bid next => execBlock bs funcs fuel' bid next)
    | .callIndirect expected table selector fnArgs dsts cont contArgs =>
      match st.env[selector]? with
      | some (.i32 slot) =>
        match resolveIndirect funcs expected table slot.toNat with
        | .error t => .trap t
        | .ok fid => execCall blocks funcs st fid fnArgs dsts cont contArgs
          (fun bs bid next => execBlock bs funcs fuel' bid next)
      | _ => .trap .unreachable
    | .ret vals => .ret (vals.map (fun v => st.env[v]?.getD (.i32 0))) st.mem
termination_by fuel
end

/-- Execute a function from its entry with the supplied arguments and memory. -/
@[expose] public def execFunc (funcs : Array Func) (fid : FuncId) (fuel : CfgFuel)
    (args : List Value) (mem : ByteArray) : Res :=
  match funcs[fid]? with
  | none => .trap .unreachable
  | some f =>
    let env := (List.replicate f.nVals (.i32 0) |>.toArray)
    let env := (List.range args.length).foldl
      (fun e i => e.set! i args[i]!) env
    execBlock f.blocks funcs fuel f.entry ⟨env, mem⟩

end Revold.Smir
