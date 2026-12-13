/-
Revold L1: the SMIR block-CFG evaluator.

Executes a whole `Func` over its block CFG: enter the entry block, run its
straight-line instructions, dispatch on the terminator (jmp / brIf / switch
/ call with continuation / ret). Fuel bounds the number of *terminator
dispatches* (instruction runs are already fuel-free total functions), so
evaluation is a total function and `.timeout` means "exceeded the static
fuel bound" — for validated modules (validation obligation 5) the static
bound `1 + Σ loopBounds` is never exceeded.

v1 simplifications (documented for the FMIR design review):
- `call` runs the callee to completion (its own fuel), binds the callee's
  `ret` values to the caller's `dsts`, then continues at `cont` with
  `contArgs` bound as the continuation block's parameters. Memory is shared
  (one `ByteArray` in `St`); environments are per-frame.
- `callIndirect` dispatches through `Module.funcs` by value index; the type
  check is a validation property, not an execution check.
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

/-- Fresh callee frame: the callee's environment is exactly its arguments
padded with zeros; argument `i` binds to slot `i`. -/
@[expose] public def mkFrame (args : Array Value) : St :=
  let n := args.size
  let env := (List.replicate (n + 8) (.i32 0) |>.toArray)
  let env := (List.range n).foldl (fun e i => e.set! i args[i]!) env
  ⟨env, default⟩

/-- Bind a continuation's block parameters from the given argument ids.
An argument id must already be bound in `st.env` (SSA discipline). -/
@[expose] public def bindParams (blocks : Array Block) (bid : BlockId) (args : List ValId)
    (st : St) : Option St :=
  match blocks[bid]? with
  | none => none
  | some blk =>
    if args.length == blk.params.length then
      let env := args.foldl (fun e a => e.set! a (st.env[a]?.getD (.i32 0))) st.env
      some { st with env := env }
    else none

/-- Bind call results to destination slots. -/
@[expose] public def bindDsts (st : St) (dsts : List ValId) (vals : List Value) : Option St :=
  if dsts.length == vals.length then
    let env := dsts.zip vals |>.foldl (fun e p => e.set! p.1 p.2) st.env
    some { st with env := env }
  else none


/-- Termination fuel for the CFG walker: one unit per terminator dispatch
(including calls, which recurse with their own fuel). -/
public abbrev CfgFuel := Nat

mutual

/-- Run one block's straight-line body, then dispatch on its terminator.

`blocks` is the function's block array; `funcs` the module's (for calls);
`fuel` bounds terminator dispatches. The result is the function's outcome:
`.ret vals` on return, `.trap t`, or `.timeout` on fuel exhaustion. -/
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
        let bid := match targets[c.toNat]? with
          | some b => b
          | none => default
        match bindParams blocks bid args st with
        | none => .trap .unreachable
        | some st' => execBlock blocks funcs fuel' bid st'
      | _ => .trap .unreachable
    | .call f fnArgs dsts cont contArgs =>
      match funcs[f]?, callArgs st fnArgs with
      | some callee, some calleeEnv =>
        match execBlock callee.blocks funcs fuel' callee.entry
            (mkFrame calleeEnv) with
        | .ret vals =>
          match bindDsts st dsts vals with
          | none => .trap .unreachable
          | some st'' =>
            match bindParams blocks cont contArgs st'' with
            | none => .trap .unreachable
            | some st''' => execBlock blocks funcs fuel' cont st'''
        | .trap t => .trap t
        | _ => .trap .unreachable
      | _, _ => .trap .unreachable
    | .callIndirect _expectedType fn fnArgs dsts cont contArgs =>
      match st.env[fn]?, callArgs st fnArgs with
      | some (.i32 fid), some calleeEnv =>
        match funcs[fid.toNat]? with
        | some callee =>
          match execBlock callee.blocks funcs fuel' callee.entry
              (mkFrame calleeEnv) with
            | .ret vals =>
              match bindDsts st dsts vals with
              | none => .trap .unreachable
              | some st'' =>
                match bindParams blocks cont contArgs st'' with
                | none => .trap .unreachable
                | some st''' => execBlock blocks funcs fuel' cont st'''
            | .trap t => .trap t
            | _ => .trap .unreachable
        | none => .trap .unreachable
      | _, _ => .trap .unreachable
    | .ret vals => .ret (vals.map (fun v => st.env[v]?.getD (.i32 0)))
termination_by fuel
end

/-- Execute a function: entry block, generous initial state (memory empty;
the caller injects its memory before/after — v1 runs functions standalone). -/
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
