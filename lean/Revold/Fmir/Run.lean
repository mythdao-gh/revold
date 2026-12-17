module

public import Revold.Smir.Run

set_option autoImplicit false

namespace Revold.Fmir

open Revold.Smir (ValId BlockId Ty Instr St Res Trap Value)

/-- A call-free control transfer. The same dispatcher runs once per tick;
only the active arm can read or change memory or raise a trap. -/
public inductive Transfer where
  | jump (dst : BlockId) (args : List ValId)
  | branch (cond : ValId) (yes : BlockId) (yesArgs : List ValId)
      (no : BlockId) (noArgs : List ValId)
  | select (selector : ValId) (targets : Array BlockId) (fallback : BlockId) (args : List ValId)
  /-- A pre-resolved indirect edge: a failed slot traps before binding arguments. -/
  | selectChecked (selector : ValId) (targets : Array (Except Trap BlockId)) (args : List ValId)
  | ret (values : List ValId)

public structure Arm where
  params : List (ValId × Ty)
  ops : Array Instr
  transfer : Transfer

/-- A single dispatcher over a fixed layout of slots. Storage operations
stay in the instruction bodies; no circuit memory is allocated here. -/
public structure Program where
  entry : BlockId
  nVals : Nat
  arms : Array Arm

public inductive Step where
  | next (pc : BlockId) (state : St)
  | ret (values : List Value) (mem : ByteArray)
  | trap (reason : Trap)

@[expose] public def jump (arms : Array Arm) (dst : BlockId) (args : List ValId) (st : St) : Step :=
  match arms[dst]?.bind (fun arm => Smir.bindArgs arm.params args st) with
  | some next => .next dst next
  | none => .trap .unreachable

@[expose] public def step (arms : Array Arm) (pc : BlockId) (st : St) : Step :=
  match arms[pc]? with
  | none => .trap .unreachable
  | some arm =>
    match Smir.runInstrsFrom st arm.ops 0 with
    | .error reason => .trap reason
    | .ok next =>
      match arm.transfer with
      | .jump dst args => jump arms dst args next
      | .branch cond yes ya no na =>
        match next.env[cond]? with
        | some (.i32 c) => if c != 0 then jump arms yes ya next else jump arms no na next
        | _ => .trap .unreachable
      | .select selector targets fallback args =>
        match next.env[selector]? with
        | some (.i32 c) => jump arms (targets[c.toNat]?.getD fallback) args next
        | _ => .trap .unreachable
      | .selectChecked selector targets args =>
        match next.env[selector]? with
        | some (.i32 c) =>
          match targets[c.toNat]?.getD (.error .undefinedElem) with
          | .ok dst => jump arms dst args next
          | .error reason => .trap reason
        | _ => .trap .unreachable
      | .ret values => .ret (values.map (fun id => next.env[id]?.getD (.i32 0))) next.mem

/-- A finished step is sticky: extra ticks cannot change its outcome. -/
@[expose] public def run (arms : Array Arm) : Nat → BlockId → St → Res
  | 0, _, _ => .timeout
  | ticks + 1, pc, st =>
    match step arms pc st with
    | .next dst next => run arms ticks dst next
    | .ret values mem => .ret values mem
    | .trap reason => .trap reason

@[expose] public def exec (p : Program) (ticks : Nat) (args : List Value) (mem : ByteArray) : Res :=
  let env := (List.replicate p.nVals (.i32 0)).toArray
  let env := (List.range args.length).foldl (fun e i => e.set! i args[i]!) env
  run p.arms ticks p.entry ⟨env, mem⟩

end Revold.Fmir
