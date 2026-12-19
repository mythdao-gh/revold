module

public import Revold.Fmir.InlineFunc
public import Revold.Theorems.Relocate
public import Revold.Theorems.Func
public import Revold.Theorems.TargetFuel

set_option autoImplicit false

namespace Revold.Theorems.InlineFunc

open Smir
open Fmir.InlineFunc (Site inspect lower shiftArm shiftTransfer emit)

/-- The spliced program keeps the callee's arms at `i + 1`. -/
public theorem armAt (p : Fmir.Program) (callerSlots base landing : Nat) (args : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (i : Nat) (arm : Fmir.Arm) (found : p.arms[i]? = some arm) :
    (emit p callerSlots base landing args dsts types cont results).arms[i + 1]? =
      some (shiftArm base 1 landing arm) := by
  show (((#[⟨[], #[], Fmir.Transfer.jump (1 + p.entry) args⟩] ++
      p.arms.map (shiftArm base 1 landing)) ++
      #[⟨dsts.zip types, cont, .ret results⟩] : Array Fmir.Arm))[i + 1]? = _
  have bound : i < p.arms.size := (Array.getElem?_eq_some_iff.mp found).1
  rw [Array.getElem?_append_left (by
    simp only [Array.size_append, Array.size_map, Array.size_singleton]
    omega)]
  rw [Array.getElem?_append_right (by
    simp only [Array.size_singleton]
    omega)]
  rw [Array.size_singleton, Nat.add_sub_cancel, Array.getElem?_map, found]
  rfl

/-- The relocated body runs inside the caller frame exactly as the callee's own
body runs in its private frame. -/
public theorem bodyShift (before after : Array Value) (callee : St) (a : Fmir.Arm)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true) :
    runInstrsFrom (Relocate.embed before after callee) (a.ops.map (Smir.Relocate.instr before.size)) 0
      = (runInstrsFrom callee a.ops 0).map (Relocate.embed before after) :=
  Relocate.runInstrs before after a.ops callee fits

/-- A relocated jump into a private frame lands on the corresponding shifted
arm, binding the arguments inside that frame. The spliced program's landing
arm and slots are irrelevant to the callee's own edges, so they are left empty;
`armAt` is the only place the dispatch/landing frame is inspected. -/
public theorem jumpShift (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (jargs : List ValId) (next bound : St)
    (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (room : jargs.all (fun v => v < next.env.size) = true)
    (paramsRoom : (a.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs a.params jargs next = some bound) :
    Fmir.jump (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (jargs.map (before.size + ·)) (Relocate.embed before after next) =
      .next (1 + dst) (Relocate.embed before after bound) := by
  unfold Fmir.jump
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  simp only [Option.bind_some]
  have shiftedParams : (shiftArm before.size 1 landing a).params =
      a.params.map (fun q => (before.size + q.1, q.2)) := rfl
  rw [shiftedParams]
  have bridge := Relocate.bindArgsFrame before after next a.params jargs room paramsRoom
  rw [bridge, boundArgs]
  rfl

/-- A spliced callee arm whose body traps produces the same trap. -/
public theorem stepShiftError (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (callee : St) (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true) (t : Trap)
    (ran : runInstrsFrom callee a.ops 0 = .error t) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) = .trap t := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, transfer⟩ := a
  simp only [shiftArm, body, ran, Except.map]

end Revold.Theorems.InlineFunc
