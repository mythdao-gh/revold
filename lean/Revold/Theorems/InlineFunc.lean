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

end Revold.Theorems.InlineFunc
