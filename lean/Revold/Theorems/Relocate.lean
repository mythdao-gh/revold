module

public import Revold.Smir.Relocate

set_option autoImplicit false

namespace Revold.Theorems.Relocate

open Revold.Smir

private theorem slots_lt (size : Nat) (i : Instr) (h : (Smir.Relocate.slots i).all (fun id => id < size) = true) :
    ∀ id ∈ Smir.Relocate.slots i, id < size := by
  intro id hi
  have hb := List.all_eq_true.mp h id hi
  exact decide_eq_true_eq.mp hb

/-- Relocating an instruction preserves its operation when the environment is
viewed through the translated private slice. This first theorem isolates the
address arithmetic from the recursive execution proof. -/
public theorem instr_slots (base : Nat) (i : Instr) :
    (Smir.Relocate.slots (Smir.Relocate.instr base i)).map (fun id => id - base) =
      Smir.Relocate.slots i := by
  cases i <;> simp [Smir.Relocate.slots, Smir.Relocate.instr]

/-- A successful relocation keeps every source slot inside its private frame. -/
public theorem instr_fits (base size : Nat) (i : Instr)
    (h : (Smir.Relocate.slots i).all (fun id => id < size) = true) :
    (Smir.Relocate.slots (Smir.Relocate.instr base i)).all (fun id => id < base + size) = true := by
  cases i <;> simp [Smir.Relocate.slots, Smir.Relocate.instr] at h ⊢ <;> omega

end Revold.Theorems.Relocate
