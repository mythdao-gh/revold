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

/-- A relocated constant writes only its private destination and preserves
all pre-existing frame contents. -/
public theorem const32_step (before after : Array Value) (st : St) (value : UInt32)
    (dst : ValId) (inside : dst < st.env.size) :
    stepInstr (⟨(before ++ st.env) ++ after, st.mem⟩ : St)
        (.const32 value (before.size + dst)) =
      Except.ok ⟨(before ++ st.env.setIfInBounds dst (.i32 value)) ++ after, st.mem⟩ := by
  simp only [stepInstr, Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds_append_left (by simpa using Nat.add_lt_add_left inside before.size),
    Array.setIfInBounds_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- The i64 counterpart of `const32_step`. -/
public theorem const64_step (before after : Array Value) (st : St) (value : UInt64)
    (dst : ValId) (inside : dst < st.env.size) :
    stepInstr (⟨(before ++ st.env) ++ after, st.mem⟩ : St)
        (.const64 value (before.size + dst)) =
      Except.ok ⟨(before ++ st.env.setIfInBounds dst (.i64 value)) ++ after, st.mem⟩ := by
  simp only [stepInstr, Array.set!_eq_setIfInBounds]
  rw [Array.setIfInBounds_append_left (by simpa using Nat.add_lt_add_left inside before.size),
    Array.setIfInBounds_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- Relocated `eqz` reads the private source slot and writes the private
result slot without touching surrounding frames. -/
public theorem eqz_step (before after : Array Value) (st : St)
    (src dst : ValId) (insideSrc : src < st.env.size) (insideDst : dst < st.env.size)
    (value : UInt32) (source : st.env[src]? = some (.i32 value)) :
    stepInstr (⟨(before ++ st.env) ++ after, st.mem⟩ : St)
        (.eqz (before.size + src) (before.size + dst)) =
      Except.ok ⟨(before ++ st.env.setIfInBounds dst (.i32 (if value == 0 then 1 else 0))) ++ after, st.mem⟩ := by
  simp only [stepInstr, Array.set!_eq_setIfInBounds]
  have read : ((before ++ st.env) ++ after)[before.size + src]? = some (.i32 value) := by
    rw [Array.getElem?_append_left (by simpa using Nat.add_lt_add_left insideSrc before.size),
      Array.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, source]
  rw [read]
  dsimp only
  rw [Array.setIfInBounds_append_left (by simpa using Nat.add_lt_add_left insideDst before.size),
    Array.setIfInBounds_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

end Revold.Theorems.Relocate
