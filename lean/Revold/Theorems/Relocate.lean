module

public import Revold.Smir.Relocate
public import Revold.Theorems.Cfg
public import Revold.Fmir.Run

set_option autoImplicit false

namespace Revold.Theorems.Relocate

open Revold.Smir

private theorem slots_lt (size : Nat) (i : Instr) (h : (Smir.Relocate.slots i).all (fun id => id < size) = true) :
    ∀ id ∈ Smir.Relocate.slots i, id < size := by
  intro id hi
  have hb := List.all_eq_true.mp h id hi
  exact decide_eq_true_eq.mp hb

/-- Subtracting the base recovers the original slot IDs in order. -/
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

/-- Place a private frame between two unchanged arrays of slots. All frames
use the same linear memory. -/
@[expose] public def embed (before after : Array Value) (st : St) : St :=
  ⟨(before ++ st.env) ++ after, st.mem⟩

@[simp] private theorem embed_mem (before after : Array Value) (st : St) :
    (embed before after st).mem = st.mem := rfl

public theorem readSlot (before after : Array Value) (st : St) (id : ValId)
    (inside : id < st.env.size) :
    (embed before after st).env[before.size + id]? = st.env[id]? := by
  change ((before ++ st.env) ++ after)[before.size + id]? = st.env[id]?
  rw [Array.getElem?_append_left (by simpa using Nat.add_lt_add_left inside before.size),
    Array.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

private theorem writeSlot (before after : Array Value) (st : St) (id : ValId)
    (value : Value) (inside : id < st.env.size) :
    (⟨(embed before after st).env.setIfInBounds (before.size + id) value, st.mem⟩ : St) =
      embed before after { st with env := st.env.setIfInBounds id value } := by
  simp only [embed]
  rw [Array.setIfInBounds_append_left (by simpa using Nat.add_lt_add_left inside before.size),
    Array.setIfInBounds_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- Relocation preserves the exact trap or embeds the original successor.
In particular, neither neighboring frame changes on success. -/
public theorem step (before after : Array Value) (st : St) (i : Instr)
    (checked : (Smir.Relocate.slots i).all (fun id => id < st.env.size) = true) :
    stepInstr (embed before after st) (Smir.Relocate.instr before.size i) =
      (stepInstr st i).map (embed before after) := by
  have room := slots_lt _ _ checked
  cases i <;> simp only [Smir.Relocate.slots, List.mem_cons, List.not_mem_nil,
    or_false] at room <;> simp only [Smir.Relocate.instr, stepInstr, Array.set!_eq_setIfInBounds]
  all_goals
    simp (disch := (apply room; simp)) only [readSlot, embed_mem, writeSlot, Except.map]
  all_goals
    split <;> simp_all
  all_goals
    split <;> simp_all [embed]

private theorem step_size (st next : St) (i : Instr) (ran : stepInstr st i = .ok next) :
    next.env.size = st.env.size := by
  cases i <;> simp only [stepInstr, Array.set!_eq_setIfInBounds] at ran
  all_goals
    repeat' first | (cases ran; simp) | split at ran | contradiction

private theorem execFrom_size (body : List Instr) (st next : St)
    (ran : StraightLine.execFrom st body = .ok next) : next.env.size = st.env.size := by
  induction body generalizing st with
  | nil => cases ran; rfl
  | cons i rest ih =>
    simp only [StraightLine.execFrom] at ran
    split at ran
    · next _ first => exact (ih _ ran).trans (step_size _ _ _ first)
    · contradiction

/-- Successful execution does not resize the frame. -/
public theorem runInstrs_size (body : Array Instr) (st next : St)
    (ran : runInstrsFrom st body 0 = .ok next) : next.env.size = st.env.size := by
  rw [Cfg.runInstrsFrom_zero] at ran
  exact execFrom_size _ _ _ ran

private theorem execFrom_map (before after : Array Value) (body : List Instr) (st : St)
    (checked : body.all (fun i => (Smir.Relocate.slots i).all (fun id => id < st.env.size)) = true) :
    StraightLine.execFrom (embed before after st) (body.map (Smir.Relocate.instr before.size)) =
      (StraightLine.execFrom st body).map (embed before after) := by
  induction body generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    simp only [List.map_cons, StraightLine.execFrom, step before after st i checked.1]
    cases ran : stepInstr st i with
    | error t => rfl
    | ok next =>
      exact ih next (by rw [step_size st next i ran]; exact checked.2)

/-- Run an entire relocated instruction array with the SMIR interpreter.
The bounds check excludes reads or writes into adjacent frames. -/
public theorem runInstrs (before after : Array Value) (body : Array Instr) (st : St)
    (checked : Smir.Relocate.fits st.env.size body = true) :
    runInstrsFrom (embed before after st) (body.map (Smir.Relocate.instr before.size)) 0 =
      (runInstrsFrom st body 0).map (embed before after) := by
  rw [Cfg.runInstrsFrom_zero, Cfg.runInstrsFrom_zero, Array.toList_map]
  apply execFrom_map
  simpa only [Smir.Relocate.fits, Array.all_toList] using checked

/-- Relocate the return operand list. Every operand must belong to the
original frame: the default-valued read must not see a neighboring slot. -/
public theorem returnValues (before after : Array Value) (st : St) (vals : List ValId)
    (checked : vals.all (fun id => id < st.env.size) = true) :
    (vals.map (before.size + ·)).map (fun id => (embed before after st).env[id]?.getD (.i32 0)) =
      vals.map (fun id => st.env[id]?.getD (.i32 0)) := by
  induction vals with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    simp only [List.map_cons, readSlot before after st id checked.1, ih checked.2]

/-- A one-arm FMIR step with a relocated return transfer has exactly the
same observable result as the original body: errors remain traps, while a
successful body returns the relocated values and shared memory. -/
public theorem returnStep (before after : Array Value) (st : St) (body : Array Instr)
    (vals : List ValId) (checked : Smir.Relocate.fits st.env.size body = true)
    (results : vals.all (fun id => id < st.env.size) = true) :
    Revold.Fmir.step #[⟨[], body.map (Smir.Relocate.instr before.size),
      .ret (vals.map (before.size + ·))⟩] 0 (embed before after st) =
      match runInstrsFrom st body 0 with
      | .error t => Revold.Fmir.Step.trap t
      | .ok next => Revold.Fmir.Step.ret (vals.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  let arm : Revold.Fmir.Arm :=
    ⟨[], body.map (Smir.Relocate.instr before.size), .ret (vals.map (before.size + ·))⟩
  change Revold.Fmir.step #[arm] 0 (embed before after st) = _
  unfold Revold.Fmir.step
  rw [show (#[arm] : Array Fmir.Arm)[0]? = some arm from rfl]
  dsimp only [arm]
  rw [runInstrs before after body st checked]
  cases ran : runInstrsFrom st body 0 with
  | error t => rfl
  | ok next =>
    have size := runInstrs_size body st next ran
    simp only [Except.map, embed_mem]
    rw [returnValues before after next vals (by rwa [size])]

end Revold.Theorems.Relocate
