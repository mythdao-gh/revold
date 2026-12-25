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

/-- Any FMIR return arm with a relocated body preserves the original
return or exact trap. The current arm's parameters have already been bound. -/
public theorem returnStepAt (before after : Array Value) (st : St) (body : Array Instr)
    (vals : List ValId) (checked : Smir.Relocate.fits st.env.size body = true)
    (results : vals.all (fun id => id < st.env.size) = true)
    (arms : Array Fmir.Arm) (pc : BlockId) (arm : Fmir.Arm)
    (found : arms[pc]? = some arm)
    (ops : arm.ops = body.map (Smir.Relocate.instr before.size))
    (transfer : arm.transfer = .ret (vals.map (before.size + ·))) :
    Fmir.step arms pc (embed before after st) =
      match runInstrsFrom st body 0 with
      | .error t => Revold.Fmir.Step.trap t
      | .ok next => Revold.Fmir.Step.ret (vals.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  unfold Fmir.step
  rw [found]
  dsimp only
  rw [ops, transfer, runInstrs before after body st checked]
  cases ran : runInstrsFrom st body 0 with
  | error t => rfl
  | ok next =>
    have size := runInstrs_size body st next ran
    simp only [Except.map, embed_mem]
    rw [returnValues before after next vals (by rwa [size])]

/-- The single-arm form of `returnStepAt`. -/
public theorem returnStep (before after : Array Value) (st : St) (body : Array Instr)
    (vals : List ValId) (checked : Smir.Relocate.fits st.env.size body = true)
    (results : vals.all (fun id => id < st.env.size) = true) :
    Fmir.step #[⟨[], body.map (Smir.Relocate.instr before.size),
      .ret (vals.map (before.size + ·))⟩] 0 (embed before after st) =
      match runInstrsFrom st body 0 with
      | .error t => .trap t
      | .ok next => .ret (vals.map (fun id => next.env[id]?.getD (.i32 0))) next.mem :=
  returnStepAt before after st body vals checked results _ _ _ rfl rfl rfl

public theorem instr_zero (i : Instr) : Smir.Relocate.instr 0 i = i := by
  cases i <;> simp [Smir.Relocate.instr]

private theorem readResults (before after : Array Value) (st : St) (ids : List ValId)
    (checked : ids.all (fun id => id < st.env.size) = true) :
    (ids.map (before.size + ·)).mapM (fun id => (embed before after st).env[id]?) =
      some (ids.map (fun id => st.env[id]?.getD (.i32 0))) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    simp only [List.map_cons, List.mapM_cons, readSlot before after st id checked.1,
      Array.getElem?_eq_getElem checked.1, ih checked.2]
    rfl

/-- Argument reads in a frame's prefix ignore all appended slots. -/
public theorem readPrefix (st : St) (after : Array Value) (ids : List ValId)
    (checked : ids.all (· < st.env.size) = true) :
    ids.mapM (fun id => (st.env ++ after)[id]?) = ids.mapM (fun id => st.env[id]?) := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    simp only [List.mapM_cons, Array.getElem?_append_left checked.1, ih checked.2]

private theorem writePrefix (before after : Array Value) (callee : St)
    (writes : List (ValId × Value)) (room : ∀ w ∈ writes, w.1 < before.size) :
    writes.foldl (fun (e : Array Value) w => e.setIfInBounds w.1 w.2) (embed before after callee).env =
      (embed (writes.foldl (fun e w => e.setIfInBounds w.1 w.2) before) after callee).env := by
  induction writes generalizing before with
  | nil => rfl
  | cons w rest ih =>
    have inside := room w List.mem_cons_self
    have outer : w.1 < (before ++ callee.env).size := by
      rw [Array.size_append]
      exact Nat.lt_of_lt_of_le inside (Nat.le_add_right ..)
    simp only [List.foldl_cons]
    have written : (embed before after callee).env.setIfInBounds w.1 w.2 =
        (embed (before.setIfInBounds w.1 w.2) after callee).env := by
      simp only [embed, Array.setIfInBounds_append_left outer, Array.setIfInBounds_append_left inside]
    rw [written]
    apply ih
    intro p hp
    simpa only [Array.size_setIfInBounds] using room p (List.mem_cons_of_mem _ hp)

/-- Binding into the caller prefix preserves both the callee frame and the
suffix. The length check is retained on both sides. -/
public theorem bindPrefix (before after : Array Value) (callee : St)
    (dsts : List ValId) (vals : List Value) (room : dsts.all (fun id => id < before.size) = true) :
    bindDsts (embed before after callee) dsts vals =
      (bindDsts ⟨before, callee.mem⟩ dsts vals).map (fun st => embed st.env after callee) := by
  have inside : ∀ id ∈ dsts, id < before.size := fun id hi =>
    decide_eq_true_eq.mp (List.all_eq_true.mp room id hi)
  have targetRoom : dsts.all (fun id => id < (embed before after callee).env.size) = true := by
    apply List.all_eq_true.mpr
    intro id hi
    apply decide_eq_true
    simp only [embed, Array.size_append]
    exact Nat.lt_of_lt_of_le (inside id hi) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  simp only [bindDsts, room, targetRoom, Bool.and_true]
  split
  · have wrote := writePrefix before after callee (dsts.zip vals) (fun w hw =>
      inside w.1 (List.of_mem_zip hw).1)
    exact congrArg (fun env => some (⟨env, callee.mem⟩ : St)) wrote
  · rfl

private theorem writeFrame (before after : Array Value) (st : St)
    (writes : List (ValId × Value)) (room : ∀ w ∈ writes, w.1 < st.env.size) :
    writes.foldl (fun (e : Array Value) w => e.setIfInBounds (before.size + w.1) w.2)
        (embed before after st).env =
      (embed before after { st with env := writes.foldl (fun e w => e.setIfInBounds w.1 w.2) st.env }).env := by
  induction writes generalizing st with
  | nil => rfl
  | cons w rest ih =>
    have written := congrArg St.env (writeSlot before after st w.1 w.2 (room w List.mem_cons_self))
    dsimp only at written
    simp only [List.foldl_cons]
    rw [written]
    apply ih
    intro p hp
    simpa only [Array.size_setIfInBounds] using room p (List.mem_cons_of_mem _ hp)

/-- Binding relocated destinations changes only the designated frame. -/
public theorem bindFrame (before after : Array Value) (st : St) (dsts : List ValId)
    (vals : List Value) (room : dsts.all (· < st.env.size) = true) :
    bindDsts (embed before after st) (dsts.map (before.size + ·)) vals =
      (bindDsts st dsts vals).map (embed before after) := by
  have inside : ∀ id ∈ dsts, id < st.env.size := fun id hi =>
    decide_eq_true_eq.mp (List.all_eq_true.mp room id hi)
  have targetRoom : (dsts.map (before.size + ·)).all (· < (embed before after st).env.size) = true := by
    apply List.all_eq_true.mpr
    intro id hi
    obtain ⟨idx, mem, rfl⟩ := List.mem_map.mp hi
    apply decide_eq_true
    simp only [embed, Array.size_append]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (inside idx mem) _) (Nat.le_add_right ..)
  simp only [bindDsts, room, targetRoom, Bool.and_true, List.length_map]
  split
  · rw [List.zip_map_left]
    simp only [List.foldl_map, Option.map_some]
    exact congrArg (fun env => some (⟨env, st.mem⟩ : St))
      (writeFrame before after st (dsts.zip vals) (fun w hw => inside w.1 (List.of_mem_zip hw).1))
  · rfl

/-- The return edge reads all results before writing caller slots, checks
result types, and uses the callee's final shared memory. -/
public theorem bindResults (before after : Array Value) (callee : St)
    (ids dsts : List ValId) (types : List Ty)
    (reads : ids.all (fun id => id < callee.env.size) = true)
    (room : dsts.all (fun id => id < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    bindArgs (dsts.zip types) (ids.map (before.size + ·)) (embed before after callee) =
      let vals := ids.map (fun id => callee.env[id]?.getD (.i32 0))
      if vals.map Value.ty = types then
        (bindDsts ⟨before, callee.mem⟩ dsts vals).map (fun st => embed st.env after callee)
      else none := by
  have fstZip : (dsts.zip types).map Prod.fst = dsts := by
    simp [List.map_fst_zip, arity]
  have sndZip : (dsts.zip types).map Prod.snd = types := by
    simp [List.map_snd_zip, arity]
  simp only [bindArgs, readResults before after callee ids reads, fstZip, sndZip, unique, and_true]
  let vals := ids.map (fun id => callee.env[id]?.getD (.i32 0))
  change (if vals.map Value.ty = types then bindDsts (embed before after callee) dsts vals else none) = _
  rw [bindPrefix before after callee dsts vals room]

/-- The relocated body jumps to a typed landing arm with the caller's
results bound. A failing body or result-type check never enters that arm. -/
public theorem jumpStep (before after : Array Value) (callee : St)
    (body : Array Instr) (ids dsts : List ValId) (types : List Ty)
    (arms : Array Fmir.Arm) (pc landing : BlockId) (entry exit : Fmir.Arm)
    (found : arms[pc]? = some entry) (foundExit : arms[landing]? = some exit)
    (ops : entry.ops = body.map (Smir.Relocate.instr before.size))
    (transfer : entry.transfer = .jump landing (ids.map (before.size + ·)))
    (params : exit.params = dsts.zip types)
    (checked : Smir.Relocate.fits callee.env.size body = true)
    (reads : ids.all (fun id => id < callee.env.size) = true)
    (room : dsts.all (fun id => id < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    Fmir.step arms pc (embed before after callee) =
      match runInstrsFrom callee body 0 with
      | .error t => .trap t
      | .ok next =>
        let vals := ids.map (fun id => next.env[id]?.getD (.i32 0))
        if vals.map Value.ty = types then
          match bindDsts ⟨before, next.mem⟩ dsts vals with
          | some bound => .next landing (embed bound.env after next)
          | none => .trap .unreachable
        else .trap .unreachable := by
  unfold Fmir.step
  rw [found]
  dsimp only
  rw [ops, transfer, runInstrs before after body callee checked]
  cases ran : runInstrsFrom callee body 0 with
  | error t => rfl
  | ok next =>
    have size := runInstrs_size body callee next ran
    simp only [Except.map, Fmir.jump, foundExit, Option.bind_some, params]
    rw [bindResults before after next ids dsts types (by rwa [size]) room unique arity]
    dsimp only
    by_cases typed : (ids.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types
    · rw [ite_eq_left typed, ite_eq_left typed]
      cases bindDsts (⟨before, next.mem⟩ : St) dsts (ids.map (fun id => next.env[id]?.getD (.i32 0))) <;> rfl
    · rw [ite_eq_right typed, ite_eq_right typed]

section Args

/-- Successful self-read of in-bounds slots gives the defaulted value list. -/
public theorem readsSelf (st : St) (ids : List ValId)
    (checked : ids.all (fun id => id < st.env.size) = true) :
    ids.mapM (fun id => st.env[id]?) =
      some (ids.map (fun id => st.env[id]?.getD (Value.i32 0))) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    simp only [List.map_cons, List.mapM_cons, Array.getElem?_eq_getElem checked.1, ih checked.2]
    rfl

/-- A successful read of a slot list puts every slot in bounds. -/
public theorem allInBounds (st : St) (ids : List ValId) (vals : List Value)
    (read : ids.mapM (fun id => st.env[id]?) = some vals) :
    ids.all (fun id => id < st.env.size) = true := by
  induction ids generalizing vals with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons] at read
    cases ha : st.env[a]? with
    | none =>
      rw [ha] at read
      simp only [Bind.bind, Option.bind] at read
      cases read
    | some v =>
      rw [ha] at read
      cases ht : as.mapM (fun id => st.env[id]?) with
      | none =>
        rw [ht] at read
        simp only [Bind.bind, Option.bind] at read
        cases read
      | some rest =>
        rw [ht] at read
        simp only [Bind.bind, Option.bind, Option.pure_def, Option.some.injEq] at read
        subst read
        rw [List.all_cons, Bool.and_eq_true]
        refine ⟨?_, ih rest ht⟩
        apply decide_eq_true
        exact Nat.lt_of_not_le (fun h => by
          rw [Array.getElem?_eq_none h] at ha
          cases ha)

end Args

section Frame

/-- The environment of an embedded frame depends only on the environments. -/
public theorem embed_env (before after : Array Value) (st next : St) :
    (embed before after { st with env := next.env }).env = (embed before after next).env := rfl

end Frame

/-- The destination `Nodup` check is invariant under shifting. -/
public theorem nodupShift (base : Nat) (dsts : List ValId) :
    dsts.Nodup → (dsts.map (base + ·)).Nodup := by
  induction dsts with
  | nil => simp
  | cons a as ih =>
    intro h
    rw [List.map_cons, List.nodup_cons] at *
    refine ⟨?_, ih h.2⟩
    intro hmem
    obtain ⟨x, hxmem, hxeq⟩ := List.mem_map.mp hmem
    exact h.1 (Nat.add_left_cancel hxeq ▸ hxmem)

/-- Converse of `nodupShift`. -/
public theorem nodupShiftIff (base : Nat) (dsts : List ValId) :
    (dsts.map (base + ·)).Nodup → dsts.Nodup := by
  induction dsts with
  | nil => simp
  | cons a as ih =>
    intro h
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hmem => h.1 (List.mem_map.mpr ⟨a, hmem, rfl⟩), ih h.2⟩

/-- The destination `Nodup` check is exactly invariant under shifting. -/
public theorem checkShift (base : Nat) (dsts : List ValId) :
    (dsts.map (base + ·)).Nodup = dsts.Nodup := by
  by_cases h : dsts.Nodup
  · simp only [h, nodupShift base dsts h]
  · have : ¬ (dsts.map (base + ·)).Nodup := fun hs => h (nodupShiftIff base dsts hs)
    simp only [h, this]

/-- Argument reads commute with frame embedding: the shifted read of the
embedded frame yields the same value list as reading the original frame. -/
public theorem readsFrame (before after : Array Value) (st : St) (args : List ValId)
    (room : args.all (fun a => a < st.env.size) = true) :
    (args.map (before.size + ·)).mapM (fun id => (embed before after st).env[id]?) =
      args.mapM (fun id => st.env[id]?) := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at room
    simp only [List.map_cons, List.mapM_cons, readSlot before after st a room.1, ih room.2]

/-- Binding relocated block parameters into an embedded frame writes only the
private callee slots, so it equals binding into the standalone frame and then
embedding. -/
public theorem bindArgsFrame (before after : Array Value) (st : St)
    (params : List (ValId × Ty)) (args : List ValId)
    (room : args.all (fun a => a < st.env.size) = true)
    (dstsRoom : (params.map Prod.fst).all (· < st.env.size) = true) :
    bindArgs (params.map (fun p => (before.size + p.1, p.2))) (args.map (before.size + ·))
        (embed before after st) =
      (bindArgs params args st).map (embed before after) := by
  have reads := readsFrame before after st args room
  have selfReads := readsSelf st args room
  have tyEq : ((params.map (fun p => (before.size + p.1, p.2))).map Prod.snd) = params.map Prod.snd := by
    simp
  have fstEq : ((params.map (fun p => (before.size + p.1, p.2))).map Prod.fst) =
      (params.map Prod.fst).map (before.size + ·) := by simp
  have condEq : ((params.map Prod.fst).map (before.size + ·)).Nodup = (params.map Prod.fst).Nodup :=
    checkShift before.size (params.map Prod.fst)
  simp only [bindArgs, reads, selfReads, tyEq, fstEq, Bind.bind, Option.bind, condEq]
  by_cases ok : List.map Value.ty (List.map (fun id => st.env[id]?.getD (Value.i32 0)) args) =
      params.map Prod.snd ∧ (params.map Prod.fst).Nodup
  · rw [ite_eq_left ok, ite_eq_left ok]
    exact bindFrame before after st (params.map Prod.fst)
      (List.map (fun id => st.env[id]?.getD (Value.i32 0)) args) dstsRoom
  · rw [ite_eq_right ok, ite_eq_right ok]
    rfl

/-! ## Prefix stability: appended slots are never touched -/

private theorem emb_nil (after : Array Value) :
    embed (#[] : Array Value) after = (fun (x : St) => (⟨x.env ++ after, x.mem⟩ : St)) := by
  funext x
  simp [embed]

/-- One instruction step ignores an appended trailing frame: every slot the
instruction names lies inside `st.env`, so the suffix is never read or written. -/
public theorem stepInstr_append (st : St) (after : Array Value) (i : Instr)
    (h : (Smir.Relocate.slots i).all (fun id => id < st.env.size) = true) :
    stepInstr (⟨st.env ++ after, st.mem⟩ : St) i =
      Except.map (fun next => (⟨next.env ++ after, next.mem⟩ : St)) (stepInstr st i) := by
  have hs := step (#[] : Array Value) after st i h
  have hid : Smir.Relocate.instr (#[] : Array Value).size = id := by
    funext j; exact instr_zero j
  rw [hid] at hs
  rw [emb_nil after] at hs
  exact hs

/-- Running a body ignores an appended trailing frame. -/
public theorem runInstrs_append (st : St) (after : Array Value) (body : Array Instr)
    (fits : Smir.Relocate.fits st.env.size body = true) :
    runInstrsFrom (⟨st.env ++ after, st.mem⟩ : St) body 0 =
      Except.map (fun next => (⟨next.env ++ after, next.mem⟩ : St))
        (runInstrsFrom st body 0) := by
  have hs := runInstrs (#[] : Array Value) after body st fits
  have hmap : (body.map (Smir.Relocate.instr (#[] : Array Value).size)) = body := by
    have hid : Smir.Relocate.instr (#[] : Array Value).size = id := by
      funext j; exact instr_zero j
    rw [hid]
    exact Array.map_id body
  rw [hmap] at hs
  rw [emb_nil after] at hs
  exact hs

/-- `bindArgs` is prefix-stable: arguments read from a frame with an appended
suffix read the same values, and the bound destinations stay in the prefix. -/
public theorem bindArgs_append (st : St) (after : Array Value)
    (params : List (ValId × Ty)) (args : List ValId)
    (room : args.all (· < st.env.size) = true)
    (dstsRoom : (params.map Prod.fst).all (· < st.env.size) = true) :
    bindArgs params args (⟨st.env ++ after, st.mem⟩ : St) =
      (bindArgs params args st).map (fun next => (⟨next.env ++ after, next.mem⟩ : St)) := by
  have hs := bindArgsFrame (#[] : Array Value) after st params args room dstsRoom
  have hmap : (params.map (fun p : ValId × Ty => ((#[] : Array Value).size + p.1, p.2))) = params := by
    have hid : (fun p : ValId × Ty => ((#[] : Array Value).size + p.1, p.2)) = id := by
      funext p; simp
    rw [hid]; exact List.map_id params
  have hmapA : (args.map (fun x : ValId => (#[] : Array Value).size + x)) = args := by
    have hid : (fun x : ValId => (#[] : Array Value).size + x) = id := by
      funext x; simp
    rw [hid]; exact List.map_id args
  rw [hmap, hmapA] at hs
  have emb : ∀ (x : St), embed (#[] : Array Value) after x =
      (⟨x.env ++ after, x.mem⟩ : St) := by
    intro x; simp [embed]
  rw [show Option.map (embed (#[] : Array Value) after)
      = Option.map (fun next => (⟨next.env ++ after, next.mem⟩ : St)) from by
    funext o; cases o <;> simp [emb]] at hs
  simpa only [emb] using hs

/-! ## Block-level slot bounds and parameter binding under appended frames -/

/-- Every slot a call-free terminator names. -/
@[expose] public def termSlots : Terminator → List ValId
  | .jmp _ args => args
  | .brIf cond _ ya _ na => cond :: ya ++ na
  | .switch sel _ _ args => sel :: args
  | .ret vals => vals
  | .call .. | .callIndirect .. => []

/-- A terminator that neither calls nor dispatches indirectly. -/
@[expose] public def termCallFree : Terminator → Bool
  | .call .. | .callIndirect .. => false
  | _ => true

/-- Every slot named anywhere in a call-free function's blocks lies below `n`. -/
@[expose] public def SlotsBelow (blocks : Array Block) (n : Nat) : Bool :=
  blocks.all fun blk =>
    Smir.Relocate.fits n blk.body &&
    (blk.params.map Prod.fst).all (· < n) &&
    (termSlots blk.term).all (· < n) &&
    termCallFree blk.term

public theorem slotsBelow_of_mem (blocks : Array Block) (n : Nat)
    (below : SlotsBelow blocks n = true) (bid : BlockId) (b : Block)
    (found : blocks[bid]? = some b) :
    Smir.Relocate.fits n b.body = true ∧
    (b.params.map Prod.fst).all (· < n) = true ∧
    (termSlots b.term).all (· < n) = true ∧
    termCallFree b.term = true := by
  obtain ⟨hb, hv⟩ := Array.getElem?_eq_some_iff.mp found
  have h := (Array.all_iff_forall.mp below) bid hb ⟨Nat.zero_le _, hb⟩
  rw [hv] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- `bindParams` is prefix-stable: with all slots below `n` and the frame
exactly `n` wide, an appended suffix is carried through unchanged. -/
public theorem bindParams_append (blocks : Array Block) (n : Nat)
    (below : SlotsBelow blocks n = true) (bid : BlockId) (args : List ValId)
    (st : St) (after : Array Value) (room : st.env.size = n)
    (argsRoom : args.all (· < n) = true) :
    bindParams blocks bid args (⟨st.env ++ after, st.mem⟩ : St) =
      (bindParams blocks bid args st).map (fun next => (⟨next.env ++ after, next.mem⟩ : St)) := by
  cases hb : blocks[bid]? with
  | none => simp [bindParams, hb]
  | some b =>
    obtain ⟨_, hparams, _, _⟩ := slotsBelow_of_mem blocks n below bid b hb
    rw [← room] at hparams argsRoom
    simp only [bindParams, hb]
    exact bindArgs_append st after b.params args argsRoom hparams

end Revold.Theorems.Relocate
