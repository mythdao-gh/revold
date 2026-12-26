module

public import Revold.Fmir.InlineFunc
public import Revold.Theorems.Relocate
public import Revold.Theorems.Func
public import Revold.Theorems.TargetFuel
public import Revold.Theorems.Flatten
public import Revold.Theorems.InlineLeaf
public import Revold.Theorems.AcyclicFuel
public import Revold.Theorems.ModuleFuel
public import Revold.Theorems.BoundedPipeline

set_option autoImplicit false

namespace Revold.Theorems.InlineFunc

open Smir
open Fmir.InlineFunc (Site inspect lower shiftArm shiftTransfer emit transferTargets transferVals)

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

/-- A jump at an explicit arm binds its arguments inside the private frame.
`params` are the arm's parameters *before* shifting, so the fact applies both
to a callee's own arm and to the caller's landing arm. -/
public theorem jumpArm (arms : Array Fmir.Arm) (before after : Array Value)
    (dst : BlockId) (jargs : List ValId) (next bound : St)
    (params : List (ValId × Ty)) (a : Fmir.Arm)
    (found : arms[dst]? = some a)
    (shifted : a.params = params.map (fun q => (before.size + q.1, q.2)))
    (room : jargs.all (fun v => v < next.env.size) = true)
    (paramsRoom : (params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs params jargs next = some bound) :
    Fmir.jump arms dst (jargs.map (before.size + ·)) (Relocate.embed before after next) =
      .next dst (Relocate.embed before after bound) := by
  unfold Fmir.jump
  rw [found]
  simp only [Option.bind_some]
  rw [shifted]
  have bridge := Relocate.bindArgsFrame before after next params jargs room paramsRoom
  rw [bridge, boundArgs]
  rfl

/-- A relocated jump to a callee block lands on the corresponding shifted arm. -/
public theorem jumpShift (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (jargs : List ValId) (next bound : St)
    (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (room : jargs.all (fun v => v < next.env.size) = true)
    (paramsRoom : (a.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs a.params jargs next = some bound) :
    Fmir.jump (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (jargs.map (before.size + ·)) (Relocate.embed before after next) =
      .next (1 + dst) (Relocate.embed before after bound) := by
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  have lookup : (emit p 0 before.size landing [] [] [] #[] []).arms[dst + 1]? =
      some (shiftArm before.size 1 landing a) :=
    armAt p 0 before.size landing [] [] [] #[] [] dst a found
  exact jumpArm _ before after (dst + 1) jargs next bound a.params _
    lookup rfl room paramsRoom boundArgs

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

/-- A spliced callee arm that returns jumps to the landing arm, binding the
caller's destinations from the callee's private result slots. A return becomes
a jump to the caller's continuation, not a return from the dispatcher. -/
public theorem stepShiftRet (before after : Array Value) (p : Fmir.Program)
    (dst : BlockId) (callee next bound : St) (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (reads : vals.all (· < next.env.size) = true)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length)
    (tyMatch : (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types)
    (boundArgs : Smir.bindDsts ⟨before, next.mem⟩ dsts
      (vals.map (fun id => next.env[id]?.getD (.i32 0))) = some bound) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (p.arms.size + 1) (Relocate.embed bound.env after next) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  unfold Fmir.jump
  rw [Fmir.InlineFunc.emit_landing p before.size before.size (p.arms.size + 1) [] dsts types cont results]
  simp only [Option.bind_some]
  rw [Relocate.bindResults before after next vals dsts types reads room unique arity]
  rw [ite_eq_left tyMatch, boundArgs]
  rfl

/-- A spliced callee arm ending in `jump` takes the relocated edge, binding the
destination block's parameters inside the frame. -/
public theorem stepShiftJump (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst target : BlockId) (callee next bound : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a) (targetFound : p.arms[target]? = some b)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (jargs : List ValId) (transferEq : a.transfer = .jump target jargs)
    (room : jargs.all (· < next.env.size) = true)
    (paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs b.params jargs next = some bound) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + target) (Relocate.embed before after bound) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  exact jumpShift before after p landing target jargs next bound b targetFound room paramsRoom boundArgs


/-- A spliced callee arm ending in a conditional branch reads the private
condition, so it takes the same edge as the callee's own branch. -/
public theorem stepShiftBranch (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (callee next bound : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (truthy : next.env[cond]? = some (.i32 1))
    (targetFound : p.arms[yes]? = some b)
    (jroom : ya.all (· < next.env.size) = true)
    (paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs b.params ya next = some bound) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + yes) (Relocate.embed before after bound) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  rw [Relocate.readSlot before after next cond room, truthy]
  exact jumpShift before after p landing yes ya next bound b targetFound jroom paramsRoom boundArgs


/-- A spliced callee arm ending in a switch reads the private scrutinee and
takes the relocated target. -/
public theorem stepShiftSwitch (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (callee next bound : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (sel : ValId) (targets : Array BlockId) (fallback : BlockId) (sargs : List ValId)
    (transferEq : a.transfer = .select sel targets fallback sargs)
    (room : sel < next.env.size)
    (c : UInt32) (read : next.env[sel]? = some (.i32 c))
    (targetFound : p.arms[targets[c.toNat]?.getD fallback]? = some b)
    (jroom : sargs.all (· < next.env.size) = true)
    (paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs b.params sargs next = some bound) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + targets[c.toNat]?.getD fallback) (Relocate.embed before after bound) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  rw [Relocate.readSlot before after next sel room, read]
  have targetIdx : (targets.map (fun x => 1 + x))[c.toNat]?.getD (1 + fallback) =
      1 + (targets[c.toNat]?.getD fallback) := by
    rw [Array.getElem?_map]
    cases h : targets[c.toNat]? with
    | none => simp
    | some v => simp
  simp only [targetIdx]
  exact jumpShift before after p landing (targets[c.toNat]?.getD fallback) sargs next bound b
    targetFound jroom paramsRoom boundArgs


/-- Every callee arm is well formed: private slots, in-frame transfer operands,
and duplicate-free parameters. -/
public structure Good (p : Fmir.Program) : Prop where
  ops : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    Smir.Relocate.fits p.nVals a.ops = true
  params : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    (a.params.map Prod.fst).Nodup ∧ (a.params.map Prod.fst).all (· < p.nVals) = true
  transferRoom : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    (Fmir.InlineFunc.transferVals a.transfer).all (· < p.nVals) = true


/-- Caller code lives in the prefix of an embedded state, so running it leaves
the appended callee frame untouched. -/
public theorem runInstrsPrefix (st next : St) (past : Array Value) (ops : Array Instr)
    (fits : Smir.Relocate.fits st.env.size ops = true)
    (ran : runInstrsFrom st ops 0 = .ok next) :
    runInstrsFrom ⟨st.env ++ past, st.mem⟩ ops 0 = .ok ⟨next.env ++ past, next.mem⟩ := by
  have h := Relocate.runInstrs #[] past ops st (by simpa using fits)
  have idmap : Smir.Relocate.instr (#[] : Array Value).size = id :=
    funext Relocate.instr_zero
  rw [idmap, Array.map_id] at h
  simp only [Relocate.embed, Array.empty_append] at h
  rw [h, ran]
  simp only [Except.map, Relocate.embed, Array.empty_append]


/-- Binding relocated parameters from *caller-side* arguments: the argument
ids are read from the caller prefix unchanged, while the parameter slots are
relocated into the private frame. This is what the dispatch arm does. -/
public theorem bindArgsPrefix (before after : Array Value) (frame : St)
    (params : List (ValId × Ty)) (args : List ValId)
    (room : args.all (· < before.size) = true)
    (frameRoom : (params.map Prod.fst).all (· < frame.env.size) = true) :
    Smir.bindArgs (params.map (fun p => (before.size + p.1, p.2))) args
        (Relocate.embed before after frame) =
      let vals := args.map (fun id => before[id]?.getD (.i32 0))
      if vals.map Value.ty = params.map Prod.snd ∧ (params.map Prod.fst).Nodup then
        (Smir.bindDsts frame (params.map Prod.fst) vals).map (Relocate.embed before after)
      else none := by
  have read : args.mapM (fun id => (Relocate.embed before after frame).env[id]?) =
      args.mapM (fun id => before[id]?) := by
    simp only [Relocate.embed, Array.append_assoc]
    exact Relocate.readPrefix ⟨before, frame.mem⟩ (frame.env ++ after) args room
  have selfReads := Relocate.readsSelf ⟨before, frame.mem⟩ args room
  have tyEq : ((params.map (fun p => (before.size + p.1, p.2))).map Prod.snd) = params.map Prod.snd := by
    simp
  have fstEq : ((params.map (fun p => (before.size + p.1, p.2))).map Prod.fst) =
      (params.map Prod.fst).map (before.size + ·) := by simp
  have condEq : ((params.map Prod.fst).map (before.size + ·)).Nodup = (params.map Prod.fst).Nodup :=
    Relocate.checkShift before.size (params.map Prod.fst)
  simp only [Smir.bindArgs, read, selfReads, tyEq, fstEq, Bind.bind, Option.bind, condEq]
  by_cases ok : List.map Value.ty
        (List.map (fun id => before[id]?.getD (Value.i32 0)) args) = params.map Prod.snd ∧
      (params.map Prod.fst).Nodup
  · rw [ite_eq_left ok, ite_eq_left ok]
    exact Relocate.bindFrame before after frame (params.map Prod.fst)
      (List.map (fun id => before[id]?.getD (Value.i32 0)) args) frameRoom
  · rw [ite_eq_right ok, ite_eq_right ok]


/-- The dispatch arm enters the callee's relocated entry. It reads its
arguments from the caller prefix (unshifted, hence `bindArgsPrefix`) and binds
them into the shifted entry parameters inside the private frame. -/
public theorem enterStep (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (ldsts : List ValId) (ltypes : List Ty) (lcont : Array Instr)
    (lresults : List ValId)
    (caller : St) (args : List ValId) (entry : Fmir.Arm) (params : List (ValId × Ty))
    (entryFound : p.arms[p.entry]? = some entry) (entryParams : entry.params = params)
    (room : args.all (· < before.size) = true)
    (frameRoom : (params.map Prod.fst).all (· < caller.env.size) = true) :
    Fmir.step (emit p before.size before.size landing args ldsts ltypes lcont lresults).arms 0
        (Relocate.embed before after caller) =
      let vals := args.map (fun id => before[id]?.getD (.i32 0))
      if vals.map Value.ty = params.map Prod.snd ∧ (params.map Prod.fst).Nodup then
        match Smir.bindDsts caller (params.map Prod.fst) vals with
        | some bound => .next (1 + p.entry) (Relocate.embed before after bound)
        | none => .trap .unreachable
      else .trap .unreachable := by
  have dispatch := Fmir.InlineFunc.emit_entry p before.size before.size landing args ldsts
    ltypes lcont lresults
  unfold Fmir.step
  rw [dispatch]
  simp only [Cfg.runInstrsFrom_zero, StraightLine.execFrom]
  rw [show 1 + p.entry = p.entry + 1 from Nat.add_comm 1 p.entry]
  unfold Fmir.jump
  rw [armAt p before.size before.size landing args ldsts ltypes lcont lresults
    p.entry entry entryFound]
  simp only [Option.bind_some]
  have shiftParams : (shiftArm before.size 1 landing entry).params =
      params.map (fun q => (before.size + q.1, q.2)) := by
    show entry.params.map (fun q => (before.size + q.1, q.2)) = _
    rw [entryParams]
  rw [shiftParams]
  rw [bindArgsPrefix before after caller params args room frameRoom]
  by_cases ok : (args.map (fun id => before[id]?.getD (.i32 0))).map Value.ty = params.map Prod.snd ∧
      (params.map Prod.fst).Nodup
  · rw [ite_eq_left ok, ite_eq_left ok]
    cases Smir.bindDsts caller (params.map Prod.fst)
        (args.map (fun id => before[id]?.getD (.i32 0))) <;> rfl
  · rw [ite_eq_right ok, ite_eq_right ok]


/-- Reading caller-prefix slots ignores the appended frame, including the
default used for `ret` operands. -/
public theorem readPrefixValues (before after : Array Value) (st : St) (ids : List ValId)
    (checked : ids.all (· < before.size) = true) :
    ids.map (fun id => (Relocate.embed before after st).env[id]?.getD (.i32 0)) =
      ids.map (fun id => before[id]?.getD (.i32 0)) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    have outer : id < (before ++ st.env).size := by
      rw [Array.size_append]
      exact Nat.lt_of_lt_of_le checked.1 (Nat.le_add_right ..)
    have head : (Relocate.embed before after st).env[id]? = before[id]? := by
      simp only [Relocate.embed]
      rw [Array.getElem?_append_left outer, Array.getElem?_append_left checked.1]
    simp only [List.map_cons, head, ih checked.2]


/-- Running caller code in the prefix of a frame: the appended suffix is
carried through unchanged, for both success and failure. -/
public theorem runInstrsPrefixMap (st : St) (past : Array Value) (ops : Array Instr)
    (fits : Smir.Relocate.fits st.env.size ops = true) :
    runInstrsFrom ⟨st.env ++ past, st.mem⟩ ops 0 =
      (runInstrsFrom st ops 0).map (fun next => ⟨next.env ++ past, next.mem⟩) := by
  have h := Relocate.runInstrs #[] past ops st (by simpa using fits)
  have idmap : Smir.Relocate.instr (#[] : Array Value).size = id :=
    funext Relocate.instr_zero
  rw [idmap, Array.map_id] at h
  have key : (fun next => (⟨next.env ++ past, next.mem⟩ : St)) = Relocate.embed #[] past := by
    funext next
    simp only [Relocate.embed, Array.empty_append]
  rw [← key] at h
  exact h

/-- Reading in-bounds slots of a prefix ignores the appended suffix, including
the default used for an absent operand. -/
public theorem readPrefixDrop (before after : Array Value) (ids : List ValId) (d : Value)
    (checked : ids.all (· < before.size) = true) :
    ids.map (fun id => (before ++ after)[id]?.getD d) =
      ids.map (fun id => before[id]?.getD d) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    simp only [List.map_cons, Array.getElem?_append_left checked.1, ih checked.2]

/-- The landing arm is caller code: it runs the caller's continuation against
the caller prefix of the frame and returns the caller's result slots. -/
public theorem landingStep (p : Fmir.Program) (eargs : List ValId) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId)
    (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true)
    (resultRoom : results.all (· < pre.env.size) = true) :
    Fmir.step (emit p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts types cont results).arms
        (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      match runInstrsFrom pre cont 0 with
      | .error t => .trap t
      | .ok next => .ret (results.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  unfold Fmir.step
  rw [Fmir.InlineFunc.emit_landing p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts types
    cont results]
  dsimp only
  rw [runInstrsPrefixMap pre past cont fits]
  cases ran : runInstrsFrom pre cont 0 with
  | error t => rfl
  | ok next =>
    simp only [Except.map]
    have size := Relocate.runInstrs_size cont pre next ran
    have room : results.all (· < next.env.size) = true := by rwa [size]
    rw [readPrefixDrop next.env past results (.i32 0) room]


/-- `emitWith` keeps the callee's arms at `i + 1`, like `armAt` does for
`emit`. -/
public theorem armAtWith (p : Fmir.Program) (callerSlots base landing : Nat)
    (args : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (transfer : Fmir.Transfer) (i : Nat) (arm : Fmir.Arm) (found : p.arms[i]? = some arm) :
    (Fmir.InlineFunc.emitWith p callerSlots base landing args dsts types cont transfer).arms[
        i + 1]? =
      some (shiftArm base 1 landing arm) := by
  show (((#[⟨[], #[], Fmir.Transfer.jump (1 + p.entry) args⟩] ++
      p.arms.map (shiftArm base 1 landing)) ++
      #[⟨dsts.zip types, cont, transfer⟩] : Array Fmir.Arm))[i + 1]? = _
  have bound : i < p.arms.size := (Array.getElem?_eq_some_iff.mp found).1
  rw [Array.getElem?_append_left (by
    simp only [Array.size_append, Array.size_map, Array.size_singleton]
    omega)]
  rw [Array.getElem?_append_right (by
    simp only [Array.size_singleton]
    omega)]
  rw [Array.size_singleton, Nat.add_sub_cancel, Array.getElem?_map, found]
  rfl

/-- `emitWith` arm regions: dispatch, a shifted callee arm, or the landing arm. -/
public theorem emitWith_region (p : Fmir.Program) (cs landing : Nat) (args : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (transfer : Fmir.Transfer)
    (i : Nat) (a : Fmir.Arm)
    (found : (Fmir.InlineFunc.emitWith p cs cs landing args dsts types cont transfer).arms[i]? =
      some a) :
    (i = 0 ∧ a = ⟨[], #[], .jump (1 + p.entry) args⟩) ∨
    (∃ (j : Nat) (b : Fmir.Arm), p.arms[j]? = some b ∧ i = j + 1 ∧
      a = shiftArm cs 1 landing b) ∨
    (i = p.arms.size + 1 ∧ a = ⟨dsts.zip types, cont, transfer⟩) := by
  have size : (Fmir.InlineFunc.emitWith p cs cs landing args dsts types cont transfer).arms.size =
      p.arms.size + 2 := by
    unfold Fmir.InlineFunc.emitWith; simp; omega
  have bound : i < p.arms.size + 2 := by
    rw [← size]; exact (Array.getElem?_eq_some_iff.mp found).1
  by_cases h0 : i = 0
  · left
    refine ⟨h0, ?_⟩
    subst h0
    have e := Fmir.InlineFunc.emitWith_entry p cs cs landing args dsts types cont transfer
    rw [e] at found
    exact (Option.some.inj found).symm
  · by_cases hlast : i = p.arms.size + 1
    · right; right
      refine ⟨hlast, ?_⟩
      subst hlast
      have e := Fmir.InlineFunc.emitWith_landing p cs cs landing args dsts types cont transfer
      rw [e] at found
      exact (Option.some.inj found).symm
    · right; left
      have hj : i - 1 < p.arms.size := by omega
      refine ⟨i - 1, p.arms[i - 1]'hj, Array.getElem?_eq_getElem hj, by omega, ?_⟩
      have e := armAtWith p cs cs landing args dsts types cont transfer (i - 1) (p.arms[i - 1]'hj)
        (Array.getElem?_eq_getElem hj)
      have hidx : i - 1 + 1 = i := by omega
      rw [hidx] at e
      rw [e] at found
      exact (Option.some.inj found).symm

/-- A landing arm whose transfer is a jump: the continuation runs against the
caller prefix and the resulting state (still carrying the suffix) is the target
of a jump. This is what a *chain* of call sites needs — the landing arm hands
control to the next dispatch segment instead of returning. -/
public theorem landingJumpStep (p : Fmir.Program) (eargs : List ValId) (dsts : List ValId)
    (types : List Ty) (cont : Array Instr) (dst : BlockId) (jargs : List ValId)
    (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true) :
    Fmir.step (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
        types cont (.jump dst jargs)).arms
        (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      match runInstrsFrom pre cont 0 with
      | .error t => .trap t
      | .ok next =>
        match (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
            types cont (.jump dst jargs)).arms[dst]? with
        | none => .trap .unreachable
        | some arm =>
          match Smir.bindArgs arm.params jargs (⟨next.env ++ past, next.mem⟩ : St) with
          | none => .trap .unreachable
          | some bound => .next dst bound := by
  unfold Fmir.step
  rw [Fmir.InlineFunc.emitWith_landing p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
    types cont (.jump dst jargs)]
  dsimp only
  rw [runInstrsPrefixMap pre past cont fits]
  cases ran : runInstrsFrom pre cont 0 with
  | error t => rfl
  | ok next =>
    simp only [Except.map]
    unfold Fmir.jump
    cases h : (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
        types cont (.jump dst jargs)).arms[dst]? with
    | none => rfl
    | some arm =>
      simp only [Option.bind_some]
      cases Smir.bindArgs arm.params jargs (⟨next.env ++ past, next.mem⟩ : St) with
      | none => rfl
      | some bound => rfl

/-- The form a *chain* uses: when the continuation succeeds, the landing arm's
jump target exists, and its parameters accept the jump arguments, the landing
arm steps to that target with the bound state — so control continues into the
next dispatch segment. -/
public theorem landingJumpNext (p : Fmir.Program) (eargs : List ValId) (dsts : List ValId)
    (types : List Ty) (cont : Array Instr) (dst : BlockId) (jargs : List ValId)
    (pre : St) (past : Array Value) (next : St) (arm : Fmir.Arm) (bound : St)
    (fits : Smir.Relocate.fits pre.env.size cont = true)
    (ran : runInstrsFrom pre cont 0 = .ok next)
    (targetFound : (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs
        dsts types cont (.jump dst jargs)).arms[dst]? = some arm)
    (bindOk : Smir.bindArgs arm.params jargs (⟨next.env ++ past, next.mem⟩ : St) = some bound) :
    Fmir.step (Fmir.InlineFunc.emitWith p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts
        types cont (.jump dst jargs)).arms
        (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      .next dst bound := by
  rw [landingJumpStep p eargs dsts types cont dst jargs pre past fits]
  simp only [ran, targetFound, bindOk]

/-- The returning case as a conditional: the landing jump fires only when the
callee's result types match `types`, and a mismatch traps. This mirrors the
type check in `execCall`, so the run correspondence can case on it. -/
public theorem stepShiftRetIte (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dst : BlockId) (callee next : St) (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (reads : vals.all (· < next.env.size) = true)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      if (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types then
        match Smir.bindDsts ⟨before, next.mem⟩ dsts
            (vals.map (fun id => next.env[id]?.getD (.i32 0))) with
        | some bound => .next (p.arms.size + 1) (Relocate.embed bound.env after next)
        | none => .trap .unreachable
      else .trap .unreachable := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  unfold Fmir.jump
  rw [Fmir.InlineFunc.emit_landing p before.size before.size (p.arms.size + 1) eargs dsts types cont results]
  simp only [Option.bind_some]
  rw [Relocate.bindResults before after next vals dsts types reads room unique arity]
  by_cases typed : (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types
  · rw [ite_eq_left typed, ite_eq_left typed]
    cases Smir.bindDsts (⟨before, next.mem⟩ : St) dsts
        (vals.map (fun id => next.env[id]?.getD (.i32 0))) <;> rfl
  · rw [ite_eq_right typed, ite_eq_right typed]

/-- A spliced branch whose condition is a nonzero `i32` takes the relocated
`yes` edge. Unlike `stepShiftBranch`, the condition value is arbitrary. -/
public theorem stepShiftBranchTrue (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (callee next bound : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (c : UInt32) (read : next.env[cond]? = some (.i32 c)) (nz : (c != 0) = true)
    (targetFound : p.arms[yes]? = some b)
    (jroom : ya.all (· < next.env.size) = true)
    (paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs b.params ya next = some bound) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + yes) (Relocate.embed before after bound) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  rw [Relocate.readSlot before after next cond room, read]
  simp only [nz, ite_true]
  exact jumpShift before after p landing yes ya next bound b targetFound jroom paramsRoom boundArgs

/-- A spliced branch whose condition is zero takes the relocated `no` edge. -/
public theorem stepShiftBranchFalse (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dst : BlockId) (callee next bound : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (c : UInt32) (read : next.env[cond]? = some (.i32 c)) (z : (c != 0) = false)
    (targetFound : p.arms[no]? = some b)
    (jroom : na.all (· < next.env.size) = true)
    (paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs b.params na next = some bound) :
    Fmir.step (emit p 0 before.size landing [] [] [] #[] []).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + no) (Relocate.embed before after bound) := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p 0 before.size landing [] [] [] #[] [] dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  rw [Relocate.readSlot before after next cond room, read]
  simp only [z, Bool.false_eq_true, ite_false]
  exact jumpShift before after p landing no na next bound b targetFound jroom paramsRoom boundArgs


/-- Writing a list of slots never resizes the environment. -/
public theorem foldl_set_size (writes : List (ValId × Value)) (env : Array Value) :
    (writes.foldl (fun (a : Array Value) p => a.setIfInBounds p.1 p.2) env).size = env.size := by
  induction writes generalizing env with
  | nil => rfl
  | cons w rest ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

/-- Binding destinations preserves the frame size, on success. -/
public theorem bindDsts_size (st : St) (dsts : List ValId) (vals : List Value) (bound : St)
    (h : Smir.bindDsts st dsts vals = some bound) : bound.env.size = st.env.size := by
  unfold Smir.bindDsts at h
  split at h
  · cases h
    exact foldl_set_size (dsts.zip vals) st.env
  · contradiction

/-- Binding parameters preserves the frame size, on success. -/
public theorem bindArgs_size (params : List (ValId × Ty)) (args : List ValId)
    (st bound : St) (h : Smir.bindArgs params args st = some bound) :
    bound.env.size = st.env.size := by
  unfold Smir.bindArgs at h
  cases hm : args.mapM (fun id => st.env[id]?) with
  | none =>
    simp only [hm, Bind.bind, Option.bind] at h
    contradiction
  | some vals =>
    simp only [hm, Bind.bind, Option.bind] at h
    split at h
    · exact bindDsts_size _ _ _ _ h
    · contradiction


/-- A jump whose argument binding fails traps, exactly as the source edge does.
The trap is raised before any destination is written. -/
public theorem jumpArmNone (arms : Array Fmir.Arm) (before after : Array Value)
    (dst : BlockId) (jargs : List ValId) (next : St)
    (params : List (ValId × Ty)) (a : Fmir.Arm)
    (found : arms[dst]? = some a)
    (shifted : a.params = params.map (fun q => (before.size + q.1, q.2)))
    (room : jargs.all (· < next.env.size) = true)
    (paramsRoom : (params.map Prod.fst).all (· < next.env.size) = true)
    (failed : Smir.bindArgs params jargs next = none) :
    Fmir.jump arms dst (jargs.map (before.size + ·)) (Relocate.embed before after next) =
      .trap .unreachable := by
  unfold Fmir.jump
  rw [found]
  simp only [Option.bind_some]
  rw [shifted]
  have bridge := Relocate.bindArgsFrame before after next params jargs room paramsRoom
  rw [bridge, failed]
  rfl

/-- Relocated jump to a callee block, for any spliced program shape: the
caller's landing arm contents do not affect a callee edge. -/
public theorem jumpShiftGen (before after : Array Value) (p : Fmir.Program) (landing cs : Nat)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (dst : BlockId) (jargs : List ValId) (next bound : St)
    (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (room : jargs.all (· < next.env.size) = true)
    (paramsRoom : (a.params.map Prod.fst).all (· < next.env.size) = true)
    (boundArgs : Smir.bindArgs a.params jargs next = some bound) :
    Fmir.jump (emit p cs before.size landing eargs dsts types cont results).arms (1 + dst)
        (jargs.map (before.size + ·)) (Relocate.embed before after next) =
      .next (1 + dst) (Relocate.embed before after bound) := by
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  exact jumpArm _ before after (dst + 1) jargs next bound a.params _
    (armAt p cs before.size landing eargs dsts types cont results dst a found) rfl room paramsRoom boundArgs

/-- The trapping counterpart of `jumpShiftGen`. -/
public theorem jumpShiftGenNone (before after : Array Value) (p : Fmir.Program) (landing cs : Nat)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (dst : BlockId) (jargs : List ValId) (next : St)
    (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (room : jargs.all (· < next.env.size) = true)
    (paramsRoom : (a.params.map Prod.fst).all (· < next.env.size) = true)
    (failed : Smir.bindArgs a.params jargs next = none) :
    Fmir.jump (emit p cs before.size landing eargs dsts types cont results).arms (1 + dst)
        (jargs.map (before.size + ·)) (Relocate.embed before after next) = .trap .unreachable := by
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  exact jumpArmNone _ before after (dst + 1) jargs next a.params _
    (armAt p cs before.size landing eargs dsts types cont results dst a found) rfl room paramsRoom failed


/-- One spliced step mirrors the callee's own FMIR step. Edges shift by one and
embed the state; traps pass through. Returns are handled separately. -/
@[expose] public def Rel (before after : Array Value) : Fmir.Step → Fmir.Step → Prop
  | .next dst' st', .next dst st => dst' = 1 + dst ∧ st' = Relocate.embed before after st
  | .trap t', .trap t => t' = t
  | _, _ => False

/-- A callee `jump` step, taken or trapping, corresponds to the spliced step. -/
public theorem stepRelJump (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (target : BlockId) (jargs : List ValId) (transferEq : a.transfer = .jump target jargs)
    (targetFound : p.arms[target]? = some b) :
    Rel before after
      (Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee))
      (Fmir.step p.arms dst callee) := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  -- Room facts, from `Good` and the callee's own run size.
  have jroomC : jargs.all (· < callee.env.size) = true := by
    have t : jargs.all (· < p.nVals) = true :=
      good.transferRoom dst ⟨params, ops, .jump target jargs⟩ found
    rw [← size] at t
    exact t
  have paramsRoomC : (b.params.map Prod.fst).all (· < callee.env.size) = true := by
    have t := (good.params target b targetFound).2
    rw [← size] at t
    exact t
  have jroom : jargs.all (· < next.env.size) = true := by rw [nextSize]; exact jroomC
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    rw [nextSize]; exact paramsRoomC
  -- The callee's own step.
  have calleeStep : Fmir.step p.arms dst callee =
      match Smir.bindArgs b.params jargs next with
      | some bound => Fmir.Step.next target bound
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [found]
    dsimp only
    rw [ran]
    dsimp only
    unfold Fmir.jump
    rw [targetFound]
    simp only [Option.bind_some]
    rfl
  -- The spliced step, matching on the same binding.
  have splicedStep :
      Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      match Smir.bindArgs b.params jargs next with
      | some bound => Fmir.Step.next (1 + target) (Relocate.embed before after bound)
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size landing [] dsts types cont results dst
      ⟨params, ops, .jump target jargs⟩ found]
    dsimp only
    simp only [shiftArm, shiftTransfer]
    rw [bodyShift before after callee ⟨params, ops, .jump target jargs⟩ fits, ran]
    dsimp only [Except.map]
    unfold Fmir.jump
    cases hb : Smir.bindArgs b.params jargs next with
    | none =>
      exact jumpShiftGenNone before after p landing before.size [] dsts types cont results target
        jargs next b targetFound jroom paramsRoom hb
    | some bound =>
      exact jumpShiftGen before after p landing before.size [] dsts types cont results target jargs
        next bound b targetFound jroom paramsRoom hb
  rw [splicedStep, calleeStep]
  cases Smir.bindArgs b.params jargs next with
  | none => simp only [Rel]
  | some bound => simp only [Rel, and_self]


/-- The spliced arm at `1 + dst` runs the relocated body. -/
public theorem splicedBody (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (dst : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next) :
    (emit p before.size before.size landing [] dsts types cont results).arms[1 + dst]? =
        some (shiftArm before.size 1 landing a) ∧
      runInstrsFrom (Relocate.embed before after callee)
        (shiftArm before.size 1 landing a).ops 0 = .ok (Relocate.embed before after next) := by
  refine ⟨?_, ?_⟩
  · rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    exact armAt p before.size before.size landing [] dsts types cont results dst a found
  · have h := bodyShift before after callee a fits
    simp only [shiftArm]
    rw [h, ran]
    rfl


/-- The explicit shape of a shifted branch arm. Proved by `rfl`, so it is safe
to rewrite with and makes the transfer match reduce concretely. -/
public theorem shiftArmBranch (before landing : Nat) (params : List (ValId × Ty))
    (ops : Array Instr) (cond : ValId) (yes no : BlockId) (ya na : List ValId) :
    shiftArm before 1 landing ⟨params, ops, .branch cond yes ya no na⟩ =
      ⟨params.map (fun q => (before + q.1, q.2)), ops.map (Smir.Relocate.instr before),
        .branch (before + cond) (1 + yes) (ya.map (before + ·))
          (1 + no) (na.map (before + ·))⟩ := rfl

/-- A callee branch step corresponds to the spliced step, in whichever
direction the condition sends it. -/
public theorem stepRelBranch (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (c : UInt32) (read : next.env[cond]? = some (.i32 c))
    (targetFound : p.arms[if (c != 0) = true then yes else no]? = some b) :
    Rel before after
      (Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee))
      (Fmir.step p.arms dst callee) := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have allVals : (cond :: (ya ++ na)).all (· < p.nVals) = true := by
    have t := good.transferRoom dst ⟨params, ops, .branch cond yes ya no na⟩ found
    simpa [Fmir.InlineFunc.transferVals] using t
  have valsRoom : (cond :: (ya ++ na)).all (· < next.env.size) = true := by
    rw [nextSize, size]; exact allVals
  have yaRoom : ya.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by
        simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hi))
  have naRoom : na.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by
        simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hi))
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    have t := (good.params _ b targetFound).2
    rw [nextSize, size]; exact t
  -- The spliced arm, in explicit form.
  have armEq : (emit p before.size before.size landing [] dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .branch (before.size + cond) (1 + yes) (ya.map (before.size + ·))
          (1 + no) (na.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size landing [] dsts types cont results dst
      ⟨params, ops, .branch cond yes ya no na⟩ found]
    exact congrArg (some ·) (shiftArmBranch before.size landing params ops cond yes no ya na)
  have bodyRun : runInstrsFrom (Relocate.embed before after callee)
      (ops.map (Smir.Relocate.instr before.size)) 0 = .ok (Relocate.embed before after next) := by
    have h := bodyShift before after callee ⟨params, ops, .branch cond yes ya no na⟩ fits
    simp only at h
    rw [h, ran]
    rfl
  have condRead : (Relocate.embed before after next).env[before.size + cond]? = some (.i32 c) := by
    rw [Relocate.readSlot before after next cond room, read]
  have calleeStep : Fmir.step p.arms dst callee =
      match Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
      | some bound => Fmir.Step.next (if (c != 0) = true then yes else no) bound
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [found]
    dsimp only
    rw [ran]
    dsimp only
    rw [read]
    by_cases h : (c != 0) = true
    · have f : p.arms[yes]? = some b := by rw [h] at targetFound; simpa using targetFound
      simp only [h, ite_true]
      unfold Fmir.jump
      rw [f]
      simp only [Option.bind_some]
      rfl
    · have z : (c != 0) = false := Bool.eq_false_iff.mpr h
      have f : p.arms[no]? = some b := by rw [z] at targetFound; simpa using targetFound
      simp only [z, Bool.false_eq_true, ite_false]
      unfold Fmir.jump
      rw [f]
      simp only [Option.bind_some]
      rfl
  have splicedStep :
      Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      match Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
      | some bound => Fmir.Step.next (1 + (if (c != 0) = true then yes else no))
          (Relocate.embed before after bound)
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [armEq]
    dsimp only
    rw [bodyRun]
    dsimp only
    rw [condRead]
    by_cases h : (c != 0) = true
    · have f : p.arms[yes]? = some b := by rw [h] at targetFound; simpa using targetFound
      simp only [h, ite_true]
      cases hb : Smir.bindArgs b.params ya next with
      | none =>
        have jn := jumpShiftGenNone before after p landing before.size [] dsts types cont results
          yes ya next b f yaRoom paramsRoom hb
        rw [jn]
      | some bound =>
        have js := jumpShiftGen before after p landing before.size [] dsts types cont results
          yes ya next bound b f yaRoom paramsRoom hb
        rw [js]
    · have z : (c != 0) = false := Bool.eq_false_iff.mpr h
      have f : p.arms[no]? = some b := by rw [z] at targetFound; simpa using targetFound
      simp only [z, Bool.false_eq_true, ite_false]
      cases hb : Smir.bindArgs b.params na next with
      | none =>
        have jn := jumpShiftGenNone before after p landing before.size [] dsts types cont results
          no na next b f naRoom paramsRoom hb
        rw [jn]
      | some bound =>
        have js := jumpShiftGen before after p landing before.size [] dsts types cont results
          no na next bound b f naRoom paramsRoom hb
        rw [js]
  rw [splicedStep, calleeStep]
  cases Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
  | none => simp only [Rel]
  | some bound => simp only [Rel, and_self]


/-- The explicit shape of a shifted switch arm. -/
public theorem shiftArmSelect (before landing : Nat) (params : List (ValId × Ty))
    (ops : Array Instr) (sel : ValId) (targets : Array BlockId) (fallback : BlockId)
    (sargs : List ValId) :
    shiftArm before 1 landing ⟨params, ops, .select sel targets fallback sargs⟩ =
      ⟨params.map (fun q => (before + q.1, q.2)), ops.map (Smir.Relocate.instr before),
        .select (before + sel) (targets.map (1 + ·)) (1 + fallback)
          (sargs.map (before + ·))⟩ := rfl

/-- A callee switch step corresponds to the spliced step: the relocated
targets are indexed by the same scrutinee value. -/
public theorem stepRelSelect (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (sel : ValId) (targets : Array BlockId) (fallback : BlockId) (sargs : List ValId)
    (transferEq : a.transfer = .select sel targets fallback sargs)
    (room : sel < next.env.size)
    (c : UInt32) (read : next.env[sel]? = some (.i32 c))
    (targetFound : p.arms[targets[c.toNat]?.getD fallback]? = some b) :
    Rel before after
      (Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee))
      (Fmir.step p.arms dst callee) := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have allVals : (sel :: sargs).all (· < p.nVals) = true := by
    have t := good.transferRoom dst ⟨params, ops, .select sel targets fallback sargs⟩ found
    simpa [Fmir.InlineFunc.transferVals] using t
  have valsRoom : (sel :: sargs).all (· < next.env.size) = true := by
    rw [nextSize, size]; exact allVals
  have sargsRoom : sargs.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by
        simp only [List.mem_cons]; exact Or.inr hi)
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    have t := (good.params _ b targetFound).2
    rw [nextSize, size]; exact t
  have armEq : (emit p before.size before.size landing [] dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .select (before.size + sel) (targets.map (1 + ·)) (1 + fallback)
          (sargs.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size landing [] dsts types cont results dst
      ⟨params, ops, .select sel targets fallback sargs⟩ found]
    exact congrArg (some ·) (shiftArmSelect before.size landing params ops sel targets fallback sargs)
  have bodyRun : runInstrsFrom (Relocate.embed before after callee)
      (ops.map (Smir.Relocate.instr before.size)) 0 = .ok (Relocate.embed before after next) := by
    have h := bodyShift before after callee ⟨params, ops, .select sel targets fallback sargs⟩ fits
    simp only at h
    rw [h, ran]
    rfl
  have selRead : (Relocate.embed before after next).env[before.size + sel]? = some (.i32 c) := by
    rw [Relocate.readSlot before after next sel room, read]
  have idx : (targets.map (fun x => 1 + x))[c.toNat]?.getD (1 + fallback) =
      1 + (targets[c.toNat]?.getD fallback) := by
    rw [Array.getElem?_map]
    cases h : targets[c.toNat]? with
    | none => simp
    | some v => simp
  have calleeStep : Fmir.step p.arms dst callee =
      match Smir.bindArgs b.params sargs next with
      | some bound => Fmir.Step.next (targets[c.toNat]?.getD fallback) bound
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [found]
    dsimp only
    rw [ran]
    dsimp only
    rw [read]
    simp only
    unfold Fmir.jump
    simp only [targetFound, Option.bind_some]
    rfl
  have splicedStep :
      Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      match Smir.bindArgs b.params sargs next with
      | some bound => Fmir.Step.next (1 + (targets[c.toNat]?.getD fallback))
          (Relocate.embed before after bound)
      | none => .trap .unreachable := by
    unfold Fmir.step
    rw [armEq]
    dsimp only
    rw [bodyRun]
    dsimp only
    rw [selRead]
    simp only [idx]
    cases hb : Smir.bindArgs b.params sargs next with
    | none =>
      have jn := jumpShiftGenNone before after p landing before.size [] dsts types cont results
        (targets[c.toNat]?.getD fallback) sargs next b targetFound sargsRoom paramsRoom hb
      rw [jn]
    | some bound =>
      have js := jumpShiftGen before after p landing before.size [] dsts types cont results
        (targets[c.toNat]?.getD fallback) sargs next bound b targetFound sargsRoom paramsRoom hb
      rw [js]
  rw [splicedStep, calleeStep]
  cases Smir.bindArgs b.params sargs next with
  | none => simp only [Rel]
  | some bound => simp only [Rel, and_self]


/-- `FromSmir.transfer` never produces a checked-indirect transfer: that form
comes only from the separate indirect-dispatch lowering. -/
public theorem transfer_noChecked (t : Smir.Terminator) (sel : ValId)
    (targets : Array (Except Trap BlockId)) (sargs : List ValId) :
    Fmir.FromSmir.transfer t ≠ .selectChecked sel targets sargs := by
  cases t <;> simp [Fmir.FromSmir.transfer]

/-- A spliced callee therefore contains no `selectChecked` arm, so the splice's
step correspondence needs only jump, branch, select and return. -/
public theorem lower_noChecked (f : Smir.Func) (p : Fmir.Program)
    (lowered : Fmir.FromSmir.lower f = some p)
    (i : Nat) (a : Fmir.Arm) (found : p.arms[i]? = some a)
    (sel : ValId) (targets : Array (Except Trap BlockId)) (sargs : List ValId) :
    a.transfer ≠ .selectChecked sel targets sargs := by
  intro heq
  unfold Fmir.FromSmir.lower at lowered
  split at lowered
  · cases lowered
    have h : (f.blocks.map Fmir.FromSmir.arm)[i]? = some a := found
    rw [Array.getElem?_map] at h
    cases hb : f.blocks[i]? with
    | none => rw [hb] at h; cases h
    | some blk =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact transfer_noChecked blk.term sel targets sargs heq
  · contradiction


/-- A callee return does not return from the spliced dispatcher: it diverts to
the caller's landing arm, which binds the caller's destinations from the
callee's private result slots and then runs the continuation. When the result
types do not match, both programs trap. -/
public theorem splicedReturn (before after : Array Value) (p : Fmir.Program)
    (landing : Nat) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId)
    (dst : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length)
    (reads : vals.all (· < next.env.size) = true)
    (landingAt : landing = p.arms.size + 1) :
    Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      if (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types then
        match Smir.bindDsts ⟨before, next.mem⟩ dsts
            (vals.map (fun id => next.env[id]?.getD (.i32 0))) with
        | some bound => .next landing (Relocate.embed bound.env after next)
        | none => .trap .unreachable
      else .trap .unreachable := by
  subst landingAt
  exact stepShiftRetIte before after p [] dst callee next a found fits ran vals transferEq
    dsts types cont results reads room unique arity


/-- Once the spliced program reaches its landing arm, any further tick budget
yields exactly the caller's continuation outcome. This is what makes the
landing step absorb the extra tick a spliced callee needs. -/
public theorem landingRun (p : Fmir.Program) (eargs : List ValId) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId) (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true)
    (resultRoom : results.all (· < pre.env.size) = true) :
    ∀ n : Nat,
      Fmir.run (Fmir.InlineFunc.emit p pre.env.size pre.env.size (p.arms.size + 1) eargs dsts types
          cont results).arms
        (n + 1) (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      match runInstrsFrom pre cont 0 with
      | .error t => .trap t
      | .ok next => .ret (results.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  intro n
  rw [Fmir.run, landingStep p eargs dsts types cont results pre past fits resultRoom]
  cases runInstrsFrom pre cont 0 with
  | error t => rfl
  | ok next => rfl


/-- A spliced callee contains no checked-indirect transfer. -/
@[expose] public def NoChecked (p : Fmir.Program) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    ∀ sel targets sargs, a.transfer ≠ .selectChecked sel targets sargs

/-- `Rel` in equation form, for a callee edge: the spliced step shifts the
target by one and embeds the successor state. -/
public theorem relNext {before after : Array Value} {s' : Fmir.Step} {dst : BlockId}
    {st : St} (h : Rel before after s' (.next dst st)) :
    s' = .next (1 + dst) (Relocate.embed before after st) := by
  cases s' with
  | next dst' st' =>
    simp only [Rel] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | ret v m => simp only [Rel] at h
  | trap t' => simp only [Rel] at h

/-- `Rel` in equation form, for a callee trap. -/
public theorem relTrap {before after : Array Value} {s' : Fmir.Step} {t : Trap}
    (h : Rel before after s' (.trap t)) : s' = .trap t := by
  cases s' with
  | next dst' st' => simp only [Rel] at h
  | ret v m => simp only [Rel] at h
  | trap t' =>
    simp only [Rel] at h
    subst h
    rfl


/-- A callee arm's outcomes that the splice must reproduce. -/
@[expose] public def noChecked (p : Fmir.Program) : Prop :=
  ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    ∀ sel targets sargs, a.transfer ≠ .selectChecked sel targets sargs

/-- Every callee step whose body succeeds and whose transfer is a `jump` maps
to a spliced step that jumps one block further, embedding the state. -/
public theorem jumpCase (before after : Array Value) (p : Fmir.Program) (landing : Nat)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (target : BlockId) (jargs : List ValId) (transferEq : a.transfer = .jump target jargs)
    (bound : St) (b : Fmir.Arm) (targetFound : p.arms[target]? = some b)
    (boundArgs : Smir.bindArgs b.params jargs next = some bound) :
    Fmir.step (emit p before.size before.size landing [] dsts types cont results).arms (1 + dst)
        (Relocate.embed before after callee) =
      .next (1 + target) (Relocate.embed before after bound) := by
  have cs : Fmir.step p.arms dst callee = .next target bound := by
    unfold Fmir.step
    rw [found]
    dsimp only
    rw [ran]
    simp only [transferEq, Fmir.jump, targetFound, Option.bind_some, boundArgs]
  have r := stepRelJump before after p landing dsts types cont results good dst callee next a b
    found fits ran size target jargs transferEq targetFound
  simp only [cs] at r
  exact relNext r


/-- Binding destinations keeps the memory unchanged. -/
public theorem bindDsts_mem (st : St) (dsts : List ValId) (vals : List Value) (bound : St)
    (h : Smir.bindDsts st dsts vals = some bound) : bound.mem = st.mem := by
  unfold Smir.bindDsts at h
  split at h
  · cases h
    rfl
  · contradiction

/-- The caller-side outcome of a finished callee return, once the results are
bound into the caller frame: run the continuation and return its values. -/
@[expose] public def portBound (cont : Array Instr) (results : List ValId) (bound : St) : Smir.Res :=
  match runInstrsFrom bound cont 0 with
  | .error t => .trap t
  | .ok next => .ret (results.map (fun id => next.env[id]?.getD (.i32 0))) next.mem

/-- Once the splice reaches the landing arm with the caller's destinations
bound, any remaining tick budget yields exactly the caller's continuation
outcome. This is the terminal step of the spliced run. -/
public theorem returnPort (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (vals : List Value) (mem : ByteArray) (bound : St)
    (boundArgs : Smir.bindDsts ⟨before, mem⟩ dsts vals = some bound)
    (fits : Smir.Relocate.fits bound.env.size cont = true)
    (resultRoom : results.all (· < bound.env.size) = true) (past : Array Value) (n : Nat) :
    Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (n + 1) (p.arms.size + 1) (⟨(bound.env ++ past) ++ after, mem⟩ : St) =
      portBound cont results bound := by
  have sz : bound.env.size = before.size :=
    (bindDsts_size ⟨before, mem⟩ dsts vals bound boundArgs)
  have memEq : bound.mem = mem := bindDsts_mem ⟨before, mem⟩ dsts vals bound boundArgs
  have h := landingRun p eargs dsts types cont results bound (past ++ after) fits resultRoom n
  rw [sz] at h
  rw [← memEq]
  rw [Array.append_assoc]
  rw [h]
  rfl


/-- Every callee `jump` step maps to a spliced step one block further, binding
the target's parameters inside the private frame. Stated as an equation on the
spliced step, matching on the same argument binding. -/
public theorem spliceJump (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (bid : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (target : BlockId) (jargs : List ValId) (transferEq : a.transfer = .jump target jargs)
    (b : Fmir.Arm) (targetFound : p.arms[target]? = some b) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Relocate.embed before after callee) =
      match Smir.bindArgs b.params jargs next with
      | some bound => .next (1 + target) (Relocate.embed before after bound)
      | none => .trap .unreachable := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have jroom : jargs.all (· < next.env.size) = true := by
    have t := good.transferRoom bid ⟨params, ops, .jump target jargs⟩ found
    simp only [Fmir.InlineFunc.transferVals] at t
    rw [nextSize, size]
    exact t
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    have t := (good.params target b targetFound).2
    rw [nextSize, size]
    exact t
  unfold Fmir.step
  rw [show 1 + bid = bid + 1 from Nat.add_comm 1 bid]
  rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results bid
    ⟨params, ops, .jump target jargs⟩ found]
  dsimp only
  simp only [shiftArm, shiftTransfer]
  rw [bodyShift before after callee ⟨params, ops, .jump target jargs⟩ fits, ran]
  dsimp only [Except.map]
  cases hb : Smir.bindArgs b.params jargs next with
  | none =>
    exact jumpShiftGenNone before after p (p.arms.size + 1) before.size eargs dsts types cont results
      target jargs next b targetFound jroom paramsRoom hb
  | some bound =>
    exact jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont results
      target jargs next bound b targetFound jroom paramsRoom hb


/-- A callee branch step, as an equation on the spliced step. The spliced
branch reads the relocated condition and takes the relocated edge, binding the
target's parameters inside the private frame. -/
public theorem branchCase (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (c : UInt32) (read : next.env[cond]? = some (.i32 c))
    (targetFound : p.arms[if (c != 0) = true then yes else no]? = some b) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) =
      match Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
      | some bound => .next (1 + (if (c != 0) = true then yes else no))
          (Relocate.embed before after bound)
      | none => .trap .unreachable := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have allVals : (cond :: (ya ++ na)).all (· < p.nVals) = true := by
    have t := good.transferRoom dst ⟨params, ops, .branch cond yes ya no na⟩ found
    simpa [Fmir.InlineFunc.transferVals] using t
  have valsRoom : (cond :: (ya ++ na)).all (· < next.env.size) = true := by
    rw [nextSize, size]; exact allVals
  have yaRoom : ya.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by
        simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hi))
  have naRoom : na.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by
        simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hi))
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    have t := (good.params _ b targetFound).2
    rw [nextSize, size]; exact t
  have armEq : (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .branch (before.size + cond) (1 + yes) (ya.map (before.size + ·))
          (1 + no) (na.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results dst
      ⟨params, ops, .branch cond yes ya no na⟩ found]
    exact congrArg (some ·) (shiftArmBranch before.size (p.arms.size + 1) params ops cond yes no ya na)
  have bodyRun : runInstrsFrom (Relocate.embed before after callee)
      (ops.map (Smir.Relocate.instr before.size)) 0 = .ok (Relocate.embed before after next) := by
    have h := bodyShift before after callee ⟨params, ops, .branch cond yes ya no na⟩ fits
    simp only at h
    rw [h, ran]
    rfl
  have condRead : (Relocate.embed before after next).env[before.size + cond]? = some (.i32 c) := by
    rw [Relocate.readSlot before after next cond room, read]
  unfold Fmir.step
  rw [armEq]
  dsimp only
  rw [bodyRun]
  dsimp only
  rw [condRead]
  by_cases h : (c != 0) = true
  · have f : p.arms[yes]? = some b := by rw [h] at targetFound; simpa using targetFound
    simp only [h, ite_true]
    cases hb : Smir.bindArgs b.params ya next with
    | none =>
      have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size eargs dsts types cont
        results yes ya next b f yaRoom paramsRoom hb
      rw [jn]
    | some bound =>
      have js := jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont
        results yes ya next bound b f yaRoom paramsRoom hb
      rw [js]
  · have z : (c != 0) = false := Bool.eq_false_iff.mpr h
    have f : p.arms[no]? = some b := by rw [z] at targetFound; simpa using targetFound
    simp only [z, Bool.false_eq_true, ite_false]
    cases hb : Smir.bindArgs b.params na next with
    | none =>
      have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size eargs dsts types cont
        results no na next b f naRoom paramsRoom hb
      rw [jn]
    | some bound =>
      have js := jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont
        results no na next bound b f naRoom paramsRoom hb
      rw [js]



/-- A callee switch step, as an equation on the spliced step: the relocated
targets are indexed by the same scrutinee value. -/
public theorem selectCase (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a b : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (sel : ValId) (targets : Array BlockId) (fallback : BlockId) (sargs : List ValId)
    (transferEq : a.transfer = .select sel targets fallback sargs)
    (room : sel < next.env.size)
    (c : UInt32) (read : next.env[sel]? = some (.i32 c))
    (targetFound : p.arms[targets[c.toNat]?.getD fallback]? = some b) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) =
      match Smir.bindArgs b.params sargs next with
      | some bound => .next (1 + (targets[c.toNat]?.getD fallback))
          (Relocate.embed before after bound)
      | none => .trap .unreachable := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have allVals : (sel :: sargs).all (· < p.nVals) = true := by
    have t := good.transferRoom dst ⟨params, ops, .select sel targets fallback sargs⟩ found
    simpa [Fmir.InlineFunc.transferVals] using t
  have valsRoom : (sel :: sargs).all (· < next.env.size) = true := by
    rw [nextSize, size]; exact allVals
  have sargsRoom : sargs.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by simp only [List.mem_cons]; exact Or.inr hi)
  have paramsRoom : (b.params.map Prod.fst).all (· < next.env.size) = true := by
    have t := (good.params _ b targetFound).2
    rw [nextSize, size]; exact t
  have armEq : (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .select (before.size + sel) (targets.map (1 + ·)) (1 + fallback)
          (sargs.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results dst
      ⟨params, ops, .select sel targets fallback sargs⟩ found]
    exact congrArg (some ·) (shiftArmSelect before.size (p.arms.size + 1) params ops sel targets fallback sargs)
  have bodyRun : runInstrsFrom (Relocate.embed before after callee)
      (ops.map (Smir.Relocate.instr before.size)) 0 = .ok (Relocate.embed before after next) := by
    have h := bodyShift before after callee ⟨params, ops, .select sel targets fallback sargs⟩ fits
    simp only at h
    rw [h, ran]
    rfl
  have selRead : (Relocate.embed before after next).env[before.size + sel]? = some (.i32 c) := by
    rw [Relocate.readSlot before after next sel room, read]
  have idx : (targets.map (fun x => 1 + x))[c.toNat]?.getD (1 + fallback) =
      1 + (targets[c.toNat]?.getD fallback) := by
    rw [Array.getElem?_map]
    cases h : targets[c.toNat]? with
    | none => simp
    | some v => simp
  unfold Fmir.step
  rw [armEq]
  dsimp only
  rw [bodyRun]
  dsimp only
  rw [selRead]
  simp only [idx]
  cases hb : Smir.bindArgs b.params sargs next with
  | none =>
    have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size eargs dsts types cont
      results (targets[c.toNat]?.getD fallback) sargs next b targetFound sargsRoom paramsRoom hb
    rw [jn]
  | some bound =>
    have js := jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont
      results (targets[c.toNat]?.getD fallback) sargs next bound b targetFound sargsRoom paramsRoom hb
    rw [js]


/-- A callee return diverts to the caller's landing arm, binding the caller's
destinations from the callee's private result slots. When the result types do
not match, both programs trap. -/
public theorem returnCase (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) =
      if (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types then
        match Smir.bindDsts ⟨before, next.mem⟩ dsts
            (vals.map (fun id => next.env[id]?.getD (.i32 0))) with
        | some bound => .next (p.arms.size + 1) (Relocate.embed bound.env after next)
        | none => .trap .unreachable
      else .trap .unreachable := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have reads : vals.all (· < next.env.size) = true := by
    have t := good.transferRoom dst ⟨params, ops, .ret vals⟩ found
    simp only [Fmir.InlineFunc.transferVals] at t
    rw [nextSize, size]
    exact t
  exact stepShiftRetIte before after p eargs dst callee next ⟨params, ops, .ret vals⟩ found fits ran
    vals rfl dsts types cont results reads room unique arity


/-- A callee body that traps makes the spliced step trap identically, for any
spliced layout. -/
public theorem trapCase (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (dst : BlockId) (callee : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true) (t : Trap)
    (ran : runInstrsFrom callee a.ops 0 = .error t) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) = .trap t := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results dst a found]
  obtain ⟨params, ops, transfer⟩ := a
  simp only [shiftArm, body, ran, Except.map]

/-- The spliced program has two more arms than the callee: one dispatch arm in
front, one landing arm at the back. -/
public theorem emit_size (p : Fmir.Program) (cs base landing : Nat) (args : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId) :
    (emit p cs base landing args dsts types cont results).arms.size = p.arms.size + 2 := by
  unfold emit
  simp only [Array.size_append, Array.size_map, Array.size_singleton]
  omega

/-- A callee block index strictly past the CFG's end is not even an arm in the
splice, so the spliced step traps as the callee does. The boundary case
(`bid = p.arms.size`) is excluded by the target-range check: such an index
aliases the landing arm rather than trapping, which is exactly the edge the
`Site.check` target bound refuses. -/
public theorem missingCase (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (bid : BlockId) (callee : St)
    (missing : p.arms[bid]? = none) (past : p.arms.size < bid) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
        (1 + bid) (Relocate.embed before after callee) = .trap .unreachable := by
  have size : (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms.size
      = p.arms.size + 2 := emit_size ..
  have bound : (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms.size
      ≤ 1 + bid := by rw [size]; omega
  have calleeNone : p.arms[bid]? = none := missing
  unfold Fmir.step
  rw [Array.getElem?_eq_none bound]

/-- The spliced arm at `1 + bid` runs the relocated body and then dispatches
its relocated transfer. This is the common reduction for every step case. -/
public theorem spliced_step_arm (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (bid : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Relocate.embed before after callee) =
      match (shiftTransfer before.size 1 (p.arms.size + 1) a.transfer) with
      | .jump dst args => Fmir.jump (emit p before.size before.size (p.arms.size + 1) eargs dsts
          types cont results).arms dst args (Relocate.embed before after next)
      | .branch cond yes ya no na =>
        match (Relocate.embed before after next).env[cond]? with
        | some (.i32 c) =>
          if (c != 0) = true then
            Fmir.jump (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
              yes ya (Relocate.embed before after next)
          else
            Fmir.jump (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
              no na (Relocate.embed before after next)
        | _ => .trap .unreachable
      | .select sel targets fallback args =>
        match (Relocate.embed before after next).env[sel]? with
        | some (.i32 c) =>
          Fmir.jump (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
            (targets[c.toNat]?.getD fallback) args (Relocate.embed before after next)
        | _ => .trap .unreachable
      | .selectChecked sel targets args =>
        match (Relocate.embed before after next).env[sel]? with
        | some (.i32 c) =>
          match targets[c.toNat]?.getD (.error .undefinedElem) with
          | .ok dst =>
            Fmir.jump (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
              dst args (Relocate.embed before after next)
          | .error reason => .trap reason
        | _ => .trap .unreachable
      | .ret values => .ret (values.map (fun id =>
          (Relocate.embed before after next).env[id]?.getD (.i32 0))) next.mem := by
  unfold Fmir.step
  rw [show 1 + bid = bid + 1 from Nat.add_comm 1 bid]
  rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results bid a found]
  dsimp only
  simp only [shiftArm]
  rw [bodyShift before after callee a fits, ran]
  dsimp only [Except.map]
  rfl


/-- A spliced branch with an unreadable or non-`i32` condition traps. -/
public theorem branch_bad_read (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (bid : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (cond : ValId) (yes no : BlockId) (ya na : List ValId)
    (transferEq : a.transfer = .branch cond yes ya no na)
    (room : cond < next.env.size)
    (bad : ∀ c : UInt32, next.env[cond]? ≠ some (.i32 c)) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Relocate.embed before after callee) = .trap .unreachable := by
  have h := spliced_step_arm before after p eargs dsts types cont results bid callee next a found fits ran
  rw [h, transferEq]
  simp only [shiftTransfer, Relocate.readSlot before after next cond room]


/-- Mapping `ok` targets through the block shift commutes with the selector
lookup, keeping the default trap. -/
public theorem checked_lookup_shift (targets : Array (Except Trap BlockId)) (c : Nat) :
    (targets.map (fun t => t.map (1 + ·)))[c]?.getD (.error .undefinedElem) =
      (targets[c]?.getD (.error .undefinedElem)).map (1 + ·) := by
  rw [Array.getElem?_map]
  cases h : targets[c]? with
  | none => simp only [Option.getD_none, Option.map]; rfl
  | some t => rw [Option.map_some]; cases t <;> simp

/-- A callee `selectChecked` step maps to the spliced step: the same selector
read, the same pre-resolved trap, and a shifted destination on success. -/
public theorem selectCheckedCase (before after : Array Value) (p : Fmir.Program)
    (eargs : List ValId) (dsts : List ValId) (types : List Ty) (cont : Array Instr)
    (results : List ValId) (good : Good p) (dst : BlockId) (callee next : St)
    (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (sel : ValId) (targets : Array (Except Trap BlockId)) (sargs : List ValId)
    (transferEq : a.transfer = .selectChecked sel targets sargs)
    (room : sel < next.env.size)
    (c : UInt32) (read : next.env[sel]? = some (.i32 c))
    (inRange : ∀ (tg : BlockId), targets[c.toNat]?.getD (.error .undefinedElem) = .ok tg →
      tg < p.arms.size) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) =
      match targets[c.toNat]?.getD (.error .undefinedElem) with
      | .ok tg =>
        match p.arms[tg]? with
        | some arm =>
          match Smir.bindArgs arm.params sargs next with
          | some bound => .next (1 + tg) (Relocate.embed before after bound)
          | none => .trap .unreachable
        | none => .trap .unreachable
      | .error t => .trap t := by
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  have nextSize := Relocate.runInstrs_size ops callee next ran
  have allVals : (sel :: sargs).all (· < p.nVals) = true := by
    have t := good.transferRoom dst ⟨params, ops, .selectChecked sel targets sargs⟩ found
    simpa [Fmir.InlineFunc.transferVals] using t
  have valsRoom : (sel :: sargs).all (· < next.env.size) = true := by
    rw [nextSize, size]; exact allVals
  have sargsRoom : sargs.all (· < next.env.size) = true :=
    List.all_eq_true.mpr fun id hi =>
      List.all_eq_true.mp valsRoom id (by simp only [List.mem_cons]; exact Or.inr hi)
  have bodyRun : runInstrsFrom (Relocate.embed before after callee)
      (ops.map (Smir.Relocate.instr before.size)) 0 = .ok (Relocate.embed before after next) := by
    have h := bodyShift before after callee ⟨params, ops, .selectChecked sel targets sargs⟩ fits
    simp only at h
    rw [h, ran]
    rfl
  have selRead : (Relocate.embed before after next).env[before.size + sel]? = some (.i32 c) := by
    rw [Relocate.readSlot before after next sel room, read]
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p before.size before.size (p.arms.size + 1) eargs dsts types cont results dst
    ⟨params, ops, .selectChecked sel targets sargs⟩ found]
  dsimp only
  simp only [shiftArm, shiftTransfer]
  rw [bodyRun]
  dsimp only
  simp only [selRead]
  rw [checked_lookup_shift]
  cases h : targets[c.toNat]?.getD (.error .undefinedElem) with
  | error t => simp only [Except.map]
  | ok tg =>
    simp only [Except.map]
    have tb := inRange tg h
    have hf : p.arms[tg]? = some (p.arms[tg]'tb) := Array.getElem?_eq_getElem tb
    have := p.arms[tg]'tb
    clear hf
    cases hf : p.arms[tg]? with
    | none =>
      exfalso
      rw [Array.getElem?_eq_getElem tb] at hf
      cases hf
    | some arm =>
      simp only
      have paramsRoom : (arm.params.map Prod.fst).all (· < next.env.size) = true := by
        have t := (good.params tg arm hf).2
        rw [nextSize, size]; exact t
      cases hb : Smir.bindArgs arm.params sargs next with
      | none =>
        rw [jumpShiftGenNone before after p (p.arms.size + 1) before.size eargs dsts types cont
          results tg sargs next arm hf sargsRoom paramsRoom hb]
      | some bound =>
        rw [jumpShiftGen before after p (p.arms.size + 1) before.size eargs dsts types cont
          results tg sargs next bound arm hf sargsRoom paramsRoom hb]


/-- A successful target of a checked-indirect transfer is inside the arm
array when every transfer target is. -/
public theorem checked_target_lt (sel : ValId) (targets : Array (Except Trap BlockId))
    (sargs : List ValId) (size : Nat)
    (h : (transferTargets (.selectChecked sel targets sargs)).all (· < size) = true)
    (c : Nat) (tg : BlockId) (hk : targets[c]?.getD (.error .undefinedElem) = .ok tg) :
    tg < size := by
  simp only [transferTargets] at h
  rw [List.all_eq_true] at h
  cases hc : targets[c]? with
  | none => rw [hc] at hk; simp at hk
  | some t =>
    rw [hc] at hk
    simp only [Option.getD_some] at hk
    subst hk
    have hmem : tg ∈ targets.toList.filterMap (fun t => t.toOption) := by
      rw [List.mem_filterMap]
      refine ⟨.ok tg, ?_, rfl⟩
      exact List.mem_of_getElem (Array.getElem?_eq_some_iff.mp hc).2
    exact decide_eq_true_eq.mp (h tg hmem)

/-- A spliced select with an unreadable or non-`i32` scrutinee traps. -/
public theorem select_bad_read (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (bid : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (sel : ValId) (targets : Array BlockId) (fallback : BlockId) (sargs : List ValId)
    (transferEq : a.transfer = .select sel targets fallback sargs)
    (room : sel < next.env.size)
    (bad : ∀ c : UInt32, next.env[sel]? ≠ some (.i32 c)) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
        (1 + bid) (Relocate.embed before after callee) = .trap .unreachable := by
  have h := spliced_step_arm before after p eargs dsts types cont results bid callee next a found fits ran
  rw [h, transferEq]
  simp only [shiftTransfer, Relocate.readSlot before after next sel room]



/-- The caller-side result of a callee return, including the result-type check
both the source call and the spliced landing arm perform. -/
@[expose] public def portRet (before : Array Value) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId) (vals : List Value) (mem : ByteArray) : Smir.Res :=
  if vals.map Value.ty = types then
    match Smir.bindDsts ⟨before, mem⟩ dsts vals with
    | some bound => portBound cont results bound
    | none => .trap .unreachable
  else .trap .unreachable

/-- A `Good` callee whose edges stay inside its own CFG splices into the caller.
A callee timeout or trap is reproduced at the same tick count; a callee return
becomes the caller's continuation result one tick later, for the landing arm. -/
public theorem splicedAgrees (before after : Array Value) (p : Fmir.Program) (eargs : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (callee : St) (size : callee.env.size = p.nVals)
    (dstRoom : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length)
    (contFits : Smir.Relocate.fits before.size cont = true)
    (resultRoom : results.all (· < before.size) = true)
    (targetsIn : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
      (transferTargets a.transfer).all (· < p.arms.size) = true)
    (k : Nat) (bid : BlockId) (hbound : bid < p.arms.size) :
    (match Fmir.run p.arms k bid callee with
     | .timeout =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           k (1 + bid) (Relocate.embed before after callee) = .timeout
     | .trap t =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           k (1 + bid) (Relocate.embed before after callee) = .trap t
     | .ret vals mem =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           (k + 1) (1 + bid) (Relocate.embed before after callee) =
         portRet before dsts types cont results vals mem
     | .ok _ => True) := by
  induction k generalizing bid callee with
  | zero => simp only [Fmir.run]
  | succ k ih =>
    have found : p.arms[bid]? = some p.arms[bid] := Array.getElem?_eq_getElem hbound
    have fits : Smir.Relocate.fits callee.env.size p.arms[bid].ops = true := by
      rw [size]
      exact good.ops bid p.arms[bid] found
    cases body : runInstrsFrom callee p.arms[bid].ops 0 with
    | error t =>
      have calleeTrap : Fmir.run p.arms (k + 1) bid callee = .trap t := by
        unfold Fmir.run Fmir.step
        simp only [found, body]
      rw [calleeTrap]
      simp only
      have sp := trapCase before after p eargs dsts types cont results bid callee p.arms[bid] found
        fits t body
      unfold Fmir.run
      rw [sp]
    | ok next =>
      cases tr : p.arms[bid].transfer with
      | jump target jargs =>
        have tb : target < p.arms.size := by
          have tin := targetsIn bid p.arms[bid] found
          rw [tr] at tin
          simp only [transferTargets, List.all_cons, Bool.and_eq_true] at tin
          exact decide_eq_true_eq.mp tin.1
        have tfound : p.arms[target]? = some p.arms[target] := Array.getElem?_eq_getElem tb
        have sp := spliceJump before after p eargs dsts types cont results good bid callee next
          p.arms[bid] found fits body size target jargs tr p.arms[target] tfound
        have calleeRun : Fmir.run p.arms (k + 1) bid callee =
            match Smir.bindArgs p.arms[target].params jargs next with
            | some bound => Fmir.run p.arms k target bound
            | none => .trap .unreachable := by
          unfold Fmir.run Fmir.step
          simp only [found, body, tr]
          unfold Fmir.jump
          rw [tfound]
          cases hb : Smir.bindArgs p.arms[target].params jargs next with
          | none => simp only [Option.bind_some, hb]
          | some bound =>
            simp only [Option.bind_some, hb]
            cases k <;> rfl
        cases hb : Smir.bindArgs p.arms[target].params jargs next with
        | none =>
          simp only [calleeRun, hb]
          unfold Fmir.run
          simp only [sp, hb]
        | some bound =>
          simp only [calleeRun, hb]
          have ns := bindArgs_size p.arms[target].params jargs next bound hb
          have nextSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
          have boundSize : bound.env.size = p.nVals := by rw [ns, nextSize, size]
          have ihb := ih bound boundSize target tb
          simp only [Fmir.run, sp, hb]
          exact ihb
      | branch cond yes ya no na =>
        have nextSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
        have condRoom : cond < next.env.size := by
          have tin := good.transferRoom bid p.arms[bid] found
          rw [tr] at tin
          simp only [Fmir.InlineFunc.transferVals] at tin
          have h := List.all_eq_true.mp tin cond (by simp)
          have hb : cond < p.nVals := decide_eq_true_eq.mp h
          rw [nextSize, size]
          exact hb
        have bothBound : yes < p.arms.size ∧ no < p.arms.size := by
          have tin := targetsIn bid p.arms[bid] found
          rw [tr] at tin
          simp only [transferTargets, List.all_cons, Bool.and_eq_true] at tin
          exact ⟨decide_eq_true_eq.mp tin.1, decide_eq_true_eq.mp tin.2.1⟩
        cases read : next.env[cond]? with
        | none =>
          have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
            unfold Fmir.run Fmir.step
            simp only [found, body, tr, read]
          rw [calleeRun]
          simp only
          have sp := branch_bad_read before after p eargs dsts types cont results bid callee next
            p.arms[bid] found fits body cond yes no ya na tr condRoom (by
              intro c h
              rw [h] at read
              cases read)
          unfold Fmir.run
          rw [sp]
        | some v =>
          cases v with
          | i32 c =>
            have whichBound : (if (c != 0) = true then yes else no) < p.arms.size := by
              by_cases h : (c != 0) = true
              · simp only [h, ite_true]; exact bothBound.1
              · have z : (c != 0) = false := Bool.eq_false_iff.mpr h
                simp only [z, Bool.false_eq_true, ite_false]; exact bothBound.2
            obtain ⟨b, tfound⟩ : ∃ b, p.arms[if (c != 0) = true then yes else no]? = some b := by
              exact ⟨_, Array.getElem?_eq_getElem whichBound⟩
            have sp := branchCase before after p eargs dsts types cont results good bid callee next
              p.arms[bid] b found fits body size cond yes no ya na tr condRoom c read tfound
            have calleeRun : Fmir.run p.arms (k + 1) bid callee =
                match Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
                | some bound => Fmir.run p.arms k (if (c != 0) = true then yes else no) bound
                | none => .trap .unreachable := by
              unfold Fmir.run Fmir.step
              simp only [found, body, tr, read]
              by_cases hc : (c != 0) = true
              · have tf : p.arms[yes]? = some b := by simpa only [hc, ite_true] using tfound
                simp only [hc, ite_true, Fmir.jump, tf]
                cases hb : Smir.bindArgs b.params ya next with
                | none => simp only [Option.bind_some, hb]
                | some bound =>
                  simp only [Option.bind_some, hb]
                  cases k <;> rfl
              · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
                have tf : p.arms[no]? = some b := by
                  simpa only [z, Bool.false_eq_true, ite_false] using tfound
                simp only [z, Bool.false_eq_true, ite_false, Fmir.jump, tf]
                cases hb : Smir.bindArgs b.params na next with
                | none => simp only [Option.bind_some, hb]
                | some bound =>
                  simp only [Option.bind_some, hb]
                  cases k <;> rfl
            cases hb : Smir.bindArgs b.params (if (c != 0) = true then ya else na) next with
            | none =>
              simp only [calleeRun, hb]
              unfold Fmir.run
              simp only [sp, hb]
            | some bound =>
              simp only [calleeRun, hb]
              have ns := bindArgs_size _ _ next bound hb
              have boundSize : bound.env.size = p.nVals := by rw [ns, nextSize, size]
              have ihb := ih bound boundSize _ whichBound
              simp only [Fmir.run, sp, hb]
              exact ihb
          | _ =>
            have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
              unfold Fmir.run Fmir.step
              simp only [found, body, tr, read]
            rw [calleeRun]
            simp only
            have sp := branch_bad_read before after p eargs dsts types cont results bid callee next
              p.arms[bid] found fits body cond yes no ya na tr condRoom (by
                intro c h
                rw [h] at read
                cases read)
            unfold Fmir.run
            rw [sp]
      | select sel targets fallback sargs =>
        have nextSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
        have selRoom : sel < next.env.size := by
          have tin := good.transferRoom bid p.arms[bid] found
          rw [tr] at tin
          simp only [Fmir.InlineFunc.transferVals] at tin
          have h := List.all_eq_true.mp tin sel (by simp)
          have hb : sel < p.nVals := decide_eq_true_eq.mp h
          rw [nextSize, size]
          exact hb
        cases read : next.env[sel]? with
        | none =>
          have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
            unfold Fmir.run Fmir.step
            simp only [found, body, tr, read]
          rw [calleeRun]
          simp only
          have sp := select_bad_read before after p eargs dsts types cont results bid callee next
            p.arms[bid] found fits body sel targets fallback sargs tr selRoom (by
              intro c h
              rw [h] at read
              cases read)
          unfold Fmir.run
          rw [sp]
        | some v =>
          cases v with
          | i32 c =>
            have whichBound : (targets[c.toNat]?.getD fallback) < p.arms.size := by
              have tin := targetsIn bid p.arms[bid] found
              rw [tr] at tin
              simp only [transferTargets] at tin
              have hall : (targets.toList ++ [fallback]).all (· < p.arms.size) = true := by
                simpa using tin
              have allb : ∀ x ∈ targets.toList ++ [fallback], x < p.arms.size := by
                intro x hx
                exact decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
              cases h : targets[c.toNat]? with
              | none =>
                simp only [Option.getD_none]
                exact allb fallback (by simp)
              | some t =>
                simp only [Option.getD_some]
                exact allb t (by
                  simp only [List.mem_append]
                  exact Or.inl (by
                    exact List.mem_of_getElem (Array.getElem?_eq_some_iff.mp h).2))
            obtain ⟨b, tfound⟩ : ∃ b, p.arms[targets[c.toNat]?.getD fallback]? = some b := by
              exact ⟨_, Array.getElem?_eq_getElem whichBound⟩
            have sp := selectCase before after p eargs dsts types cont results good bid callee next
              p.arms[bid] b found fits body size sel targets fallback sargs tr selRoom c read tfound
            have calleeRun : Fmir.run p.arms (k + 1) bid callee =
                match Smir.bindArgs b.params sargs next with
                | some bound => Fmir.run p.arms k (targets[c.toNat]?.getD fallback) bound
                | none => .trap .unreachable := by
              unfold Fmir.run Fmir.step
              simp only [found, body, tr, read]
              unfold Fmir.jump
              simp only [tfound]
              cases hb : Smir.bindArgs b.params sargs next with
              | none => simp only [Option.bind_some, hb]
              | some bound =>
                simp only [Option.bind_some, hb]
                cases k <;> rfl
            cases hb : Smir.bindArgs b.params sargs next with
            | none =>
              simp only [calleeRun, hb]
              unfold Fmir.run
              simp only [sp, hb]
            | some bound =>
              simp only [calleeRun, hb]
              have ns := bindArgs_size _ _ next bound hb
              have boundSize : bound.env.size = p.nVals := by rw [ns, nextSize, size]
              have ihb := ih bound boundSize _ whichBound
              simp only [Fmir.run, sp, hb]
              exact ihb
          | _ =>
            have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
              unfold Fmir.run Fmir.step
              simp only [found, body, tr, read]
            rw [calleeRun]
            simp only
            have sp := select_bad_read before after p eargs dsts types cont results bid callee next
              p.arms[bid] found fits body sel targets fallback sargs tr selRoom (by
                intro c h
                rw [h] at read
                cases read)
            unfold Fmir.run
            rw [sp]
      | selectChecked sel targets sargs =>
        have nextSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
        have selRoom : sel < next.env.size := by
          have tin := good.transferRoom bid p.arms[bid] found
          rw [tr] at tin
          simp only [Fmir.InlineFunc.transferVals] at tin
          have h := List.all_eq_true.mp tin sel (by simp)
          have hb : sel < p.nVals := decide_eq_true_eq.mp h
          rw [nextSize, size]
          exact hb
        cases read : next.env[sel]? with
        | none =>
          -- unreadable selector traps on both sides
          have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
            unfold Fmir.run Fmir.step
            simp only [found, body, tr, read]
          rw [calleeRun]
          simp only
          have sp := spliced_step_arm before after p eargs dsts types cont results bid callee
            next p.arms[bid] found fits body
          rw [tr] at sp
          simp only [shiftTransfer] at sp
          rw [Relocate.readSlot before after next sel selRoom, read] at sp
          unfold Fmir.run
          rw [sp]
        | some v =>
          cases v with
          | i32 c =>
            have sp := selectCheckedCase before after p eargs dsts types cont results good bid
              callee next p.arms[bid] found fits body size sel targets sargs tr selRoom c read
              (fun tg hk => checked_target_lt sel targets sargs p.arms.size
                (by rw [← tr]; exact targetsIn bid p.arms[bid] found) c.toNat tg hk)
            -- callee's run and the spliced step agree at this tick
            have tb0 : ∀ (tg : BlockId) (hk : targets[c.toNat]?.getD (.error .undefinedElem) = .ok tg),
                tg < p.arms.size := fun tg hk => checked_target_lt sel targets sargs p.arms.size
                  (by rw [← tr]; exact targetsIn bid p.arms[bid] found) c.toNat tg hk
            cases hk : targets[c.toNat]?.getD (.error .undefinedElem) with
            | error t =>
              have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap t := by
                unfold Fmir.run Fmir.step
                simp only [found, body, tr, read, hk]
              simp only [hk] at sp
              rw [calleeRun]
              unfold Fmir.run
              rw [sp]
            | ok tg =>
              have tb := tb0 tg hk
              cases hf : p.arms[tg]? with
              | none =>
                have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
                  unfold Fmir.run Fmir.step
                  simp only [found, body, tr, read, hk]
                  unfold Fmir.jump
                  simp only [hf, Option.bind_none]
                simp only [hk, hf] at sp
                rw [calleeRun]
                unfold Fmir.run
                rw [sp]
              | some arm =>
                cases hb : Smir.bindArgs arm.params sargs next with
                | none =>
                  have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
                    unfold Fmir.run Fmir.step
                    simp only [found, body, tr, read, hk]
                    unfold Fmir.jump
                    simp only [hf, Option.bind_some, hb]
                  simp only [hk, hf, hb] at sp
                  rw [calleeRun]
                  unfold Fmir.run
                  rw [sp]
                | some bound =>
                  have calleeRun : Fmir.run p.arms (k + 1) bid callee =
                      Fmir.run p.arms k tg bound := by
                    unfold Fmir.run Fmir.step
                    simp only [found, body, tr, read, hk]
                    unfold Fmir.jump
                    simp only [hf, Option.bind_some, hb]
                    cases k <;> rfl
                  simp only [hk, hf, hb] at sp
                  have ns := bindArgs_size arm.params sargs next bound hb
                  have nSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
                  have boundSize : bound.env.size = p.nVals := by rw [ns, nSize, size]
                  have ihb := ih bound boundSize tg tb
                  rw [calleeRun]
                  simp only [Fmir.run, sp]
                  exact ihb
          | _ =>
            have calleeRun : Fmir.run p.arms (k + 1) bid callee = .trap .unreachable := by
              unfold Fmir.run Fmir.step
              simp only [found, body, tr, read]
            rw [calleeRun]
            simp only
            have sp := spliced_step_arm before after p eargs dsts types cont results bid callee
              next p.arms[bid] found fits body
            rw [tr] at sp
            simp only [shiftTransfer] at sp
            rw [Relocate.readSlot before after next sel selRoom, read] at sp
            unfold Fmir.run
            rw [sp]
      | ret vals =>
        have calleeRun : Fmir.run p.arms (k + 1) bid callee =
            .ret (vals.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
          unfold Fmir.run Fmir.step
          simp only [found, body, tr]
        rw [calleeRun]
        simp only
        have sp := returnCase before after p eargs dsts types cont results good bid callee next
          p.arms[bid] found fits body size vals tr dstRoom unique arity
        have nextSize := Relocate.runInstrs_size p.arms[bid].ops callee next body
        by_cases typed : (vals.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = types
        · unfold Fmir.run
          simp only [sp, typed, ite_true]
          cases hb : Smir.bindDsts ⟨before, next.mem⟩ dsts
              (vals.map (fun id => next.env[id]?.getD (.i32 0))) with
          | none =>
            simp only [portRet, typed, hb]
            cases k <;> rfl
          | some bound =>
            simp only [portRet, typed, hb]
            have bsize := bindDsts_size ⟨before, next.mem⟩ dsts
              (vals.map (fun id => next.env[id]?.getD (.i32 0))) bound hb
            have bmem := bindDsts_mem ⟨before, next.mem⟩ dsts
              (vals.map (fun id => next.env[id]?.getD (.i32 0))) bound hb
            have port := returnPort before after p eargs dsts types cont results
              (vals.map (fun id => next.env[id]?.getD (.i32 0))) next.mem bound hb
              (by rw [bsize]; exact contFits)
              (by rw [bsize]; exact resultRoom) next.env k
            exact port
        · unfold Fmir.run
          simp only [sp, typed, portRet]
          cases k <;> rfl


/-- A jump that produces a successor has an in-range target, proved by
exposing the jump's intermediate lookup. -/
public theorem jump_next_bound (arms : Array Fmir.Arm) (dst : BlockId)
    (args : List ValId) (st : St) (pc : BlockId) (next : St)
    (h : Fmir.jump arms dst args st = .next pc next) : dst < arms.size := by
  unfold Fmir.jump at h
  cases hf : (arms[dst]?.bind fun arm => Smir.bindArgs arm.params args st) with
  | none => rw [hf] at h; cases h
  | some next =>
    rw [hf] at h
    cases ha : arms[dst]? with
    | none => rw [ha] at hf; cases hf
    | some arm =>
      rw [ha] at hf
      simp only [Option.bind_some] at hf
      exact (Array.getElem?_eq_some_iff.mp ha).1

/-- A step that produces a successor has an in-range target. -/
public theorem step_next_bound (arms : Array Fmir.Arm) (pc : BlockId)
    (st : St) (dst : BlockId) (next : St)
    (h : Fmir.step arms pc st = .next dst next) : dst < arms.size := by
  unfold Fmir.step at h
  cases hf : arms[pc]? with
  | none => rw [hf] at h; cases h
  | some arm =>
    simp only [hf] at h
    cases body : runInstrsFrom st arm.ops 0 with
    | error t => simp only [body] at h; cases h
    | ok next =>
      simp only [body] at h
      cases tr : arm.transfer with
      | jump target jargs =>
        simp only [tr] at h
        have hb := jump_next_bound arms target jargs next dst _ h
        simp only [Fmir.jump] at h
        cases ha : arms[target]? with
        | none => simp only [ha, Option.bind_none] at h; cases h
        | some arm =>
          simp only [ha, Option.bind_some] at h
          cases hb2 : Smir.bindArgs arm.params jargs next with
          | none => rw [hb2] at h; cases h
          | some bound =>
            rw [hb2] at h
            cases h
            exact hb
      | branch cond yes ya no na =>
        simp only [tr] at h
        cases read : next.env[cond]? with
        | none => simp only [read] at h; cases h
        | some v =>
          simp only [read] at h
          cases v with
          | i32 c =>
            by_cases hc : (c != 0) = true
            · simp only [hc, ite_true] at h
              have hb := jump_next_bound arms yes ya next dst _ h
              simp only [Fmir.jump] at h
              cases ha : arms[yes]? with
              | none => simp only [ha, Option.bind_none] at h; cases h
              | some arm =>
                simp only [ha, Option.bind_some] at h
                cases hb2 : Smir.bindArgs arm.params ya next with
                | none => rw [hb2] at h; cases h
                | some bound =>
                  rw [hb2] at h
                  cases h
                  exact hb
            · have z : (c != 0) = false := Bool.eq_false_iff.mpr hc
              simp only [z, Bool.false_eq_true, ite_false] at h
              have hb := jump_next_bound arms no na next dst _ h
              simp only [Fmir.jump] at h
              cases ha : arms[no]? with
              | none => simp only [ha, Option.bind_none] at h; cases h
              | some arm =>
                simp only [ha, Option.bind_some] at h
                cases hb2 : Smir.bindArgs arm.params na next with
                | none => rw [hb2] at h; cases h
                | some bound =>
                  rw [hb2] at h
                  cases h
                  exact hb
          | _ => cases h
      | select sel targets fallback sargs =>
        simp only [tr] at h
        cases read : next.env[sel]? with
        | none => simp only [read] at h; cases h
        | some v =>
          simp only [read] at h
          cases v with
          | i32 c =>
            have hb := jump_next_bound arms (targets[c.toNat]?.getD fallback) sargs next dst _ h
            simp only [Fmir.jump] at h
            cases ha : arms[targets[c.toNat]?.getD fallback]? with
            | none => simp only [ha, Option.bind_none] at h; cases h
            | some arm =>
              simp only [ha, Option.bind_some] at h
              cases hb2 : Smir.bindArgs arm.params sargs next with
              | none => rw [hb2] at h; cases h
              | some bound =>
                rw [hb2] at h
                cases h
                exact hb
          | _ => cases h
      | selectChecked sel targets sargs =>
        simp only [tr] at h
        cases read : next.env[sel]? with
        | none => simp only [read] at h; cases h
        | some v =>
          simp only [read] at h
          cases v with
          | i32 c =>
            cases ht : targets[c.toNat]?.getD (.error .undefinedElem) with
            | error t => simp only [ht] at h; cases h
            | ok target =>
              simp only [ht] at h
              have hb := jump_next_bound arms target sargs next dst _ h
              simp only [Fmir.jump] at h
              cases ha : arms[target]? with
              | none => simp only [ha, Option.bind_none] at h; cases h
              | some arm =>
                simp only [ha, Option.bind_some] at h
                cases hb2 : Smir.bindArgs arm.params sargs next with
                | none => rw [hb2] at h; cases h
                | some bound =>
                  rw [hb2] at h
                  cases h
                  exact hb
          | _ => cases h
      | ret vals =>
        simp only [tr] at h
        cases h


/-- An `Option` bind that produces `some` has a source and a result. -/
public theorem bind_some_eq {α β : Type} (o : Option α) (f : α → Option β) (b : β)
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩

/-- A successful inspection identifies the caller and the lowered callee. -/
public theorem inspect_inv (funcs : Array Func) (fid : FuncId) (site : Fmir.InlineFunc.Site)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site) :
    ∃ (caller : Smir.Func) (calleeFunc : Smir.Func) (callee : Fmir.Program),
      funcs[fid]? = some caller ∧
      Fmir.FromSmir.lower calleeFunc = some callee ∧
      site.callee = callee ∧
      caller.entry = 0 := by
  unfold Fmir.InlineFunc.inspect at hi
  obtain ⟨caller, callerEq, hi⟩ := bind_some_eq _ _ _ hi
  split at hi
  · contradiction
  · next hentryNe =>
    obtain ⟨entry, entryEq, hi⟩ := bind_some_eq _ _ _ hi
    split at hi
    · contradiction
    · next hguard =>
      cases ht : entry.term with
      | call target args dsts contId contArgs =>
        simp only [ht] at hi
        split at hi
        · contradiction
        · next hargs =>
          obtain ⟨cont, contEq, hi⟩ := bind_some_eq _ _ _ hi
          split at hi
          · contradiction
          · next hcparams =>
            cases hr : cont.term with
            | ret results =>
              simp only [hr] at hi
              obtain ⟨calleeFunc, calleeFuncEq, hi⟩ := bind_some_eq _ _ _ hi
              obtain ⟨callee, calleeEq, hi⟩ := bind_some_eq _ _ _ hi
              have hsite := (Option.some.inj hi).symm
              subst hsite
              have hentry : caller.entry = 0 := by
                cases h : caller.entry with
                | zero => rfl
                | succ n => exact False.elim (hentryNe (by simp [h] : caller.entry ≠ 0))
              exact ⟨caller, calleeFunc, callee, callerEq, calleeEq, rfl, hentry⟩
            | jmp dst args => simp only [hr] at hi; contradiction
            | brIf cond bid args elseBid elseArgs => simp only [hr] at hi; contradiction
            | switch scrut targets default args => simp only [hr] at hi; contradiction
            | call f fnArgs dsts cont contArgs => simp only [hr] at hi; contradiction
            | callIndirect expected table selector fnArgs dsts cont contArgs =>
              simp only [hr] at hi; contradiction
      | jmp dst args => simp only [ht] at hi; contradiction
      | brIf cond bid args elseBid elseArgs => simp only [ht] at hi; contradiction
      | switch scrut targets default args => simp only [ht] at hi; contradiction
      | callIndirect expected table selector fnArgs dsts cont contArgs =>
        simp only [ht] at hi; contradiction
      | ret vals => simp only [ht] at hi; contradiction


/-- A successful inspection exposes the caller's call-block / continuation shape
and the callee target. The caller may have any number of blocks and the
continuation may be any block id. -/
public theorem inspect_full (funcs : Array Func) (fid : FuncId) (site : Fmir.InlineFunc.Site)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site) :
    ∃ (caller : Smir.Func) (calleeFunc : Smir.Func) (callee : Fmir.Program)
      (target : FuncId) (entry cont : Smir.Block) (contId : BlockId)
      (results : List ValId),
      funcs[fid]? = some caller ∧
      funcs[target]? = some calleeFunc ∧
      Fmir.FromSmir.lower calleeFunc = some callee ∧
      site.callee = callee ∧
      caller.entry = 0 ∧
      caller.blocks[0]? = some entry ∧
      caller.blocks[contId]? = some cont ∧
      entry.params = [] ∧ entry.body = #[] ∧ cont.params = [] ∧
      entry.term = .call target site.args site.dsts contId [] ∧
      cont.term = .ret results ∧
      site.paramTypes = calleeFunc.signature.params ∧
      site.resultTypes = calleeFunc.signature.results ∧
      site.continuationOps = cont.body ∧
      site.results = results ∧
      site.callerSlots = caller.nVals := by
  unfold Fmir.InlineFunc.inspect at hi
  obtain ⟨caller, callerEq, hi⟩ := bind_some_eq _ _ _ hi
  split at hi
  · contradiction
  · next hentryNe =>
    obtain ⟨entry, entryEq, hi⟩ := bind_some_eq _ _ _ hi
    split at hi
    · contradiction
    · next hguard =>
      cases ht : entry.term with
      | call target args dsts contId contArgs =>
        simp only [ht] at hi
        split at hi
        · contradiction
        · next hcontArgs =>
          obtain ⟨cont, contEq, hi⟩ := bind_some_eq _ _ _ hi
          split at hi
          · contradiction
          · next hcparams =>
            cases hr : cont.term with
            | ret results =>
              simp only [hr] at hi
              obtain ⟨calleeFunc, calleeFuncEq, hi⟩ := bind_some_eq _ _ _ hi
              obtain ⟨callee, calleeEq, hi⟩ := bind_some_eq _ _ _ hi
              have hsite := (Option.some.inj hi).symm
              subst hsite
              have hentry : caller.entry = 0 := by
                cases h : caller.entry with
                | zero => rfl
                | succ n => exact False.elim (hentryNe (by simp [h] : caller.entry ≠ 0))
              have heparams : entry.params = [] := by
                by_cases h : entry.params = []
                · exact h
                · exact False.elim (hguard (Or.inl h))
              have hebody : entry.body = #[] := by
                by_cases h : entry.body = #[]
                · exact h
                · exact False.elim (hguard (Or.inr h))
              have hcparams' : cont.params = [] := by
                by_cases h : cont.params = []
                · exact h
                · exact False.elim (hcparams h)
              have hcargs : contArgs = [] := by
                by_cases h : contArgs = []
                · exact h
                · exact False.elim (hcontArgs h)
              subst hcargs
              exact ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
                callerEq, calleeFuncEq, calleeEq, rfl, hentry, entryEq, contEq,
                heparams, hebody, hcparams', ht, hr, rfl, rfl, rfl, rfl, rfl⟩
            | jmp dst args => simp only [hr] at hi; contradiction
            | brIf cond bid args elseBid elseArgs => simp only [hr] at hi; contradiction
            | switch scrut targets default args => simp only [hr] at hi; contradiction
            | call f fnArgs dsts cont contArgs => simp only [hr] at hi; contradiction
            | callIndirect expected table selector fnArgs dsts cont contArgs =>
              simp only [hr] at hi; contradiction
      | jmp dst args => simp only [ht] at hi; contradiction
      | brIf cond bid args elseBid elseArgs => simp only [ht] at hi; contradiction
      | switch scrut targets default args => simp only [ht] at hi; contradiction
      | callIndirect expected table selector fnArgs dsts cont contArgs =>
        simp only [ht] at hi; contradiction
      | ret vals => simp only [ht] at hi; contradiction


/-- A checked site yields a `Good` callee and in-range transfer targets. -/
public theorem good_of_check (site : Fmir.InlineFunc.Site) (checked : site.check = true) :
    Good site.callee ∧
      (∀ (i : Nat) (a : Fmir.Arm), site.callee.arms[i]? = some a →
        (transferTargets a.transfer).all (· < site.callee.arms.size) = true) := by
  unfold Fmir.InlineFunc.Site.check at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  have arms := checked.2
  have hall : ∀ (i : Nat) (a : Fmir.Arm), site.callee.arms[i]? = some a →
      (a.params.map Prod.fst).Nodup ∧
      (a.params.map Prod.fst).all (· < site.callee.nVals) ∧
      (transferVals a.transfer).all (· < site.callee.nVals) ∧
      (transferTargets a.transfer).all (· < site.callee.arms.size) ∧
      Smir.Relocate.fits site.callee.nVals a.ops := by
    intro i a found
    have bound : i < site.callee.arms.size := (Array.getElem?_eq_some_iff.mp found).1
    have h := (Array.all_iff_forall.mp arms) i bound ⟨Nat.zero_le _, bound⟩
    rw [Array.getElem?_eq_getElem bound] at found
    injection found with h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h
  constructor
  · constructor
    · intro i a found
      exact (hall i a found).2.2.2.2
    · intro i a found
      exact ⟨(hall i a found).1, (hall i a found).2.1⟩
    · intro i a found
      exact (hall i a found).2.2.1
  · intro i a found
    exact (hall i a found).2.2.2.1


/-- A checked site has a real entry arm, so dispatch cannot alias the
landing arm by jumping past the callee CFG. -/
public theorem entry_bound_of_check (site : Fmir.InlineFunc.Site)
    (checked : site.check = true) : site.callee.entry < site.callee.arms.size := by
  by_cases bound : site.callee.entry < site.callee.arms.size
  · exact bound
  · unfold Fmir.InlineFunc.Site.check at checked
    rw [decide_eq_false bound] at checked
    simp at checked

/-- Named checker facts. Extracted once from the checker's Boolean
conjunction so downstream proofs never destructure the chain by hand. -/
public structure CheckedSite (site : Fmir.InlineFunc.Site) : Prop where
  argsRoom : site.args.all (· < site.callerSlots) = true
  arity : site.args.length = site.paramTypes.length ∧ site.paramTypes.length ≤ site.callee.nVals
  entryOk : site.entryOk = true
  entryBound : site.callee.entry < site.callee.arms.size
  dstRoom : site.dsts.all (· < site.callerSlots) = true
  unique : site.dsts.Nodup ∧ site.dsts.length = site.resultTypes.length
  resultRoom : site.results.all (· < site.callerSlots) = true
  contFits : Smir.Relocate.fits site.callerSlots site.continuationOps = true
  arms : site.callee.arms.all (fun a =>
    (a.params.map Prod.fst).Nodup &&
    (a.params.map Prod.fst).all (· < site.callee.nVals) &&
    (transferVals a.transfer).all (· < site.callee.nVals) &&
    (transferTargets a.transfer).all (· < site.callee.arms.size) &&
    Smir.Relocate.fits site.callee.nVals a.ops) = true

public theorem checkedSite (site : Fmir.InlineFunc.Site) (checked : site.check = true) :
    CheckedSite site := by
  unfold Fmir.InlineFunc.Site.check at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨argsRoom, arity⟩, entryOk⟩, entryBound⟩, dstRoom⟩, unique⟩, resultRoom⟩,
      contFits⟩, arms⟩ := checked
  exact ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom, contFits, arms⟩

/-- The dispatch tick of the spliced program, stated in the embedded-frame
form: the combined initial state is the caller environment prefixed to the
callee's fresh frame, and the dispatch binds the positional arguments into
that frame exactly as SMIR's `execCall` does with `mkFrame`. -/
public theorem dispatchStep (site : Site) (checked : site.check = true)
    (callerEnv : Array Value) (calleeFrame : St)
    (envSize : callerEnv.size = site.callerSlots)
    (frameSize : calleeFrame.env.size = site.callee.nVals)
    (vals : List Value)
    (read : site.args.map (fun id => callerEnv[id]?.getD (.i32 0)) = vals)
    (typed : vals.map Value.ty = site.paramTypes) :
    ∃ bound,
      Fmir.step site.program.arms 0 (Relocate.embed callerEnv #[] calleeFrame) =
        .next (1 + site.callee.entry) (Relocate.embed callerEnv #[] bound) ∧
      Smir.bindDsts calleeFrame (List.range site.args.length) vals = some bound ∧
      bound.env.size = site.callee.nVals := by
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have found : site.callee.arms[site.callee.entry]? =
      some site.callee.arms[site.callee.entry] := Array.getElem?_eq_getElem entryBound
  unfold Site.entryOk at entryOk
  rw [found] at entryOk
  simp only [decide_eq_true_eq, Option.all_some] at entryOk
  have entryParams : site.callee.arms[site.callee.entry].params =
      (List.range site.args.length).zip site.paramTypes := entryOk
  rw [← envSize] at argsRoom
  -- the positional parameter slots are in bounds of the callee frame
  have fstSlots : ((List.range site.args.length).zip site.paramTypes).map Prod.fst =
      List.range site.args.length := by
    rw [List.map_fst_zip (by
      rw [List.length_range, arity.1]
      exact Nat.le_refl _)]
  have frameRoom : (((List.range site.args.length).zip site.paramTypes).map Prod.fst).all
      (· < calleeFrame.env.size) = true := by
    rw [fstSlots, List.all_eq_true]
    intro i hi
    have hlen : i < site.paramTypes.length := by
      have : i < site.args.length := List.mem_range.mp hi
      rw [arity.1] at this
      exact this
    rw [frameSize]
    exact decide_eq_true (Nat.lt_of_lt_of_le hlen arity.2)
  have step := enterStep callerEnv #[] site.callee (1 + site.callee.arms.size)
    site.dsts site.resultTypes site.continuationOps site.results
    calleeFrame site.args site.callee.arms[site.callee.entry]
    ((List.range site.args.length).zip site.paramTypes)
    found entryParams argsRoom frameRoom
  have progEq : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  rw [envSize] at step
  rw [progEq, step]
  simp only [read, typed, fstSlots]
  -- the positional binding into the fresh frame always succeeds
  have lenEq : vals.length = site.args.length := by
    rw [← read]
    exact List.length_map ..
  have bounds : (List.range site.args.length).all (· < calleeFrame.env.size) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hlen : i < site.paramTypes.length := by
      have : i < site.args.length := List.mem_range.mp hi
      rw [arity.1] at this
      exact this
    rw [frameSize]
    exact decide_eq_true (Nat.lt_of_lt_of_le hlen arity.2)
  have nodupRange : (List.range site.args.length).Nodup := List.nodup_range
  have sndZip : ((List.range site.args.length).zip site.paramTypes).map Prod.snd =
      site.paramTypes := by
    rw [List.map_snd_zip (by
      rw [List.length_range, arity.1]
      exact Nat.le_refl _)]
  have lenRange : (List.range site.args.length).length = vals.length := by
    rw [List.length_range, lenEq]
  have bindOk : ∃ bound, Smir.bindDsts calleeFrame (List.range site.args.length) vals = some bound := by
    have cond : ((List.range site.args.length).length == vals.length &&
        (List.range site.args.length).all (· < calleeFrame.env.size)) = true := by
      rw [List.length_range, lenEq, Bool.and_eq_true]
      exact ⟨by simp, bounds⟩
    rw [bindDsts, cond]
    exact ⟨_, rfl⟩
  obtain ⟨bound, hbound⟩ := bindOk
  rw [hbound]
  rw [sndZip]
  rw [ite_eq_left (by
    constructor
    · rfl
    · exact nodupRange)]
  exact ⟨bound, rfl, rfl, by
    have hsz := bindDsts_size calleeFrame (List.range site.args.length) vals bound hbound
    rw [hsz]
    exact frameSize⟩

/-- The dispatch tick when the argument types do *not* match the entry
parameters: FMIR traps `unreachable` immediately. -/
public theorem dispatchStep_trap (site : Site) (checked : site.check = true)
    (callerEnv : Array Value) (calleeFrame : St)
    (envSize : callerEnv.size = site.callerSlots)
    (frameSize : calleeFrame.env.size = site.callee.nVals)
    (vals : List Value)
    (read : site.args.map (fun id => callerEnv[id]?.getD (.i32 0)) = vals)
    (mismatch : vals.map Value.ty ≠ site.paramTypes) :
    Fmir.step site.program.arms 0 (Relocate.embed callerEnv #[] calleeFrame) =
      .trap .unreachable := by
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have found : site.callee.arms[site.callee.entry]? =
      some site.callee.arms[site.callee.entry] := Array.getElem?_eq_getElem entryBound
  unfold Site.entryOk at entryOk
  rw [found] at entryOk
  simp only [decide_eq_true_eq, Option.all_some] at entryOk
  have entryParams : site.callee.arms[site.callee.entry].params =
      (List.range site.args.length).zip site.paramTypes := entryOk
  rw [← envSize] at argsRoom
  have fstSlots : ((List.range site.args.length).zip site.paramTypes).map Prod.fst =
      List.range site.args.length := by
    rw [List.map_fst_zip (by
      rw [List.length_range, arity.1]
      exact Nat.le_refl _)]
  have frameRoom : (((List.range site.args.length).zip site.paramTypes).map Prod.fst).all
      (· < calleeFrame.env.size) = true := by
    rw [fstSlots, List.all_eq_true]
    intro i hi
    have hlen : i < site.paramTypes.length := by
      have : i < site.args.length := List.mem_range.mp hi
      rw [arity.1] at this
      exact this
    rw [frameSize]
    exact decide_eq_true (Nat.lt_of_lt_of_le hlen arity.2)
  have step := enterStep callerEnv #[] site.callee (1 + site.callee.arms.size)
    site.dsts site.resultTypes site.continuationOps site.results
    calleeFrame site.args site.callee.arms[site.callee.entry]
    ((List.range site.args.length).zip site.paramTypes)
    found entryParams argsRoom frameRoom
  have progEq : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  rw [envSize] at step
  rw [progEq, step]
  simp only [read, fstSlots]
  have sndZip : ((List.range site.args.length).zip site.paramTypes).map Prod.snd =
      site.paramTypes := by
    rw [List.map_snd_zip (by
      rw [List.length_range, arity.1]
      exact Nat.le_refl _)]
  rw [sndZip]
  rw [ite_eq_right (by
    intro hcon
    exact mismatch hcon.1)]

/-- A finished FMIR run is sticky: extra ticks cannot change a non-timeout
outcome, at any block or state. -/
public theorem run_sticky (arms : Array Fmir.Arm) (r : Smir.Res) (hnt : r ≠ .timeout) :
    ∀ (f g : Nat) (pc : BlockId) (st : St), f ≤ g →
      Fmir.run arms f pc st = r → Fmir.run arms g pc st = r := by
  intro f g pc st
  induction g generalizing f pc st with
  | zero =>
    intro le h
    have f0 : f = 0 := Nat.le_zero.mp le
    rw [f0] at h
    exact absurd h.symm hnt
  | succ g ih =>
    intro le h
    cases f with
    | zero => exact absurd h.symm hnt
    | succ e =>
      have ele : e ≤ g := Nat.le_of_succ_le_succ le
      unfold Fmir.run at h ⊢
      cases hs : Fmir.step arms pc st with
      | next dst next =>
        simp only [hs] at h ⊢
        exact ih e dst next ele h
      | ret vals mem => simp only [hs] at h ⊢; exact h
      | trap t => simp only [hs] at h ⊢; exact h

/-- The lowered callee's own program is exactly the block-to-arm image of the
SMIR function: entry, slots, and arms all agree. -/
public theorem lower_shape (calleeFunc : Func) (p : Fmir.Program)
    (lowered : Fmir.FromSmir.lower calleeFunc = some p) :
    p.entry = calleeFunc.entry ∧ p.nVals = calleeFunc.nVals ∧
      p.arms = calleeFunc.blocks.map Fmir.FromSmir.arm := by
  unfold Fmir.FromSmir.lower at lowered
  split at lowered
  · next checked =>
    cases lowered
    refine ⟨rfl, rfl, rfl⟩
  · contradiction

/-- The callee-side correspondence: the lowered callee's FMIR run agrees with
SMIR's `execBlock` on the source function, at the shared callee frame. -/
public theorem calleeAgrees (funcs : Array Func) (calleeFunc : Func) (p : Fmir.Program)
    (lowered : Fmir.FromSmir.lower calleeFunc = some p)
    (frame : St)
    (k : Nat) (bid : BlockId) :
    Fmir.run p.arms k bid frame =
      Smir.execBlock calleeFunc.blocks funcs (2 * k) bid frame := by
  obtain ⟨hentry, hnvals, harms⟩ := lower_shape calleeFunc p lowered
  have checked : calleeFunc.blocks.all (fun blk => Fmir.FromSmir.callFree blk.term) = true := by
    unfold Fmir.FromSmir.lower at lowered
    split at lowered
    · next c => cases lowered; exact c
    · contradiction
  rw [harms]
  exact Flatten.run_agrees calleeFunc.blocks funcs checked k bid frame

/-- FMIR runs never produce an intermediate `.ok` state. -/
public theorem fmir_noOk (arms : Array Fmir.Arm) (n : Nat) :
    ∀ (pc : BlockId) (st : St) (r : Res), Fmir.run arms n pc st = r → ∀ s, r ≠ .ok s := by
  induction n with
  | zero =>
    intro pc st r h s hc
    rw [Fmir.run] at h
    rw [← h] at hc
    cases hc
  | succ n ih =>
    intro pc st r h s hc
    rw [Fmir.run] at h
    cases hs : Fmir.step arms pc st with
    | next dst next =>
      rw [hs] at h
      exact ih dst next r h s hc
    | ret vals m =>
      rw [hs] at h
      rw [← h] at hc
      cases hc
    | trap t =>
      rw [hs] at h
      rw [← h] at hc
      cases hc

/-- Frame-general, run-level call-inlining composition. Instead of comparing
whole `Fmir.exec` against `Smir.execFunc`, this starts from an arbitrary caller
prefix `frame` of the caller's slot count and compares the spliced program's
*run* from arm 0 against SMIR's `execBlock` of the caller's entry block. An
already-spliced program can be verified at this level and then serve as a
callee in a further splice. -/
public theorem lower_run_gen (funcs : Array Func) (site : Site)
    (checked : site.check = true)
    (caller : Func)
    (calleeFunc : Func) (target : FuncId) (hcal : funcs[target]? = some calleeFunc)
    (nvalsEq : site.callee.nVals = calleeFunc.nVals) (k : Nat)
    (sim : ∀ (frame : St),
      Fmir.run site.callee.arms k site.callee.entry frame =
        Smir.execBlock calleeFunc.blocks funcs (2 * k) calleeFunc.entry frame)
    (paramAgree : site.paramTypes = calleeFunc.signature.params)
    (resAgree : site.resultTypes = calleeFunc.signature.results)
    (slotAgree : site.callerSlots = caller.nVals)
    (callBlock contBlock : Block) (callId contId : BlockId)
    (b0 : caller.blocks[callId]? = some callBlock)
    (contFound : caller.blocks[contId]? = some contBlock)
    (callTerm : callBlock.term = .call target site.args site.dsts contId [])
    (contTerm : contBlock.term = .ret site.results)
    (shape : callBlock.body = #[] ∧ contBlock.params = [])
    (contBody : contBlock.body = site.continuationOps)
    (frame : Array Value) (frameSize : frame.size = caller.nVals) (mem : ByteArray)
    (frameRoom : site.args.all (· < frame.size) = true)
    (typed : (site.args.map (fun id =>
        (frame[id]?).getD (Value.i32 0))).map Value.ty = site.paramTypes)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (frame[id]?).getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.run site.program.arms (k + 2) site.program.entry
        (Relocate.embed frame #[] (Smir.mkFrame calleeFunc #[] mem)) =
      Smir.execBlock caller.blocks funcs (2 * k + 2) callId ⟨frame, mem⟩ := by
  -- the call block lookup and its empty body
  have entryBlock : caller.blocks[callId]? = some callBlock := b0
  have bodyRun : StraightLine.execFrom ⟨frame, mem⟩
      callBlock.body.toList = .ok ⟨frame, mem⟩ := by
    rw [shape.1]
    rfl
  rw [Cfg.execBlock_unfold caller.blocks funcs callId
    ⟨frame, mem⟩ callBlock entryBlock (2 * k + 1), bodyRun]
  rw [callTerm]
  simp only
  rw [Smir.execTerm.eq_def]
  simp only [Smir.execCall, hcal]
  -- the call arguments read successfully: every site arg is a caller slot
  have envLen : frame.size = caller.nVals := frameSize
  have readRoom : site.args.all (· < frame.size) = true := frameRoom
  obtain ⟨vals, readOK, lenOK⟩ := Revold.Theorems.InlineLeaf.read_call ⟨frame, mem⟩ site.args readRoom
  -- the execCall guards, stated on the List before the valsForm rewrite
  have valsForm : vals = site.args.map (fun id =>
      (frame[id]?).getD (Value.i32 0)) :=
    Revold.Theorems.InlineLeaf.mapM_getD _ _ _ _ readOK
  rw [valsForm] at lenOK
  -- the guards, stated on the mapM witness `vals` that the reduced goal binds
  have guardRoom : vals.length ≤ calleeFunc.nVals := by
    rw [valsForm, lenOK]
    have h := (checkedSite site checked).arity.2
    rw [← (checkedSite site checked).arity.1] at h
    rw [nvalsEq] at h
    exact h
  have guardTyped : vals.map Value.ty = calleeFunc.signature.params := by
    rw [valsForm, typed, paramAgree]
  simp only [Smir.callArgs, readOK, guardRoom, List.size_toArray, guardTyped, true_and]
  -- SMIR's callee run is the FMIR run (`sim`)
  rw [← sim (Smir.mkFrame calleeFunc vals.toArray mem)]
  -- the dispatch tick
  have ebound := entry_bound_of_check site checked
  have entryArm : site.callee.arms[site.callee.entry]? =
      some site.callee.arms[site.callee.entry] := Array.getElem?_eq_getElem ebound
  have frameSz : (Smir.mkFrame calleeFunc #[] mem).env.size = site.callee.nVals := by
    rw [nvalsEq]
    exact Revold.Theorems.InlineLeaf.frame_size calleeFunc #[] mem
  have step := dispatchStep site checked frame
    (Smir.mkFrame calleeFunc #[] mem) (by rw [frameSize, ← slotAgree])
    frameSz vals (by
      have h : site.args.map (fun id => frame[id]?.getD (Value.i32 0)) = vals :=
        valsForm.symm
      simp [h]) (by rw [valsForm]; exact typed)
  obtain ⟨bound, hstep, hbind, hsize⟩ := step
  -- the spliced run at k+2 from arm 0: one dispatch tick then k+1
  show Fmir.run site.program.arms ((k + 1) + 1) 0
      (Relocate.embed frame #[] (Smir.mkFrame calleeFunc #[] mem)) = _
  rw [Fmir.run.eq_def]
  dsimp only
  show (match Fmir.step site.program.arms 0 _ with
        | .next dst next => Fmir.run site.program.arms (k + 1) dst next
        | .ret v m => .ret v m
        | .trap reason => .trap reason) = _
  rw [hstep]
  simp only
  -- the bound state is the mkFrame frame for vals
  have lenVals : vals.length = site.args.length := by
    rw [valsForm]; exact lenOK
  have hinit := Revold.Theorems.InlineLeaf.bindFrame_init calleeFunc vals mem guardRoom
  rw [lenVals] at hinit
  rw [hbind] at hinit
  have hboundEq : bound = Smir.mkFrame calleeFunc vals.toArray mem :=
    Option.some.inj hinit
  rw [hboundEq]
  -- the spliced program is the emit of the site, with the caller env as prefix
  have progIs : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  have beforeSz : frame.size = site.callerSlots := by
    rw [frameSize, ← slotAgree]
  -- splicedAgrees at the callee entry
  have agrees := splicedAgrees frame #[] site.callee
    site.args site.dsts site.resultTypes site.continuationOps site.results
    (good_of_check site checked).1
    (Smir.mkFrame calleeFunc vals.toArray mem)
    (by
      rw [Revold.Theorems.InlineLeaf.frame_size]
      exact nvalsEq.symm)
    (by
      have h := (checkedSite site checked).dstRoom
      rwa [← beforeSz] at h)
    (checkedSite site checked).unique.1
    (checkedSite site checked).unique.2
    (by
      have h := (checkedSite site checked).contFits
      rwa [← beforeSz] at h)
    (by
      have h := (checkedSite site checked).resultRoom
      rwa [← beforeSz] at h)
    (good_of_check site checked).2
    k site.callee.entry ebound
  -- case on the callee's run at budget k
  cases calleeRun : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc vals.toArray mem) with
  | timeout =>
    -- excluded by `finishes` (stated in the expanded map form)
    have fin2 : Fmir.run site.callee.arms k site.callee.entry
        (Smir.mkFrame calleeFunc vals.toArray mem) ≠ .timeout := by
      simpa [valsForm] using finishes
    exact absurd calleeRun fin2
  | trap t =>
    simp only [calleeRun] at agrees ⊢
    rw [progIs, ← beforeSz]
    simp only [ite_true]
    rw [show site.callee.arms.size + 1 = 1 + site.callee.arms.size from Nat.add_comm ..] at agrees
    -- the splice traps within k ticks; an extra tick keeps the trap
    have sticky := run_sticky (emit site.callee frame.size
      frame.size (1 + site.callee.arms.size) site.args site.dsts
      site.resultTypes site.continuationOps site.results).arms (.trap t)
      (by intro h; cases h) k (k + 1) (1 + site.callee.entry)
      (Relocate.embed frame #[] (Smir.mkFrame calleeFunc vals.toArray mem))
      (Nat.le_succ k) agrees
    rw [sticky]
  | ret results mem' =>
    simp only [calleeRun] at agrees ⊢
    rw [progIs, ← beforeSz]
    simp only [ite_true]
    rw [show site.callee.arms.size + 1 = 1 + site.callee.arms.size from Nat.add_comm ..] at agrees
    rw [agrees]
    -- the result types agree by the site's signature facts
    have resEq : calleeFunc.signature.results = site.resultTypes := resAgree.symm
    rw [resEq]
    unfold portRet portBound
    by_cases typedRes : results.map Value.ty = site.resultTypes
    · rw [ite_eq_left typedRes, ite_eq_left typedRes]
      cases hbd : Smir.bindDsts ⟨frame, mem'⟩ site.dsts results with
      | none => rfl
      | some bnd =>
        dsimp only
        -- the continuation block binds no parameters
        have paramsNil : Smir.bindParams caller.blocks contId [] bnd = some bnd :=
          Cfg.bindParams_nil caller.blocks contId bnd contBlock contFound shape.2
        rw [paramsNil]
        simp only
        -- the continuation is the ret block: execBlock at 2k = runInstrs + ret
        have kpos : 0 < k := by
          cases k with
          | zero =>
            simp only [Fmir.run] at calleeRun
            exact absurd calleeRun (by intro h; cases h)
          | succ _ => exact Nat.succ_pos _
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have fuelEq : (2 : Nat) * (k' + 1) = 2 * k' + 2 := by omega
        rw [fuelEq]
        rw [Revold.Theorems.InlineLeaf.finish_exec caller.blocks funcs contId bnd contBlock
          contFound site.results contTerm (2 * k')]
        rw [← contBody]
        rfl
    · rw [ite_eq_right typedRes, ite_eq_right typedRes]
  | ok st =>
    exact absurd calleeRun (fmir_noOk _ _ _ _ _ rfl st)





/-- The composition with `typed` dropped: the argument types need not match the
callee's parameters statically, because both sides trap `.unreachable` on a
runtime type mismatch (SMIR's `execCall` guard, FMIR's dispatch `bindArgs`). -/
public theorem lower_run_gen_untyped (funcs : Array Func) (site : Site)
    (checked : site.check = true)
    (caller : Func)
    (calleeFunc : Func) (target : FuncId) (hcal : funcs[target]? = some calleeFunc)
    (nvalsEq : site.callee.nVals = calleeFunc.nVals) (k : Nat)
    (sim : ∀ (frame : St),
      Fmir.run site.callee.arms k site.callee.entry frame =
        Smir.execBlock calleeFunc.blocks funcs (2 * k) calleeFunc.entry frame)
    (paramAgree : site.paramTypes = calleeFunc.signature.params)
    (resAgree : site.resultTypes = calleeFunc.signature.results)
    (slotAgree : site.callerSlots = caller.nVals)
    (callBlock contBlock : Block) (callId contId : BlockId)
    (b0 : caller.blocks[callId]? = some callBlock)
    (contFound : caller.blocks[contId]? = some contBlock)
    (callTerm : callBlock.term = .call target site.args site.dsts contId [])
    (contTerm : contBlock.term = .ret site.results)
    (shape : callBlock.body = #[] ∧ contBlock.params = [])
    (contBody : contBlock.body = site.continuationOps)
    (frame : Array Value) (frameSize : frame.size = caller.nVals) (mem : ByteArray)
    (frameRoom : site.args.all (· < frame.size) = true)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (frame[id]?).getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.run site.program.arms (k + 2) site.program.entry
        (Relocate.embed frame #[] (Smir.mkFrame calleeFunc #[] mem)) =
      Smir.execBlock caller.blocks funcs (2 * k + 2) callId ⟨frame, mem⟩ := by
  by_cases htyped : (site.args.map (fun id =>
      (frame[id]?).getD (Value.i32 0))).map Value.ty = site.paramTypes
  · exact lower_run_gen funcs site checked caller calleeFunc target hcal nvalsEq k sim
      paramAgree resAgree slotAgree callBlock contBlock callId contId b0 contFound
      callTerm contTerm shape contBody frame frameSize mem frameRoom htyped finishes
  · -- both sides trap `.unreachable` on the argument type mismatch
    have envLen : frame.size = caller.nVals := frameSize
    have readRoom : site.args.all (· < frame.size) = true := frameRoom
    obtain ⟨vals, readOK, lenOK⟩ :=
      Revold.Theorems.InlineLeaf.read_call ⟨frame, mem⟩ site.args readRoom
    have valsForm : vals = site.args.map (fun id =>
        (frame[id]?).getD (Value.i32 0)) :=
      Revold.Theorems.InlineLeaf.mapM_getD _ _ _ _ readOK
    -- FMIR side: the dispatch tick traps
    have frameSz : (Smir.mkFrame calleeFunc #[] mem).env.size = site.callee.nVals := by
      rw [nvalsEq]
      exact Revold.Theorems.InlineLeaf.frame_size calleeFunc #[] mem
    have step := dispatchStep_trap site checked frame (Smir.mkFrame calleeFunc #[] mem)
      (by rw [frameSize, ← slotAgree]) frameSz vals
      (by have h : site.args.map (fun id => frame[id]?.getD (Value.i32 0)) = vals :=
            valsForm.symm
          simp [h])
      (by rw [valsForm]; exact htyped)
    have progEntry : site.program.entry = 0 := rfl
    have lhs : Fmir.run site.program.arms (k + 2) site.program.entry
        (Relocate.embed frame #[] (Smir.mkFrame calleeFunc #[] mem)) = .trap .unreachable := by
      show Fmir.run site.program.arms ((k + 1) + 1) 0 _ = _
      rw [Fmir.run.eq_def]
      dsimp only
      show (match Fmir.step site.program.arms 0 _ with
            | .next dst next => Fmir.run site.program.arms (k + 1) dst next
            | .ret v m => .ret v m
            | .trap reason => .trap reason) = _
      rw [step]
    -- SMIR side: execCall's type guard fails
    have entryBlock : caller.blocks[callId]? = some callBlock := b0
    have bodyRun : StraightLine.execFrom ⟨frame, mem⟩
        callBlock.body.toList = .ok ⟨frame, mem⟩ := by
      rw [shape.1]
      rfl
    rw [lhs]
    rw [Cfg.execBlock_unfold caller.blocks funcs callId
      ⟨frame, mem⟩ callBlock entryBlock (2 * k + 1), bodyRun]
    rw [callTerm]
    simp only
    rw [Smir.execTerm.eq_def]
    simp only [Smir.execCall, hcal]
    have guardFails : ¬ (vals.map Value.ty = calleeFunc.signature.params) := by
      rw [valsForm, ← paramAgree]
      exact htyped
    simp only [Smir.callArgs, readOK]
    rw [ite_eq_right (by
      intro hcon
      exact guardFails hcon.2)]

/-- Generalized whole-function call-site composition, derived from the
frame-general run-level `lower_run_gen`: the callee's FMIR program only needs
to simulate SMIR's `execBlock` (same entry, same slot count), not be literally
the `FromSmir` image. -/
public theorem lower_exec_gen_untyped (funcs : Array Func) (fid : FuncId) (site : Site)
    (checked : site.check = true)
    (caller : Func) (hcaller : funcs[fid]? = some caller)
    (calleeFunc : Func) (target : FuncId) (hcal : funcs[target]? = some calleeFunc)
    (nvalsEq : site.callee.nVals = calleeFunc.nVals) (k : Nat)
    (sim : ∀ (frame : St),
      Fmir.run site.callee.arms k site.callee.entry frame =
        Smir.execBlock calleeFunc.blocks funcs (2 * k) calleeFunc.entry frame)
    (paramAgree : site.paramTypes = calleeFunc.signature.params)
    (resAgree : site.resultTypes = calleeFunc.signature.results)
    (slotAgree : site.callerSlots = caller.nVals)
    (callBlock contBlock : Block) (contId : BlockId)
    (b0 : caller.blocks[0]? = some callBlock)
    (contFound : caller.blocks[contId]? = some contBlock)
    (callTerm : callBlock.term = .call target site.args site.dsts contId [])
    (contTerm : contBlock.term = .ret site.results)
    (shape : caller.entry = 0 ∧ callBlock.body = #[] ∧ contBlock.params = [])
    (contBody : contBlock.body = site.continuationOps)
    (args : List Value) (mem : ByteArray)
    (fit : args.length ≤ caller.nVals)
    (frameRoom : site.args.all (· < caller.nVals) = true)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.exec site.program (k + 2) args mem =
      Smir.execFunc funcs fid (2 * k + 2) args mem := by
  rw [Func.execFunc_entry funcs fid caller (2 * k + 2) args mem hcaller]
  -- the spliced entry state is the caller prefix with a fresh callee frame
  have emitNVals : site.program.nVals = caller.nVals + site.callee.nVals := by
    unfold Site.program Fmir.InlineFunc.emit
    rw [slotAgree]
  have mkFrameNil : (Smir.mkFrame calleeFunc #[] mem).env =
      Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals := by
    simp [Smir.mkFrame, Revold.Theorems.InlineLeaf.zeros]
  have envEq : List.foldl (fun e i => e.set! i args[i]!)
      (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
      (List.range args.length)
      = Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env := by
    rw [show (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
        = Revold.Theorems.InlineLeaf.zeros (caller.nVals + site.callee.nVals) from rfl]
    rw [nvalsEq, Revold.Theorems.InlineLeaf.zeros_add,
      Revold.Theorems.InlineLeaf.append_arg_writes
        (Revold.Theorems.InlineLeaf.zeros caller.nVals)
        (Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals)
        args (List.range args.length) (by
        intro i hi
        rw [Revold.Theorems.InlineLeaf.zeros_size]
        exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) fit)]
    rw [mkFrameNil]
    rfl
  have initIs : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env,
      mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := by
    unfold Relocate.embed
    rfl
  unfold Fmir.exec
  rw [emitNVals]
  show Fmir.run site.program.arms (k + 2) site.program.entry
      (⟨List.foldl (fun e i => e.set! i args[i]!)
          (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
          (List.range args.length), mem⟩ : St) = _
  rw [envEq]
  have h := lower_run_gen_untyped funcs site checked caller calleeFunc target hcal nvalsEq k sim
    paramAgree resAgree
    slotAgree callBlock contBlock 0 contId b0 contFound callTerm contTerm
    ⟨shape.2.1, shape.2.2⟩ contBody
    (Func.entryEnv caller args) (Func.entryEnv_length caller args) mem
    (by rw [Func.entryEnv_length]; exact frameRoom)
    finishes
  have progEntry : site.program.entry = 0 := rfl
  rw [progEntry, shape.1]
  have hembed : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env,
      mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := rfl
  rw [hembed]
  exact h

/-- Generalized whole-function call-site composition, derived from the
frame-general run-level `lower_run_gen`: the callee's FMIR program only needs
to simulate SMIR's `execBlock` (same entry, same slot count), not be literally
the `FromSmir` image. -/
public theorem lower_exec_gen (funcs : Array Func) (fid : FuncId) (site : Site)
    (checked : site.check = true)
    (caller : Func) (hcaller : funcs[fid]? = some caller)
    (calleeFunc : Func) (target : FuncId) (hcal : funcs[target]? = some calleeFunc)
    (nvalsEq : site.callee.nVals = calleeFunc.nVals) (k : Nat)
    (sim : ∀ (frame : St),
      Fmir.run site.callee.arms k site.callee.entry frame =
        Smir.execBlock calleeFunc.blocks funcs (2 * k) calleeFunc.entry frame)
    (paramAgree : site.paramTypes = calleeFunc.signature.params)
    (resAgree : site.resultTypes = calleeFunc.signature.results)
    (slotAgree : site.callerSlots = caller.nVals)
    (callBlock contBlock : Block) (contId : BlockId)
    (b0 : caller.blocks[0]? = some callBlock)
    (contFound : caller.blocks[contId]? = some contBlock)
    (callTerm : callBlock.term = .call target site.args site.dsts contId [])
    (contTerm : contBlock.term = .ret site.results)
    (shape : caller.entry = 0 ∧ callBlock.body = #[] ∧ contBlock.params = [])
    (contBody : contBlock.body = site.continuationOps)
    (args : List Value) (mem : ByteArray)
    (fit : args.length ≤ caller.nVals)
    (frameRoom : site.args.all (· < caller.nVals) = true)
    (typed : (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map Value.ty = site.paramTypes)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.exec site.program (k + 2) args mem =
      Smir.execFunc funcs fid (2 * k + 2) args mem := by
  rw [Func.execFunc_entry funcs fid caller (2 * k + 2) args mem hcaller]
  -- the spliced entry state is the caller prefix with a fresh callee frame
  have emitNVals : site.program.nVals = caller.nVals + site.callee.nVals := by
    unfold Site.program Fmir.InlineFunc.emit
    rw [slotAgree]
  have mkFrameNil : (Smir.mkFrame calleeFunc #[] mem).env =
      Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals := by
    simp [Smir.mkFrame, Revold.Theorems.InlineLeaf.zeros]
  have envEq : List.foldl (fun e i => e.set! i args[i]!)
      (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
      (List.range args.length)
      = Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env := by
    rw [show (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
        = Revold.Theorems.InlineLeaf.zeros (caller.nVals + site.callee.nVals) from rfl]
    rw [nvalsEq, Revold.Theorems.InlineLeaf.zeros_add,
      Revold.Theorems.InlineLeaf.append_arg_writes
        (Revold.Theorems.InlineLeaf.zeros caller.nVals)
        (Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals)
        args (List.range args.length) (by
        intro i hi
        rw [Revold.Theorems.InlineLeaf.zeros_size]
        exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) fit)]
    rw [mkFrameNil]
    rfl
  have initIs : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env,
      mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := by
    unfold Relocate.embed
    rfl
  unfold Fmir.exec
  rw [emitNVals]
  show Fmir.run site.program.arms (k + 2) site.program.entry
      (⟨List.foldl (fun e i => e.set! i args[i]!)
          (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
          (List.range args.length), mem⟩ : St) = _
  rw [envEq]
  have h := lower_run_gen funcs site checked caller calleeFunc target hcal nvalsEq k sim
    paramAgree resAgree
    slotAgree callBlock contBlock 0 contId b0 contFound callTerm contTerm
    ⟨shape.2.1, shape.2.2⟩ contBody
    (Func.entryEnv caller args) (Func.entryEnv_length caller args) mem
    (by rw [Func.entryEnv_length]; exact frameRoom)
    typed finishes
  have progEntry : site.program.entry = 0 := rfl
  rw [progEntry, shape.1]
  have hembed : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env,
      mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := rfl
  rw [hembed]
  exact h

/-- The original composition as a corollary of `lower_exec_gen`, with the
`FromSmir` lowering supplying the callee simulation. -/
public theorem lower_exec (funcs : Array Func) (fid : FuncId) (site : Site)
    (checked : site.check = true)
    (caller : Func) (hcaller : funcs[fid]? = some caller)
    (calleeFunc : Func) (target : FuncId) (hcal : funcs[target]? = some calleeFunc)
    (lowered : Fmir.FromSmir.lower calleeFunc = some site.callee)
    (paramAgree : site.paramTypes = calleeFunc.signature.params)
    (resAgree : site.resultTypes = calleeFunc.signature.results)
    (slotAgree : site.callerSlots = caller.nVals)
    (callBlock contBlock : Block) (contId : BlockId)
    (b0 : caller.blocks[0]? = some callBlock)
    (contFound : caller.blocks[contId]? = some contBlock)
    (callTerm : callBlock.term = .call target site.args site.dsts contId [])
    (contTerm : contBlock.term = .ret site.results)
    (shape : caller.entry = 0 ∧ callBlock.body = #[] ∧ contBlock.params = [])
    (contBody : contBlock.body = site.continuationOps)
    (k : Nat) (args : List Value) (mem : ByteArray)
    (fit : args.length ≤ caller.nVals)
    (frameRoom : site.args.all (· < caller.nVals) = true)
    (typed : (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map Value.ty = site.paramTypes)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.exec site.program (k + 2) args mem =
      Smir.execFunc funcs fid (2 * k + 2) args mem :=
  lower_exec_gen funcs fid site checked caller hcaller calleeFunc target hcal
    (lower_shape calleeFunc site.callee lowered).2.1
    k
    (fun frame => by
      rw [calleeAgrees funcs calleeFunc site.callee lowered frame k site.callee.entry]
      rw [(lower_shape calleeFunc site.callee lowered).1])
    paramAgree resAgree slotAgree callBlock contBlock contId b0 contFound callTerm contTerm
    shape contBody args mem fit frameRoom typed finishes
/-- The recognizer-level capstone: whenever the recognizer accepts a caller
and `Site.check` passes, the spliced program's run at `k + 2` FMIR ticks
equals SMIR's execution of the caller at `2 * (k + 2)` fuel. All structural
hypotheses of `lower_exec` are extracted from the recognizer output; only two
semantic side conditions remain: the call arguments' static types match the
callee signature (`typed`), and the callee settles within budget `k`
(`finishes`). -/
public theorem lower_exec_of_lower (funcs : Array Func) (fid : FuncId)
    (site : Site) (p : Fmir.Program)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site)
    (checked : site.check = true)
    (prog : site.program = p)
    (k : Nat) (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals)
    (finishes : ∀ (caller calleeFunc : Func), funcs[fid]? = some caller →
      Fmir.run site.callee.arms k site.callee.entry
        (Smir.mkFrame calleeFunc
          (site.args.map (fun id =>
            (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.exec p (k + 2) args mem =
      Smir.execFunc funcs fid (2 * k + 2) args mem := by
  -- structural shape from the recognizer
  obtain ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
    hcaller, hcal, hlowered, hsiteCal, hentry, hb0, hcont'eq, heparams, hebody, hcparams,
    hcall, hcont, hparams, hresults, hcontOps, hres, hslots⟩ :=
    inspect_full funcs fid site hi
  have fin' := finishes caller calleeFunc hcaller
  -- untyped run-level form, at the caller prefix and the embedding of a fresh frame
  have run := lower_run_gen_untyped funcs site checked caller calleeFunc target hcal
    (lower_shape calleeFunc site.callee (by rwa [← hsiteCal] at hlowered)).2.1
    k (fun frame => by
      rw [calleeAgrees funcs calleeFunc site.callee (by rwa [← hsiteCal] at hlowered) frame k
        site.callee.entry]
      rw [(lower_shape calleeFunc site.callee (by rwa [← hsiteCal] at hlowered)).1])
    hparams hresults hslots entry cont 0 contId hb0 hcont'eq hcall
    (by rw [hres]; exact hcont) ⟨hebody, hcparams⟩
    (by rw [hcontOps]) (Func.entryEnv caller args) (Func.entryEnv_length caller args) mem
    (by
      show (site.args.all fun x => decide (x < (Func.entryEnv caller args).size)) = true
      rw [Func.entryEnv_length, ← hslots]
      exact (checkedSite site checked).argsRoom)
    fin'
  -- turn the run-level equation into the whole-function one
  rw [Func.execFunc_entry funcs fid caller (2 * k + 2) args mem hcaller]
  rw [← prog]
  have emitNVals : site.program.nVals = caller.nVals + site.callee.nVals := by
    unfold Site.program Fmir.InlineFunc.emit
    rw [hslots]
  have mkFrameNil : (Smir.mkFrame calleeFunc #[] mem).env =
      Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals := by
    simp [Smir.mkFrame, Revold.Theorems.InlineLeaf.zeros]
  have envEq : List.foldl (fun e i => e.set! i args[i]!)
      (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
      (List.range args.length)
      = Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env := by
    rw [show (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
        = Revold.Theorems.InlineLeaf.zeros (caller.nVals + site.callee.nVals) from rfl]
    rw [(lower_shape calleeFunc site.callee (by rwa [← hsiteCal] at hlowered)).2.1,
      Revold.Theorems.InlineLeaf.zeros_add,
      Revold.Theorems.InlineLeaf.append_arg_writes
        (Revold.Theorems.InlineLeaf.zeros caller.nVals)
        (Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals)
        args (List.range args.length) (by
        intro i hi
        rw [Revold.Theorems.InlineLeaf.zeros_size]
        exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) (fit caller hcaller))]
    rw [mkFrameNil]
    rfl
  have hembed : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env, mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := rfl
  unfold Fmir.exec
  rw [emitNVals]
  show Fmir.run site.program.arms (k + 2) site.program.entry
      (⟨List.foldl (fun e i => e.set! i args[i]!)
          (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
          (List.range args.length), mem⟩ : St) = _
  rw [envEq, hembed]
  have progEntry : site.program.entry = 0 := rfl
  rw [progEntry, hentry]
  exact run

public theorem entryEnv_mkFrame (f : Func) (vals : List Value) (mem : ByteArray)
    (room : vals.length ≤ f.nVals) :
    Func.entryEnv f vals = (Smir.mkFrame f vals.toArray mem).env := by
  unfold Func.entryEnv Smir.mkFrame
  have bang : ∀ (i : Nat), i < vals.length → vals[i]! = vals.toArray[i]! := by
    intro i hi
    have h1 : i < vals.toArray.size := by simpa using hi
    rw [getElem!_pos vals i hi, getElem!_pos vals.toArray i h1]
    simp [List.getElem_toArray]
  have total : ∀ (idxs : List Nat) (base : Array Value) (bsz : base.size = f.nVals)
      (hmem : ∀ i ∈ idxs, i < vals.length),
      idxs.foldl (fun e i => e.set! i vals[i]!) base =
      idxs.foldl (fun e i => e.setIfInBounds i vals.toArray[i]!) base := by
    intro idxs
    induction idxs with
    | nil => intro base _ _; rfl
    | cons i rest ih =>
      intro base bsz hmem
      simp only [List.foldl_cons]
      have hlt : i < vals.length := hmem i List.mem_cons_self
      have inside : i < base.size := by rw [bsz]; exact Nat.lt_of_lt_of_le hlt room
      have hv : vals[i]! = vals.toArray[i]! := bang i hlt
      have stepEq : base.set! i vals[i]! = base.setIfInBounds i vals.toArray[i]! := by
        simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, inside, dite_true, hv]
      rw [stepEq]
      exact ih _ (by simp [Array.size_setIfInBounds, bsz])
        (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
  have sz : ((List.replicate f.nVals (.i32 0) : List Value).toArray).size = f.nVals := by simp
  exact total (List.range vals.length) _ sz
    (fun i hi => List.mem_range.mp hi)

private theorem infer_even {f : Func} {fuel : Nat} (h : AcyclicFuel.infer f = some fuel) :
    2 * (fuel / 2) = fuel := by
  unfold AcyclicFuel.infer AcyclicFuel.check at h
  split at h
  · cases h
    omega
  · contradiction

public theorem lower_inspect (funcs : Array Func) (fid : FuncId) (p : Fmir.Program)
    (lowered : Fmir.InlineFunc.lower funcs fid = some p) :
    ∃ site : Site, Fmir.InlineFunc.inspect funcs fid = some site ∧
      site.check = true ∧ site.program = p := by
  unfold Fmir.InlineFunc.lower at lowered
  cases hi : Fmir.InlineFunc.inspect funcs fid with
  | none => simp only [hi, bind, Option.bind] at lowered; contradiction
  | some site =>
    simp only [hi, bind, Option.bind] at lowered
    split at lowered
    · next checked =>
      cases lowered
      exact ⟨site, rfl, checked, rfl⟩
    · contradiction

/-- The recognizer refuses unresolved call graphs: any inspected site has a
call-free callee, because `FromSmir.lower` refuses any function containing a
call (`lower_callFree`). So a nested / unresolved call graph is never accepted
by `inspect`, and `lower` returns `none` for it. -/
public theorem inspect_callee_callFree (funcs : Array Func) (fid : FuncId) (site : Site)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site) :
    ∃ calleeFunc : Smir.Func,
      Fmir.FromSmir.lower calleeFunc = some site.callee ∧
      calleeFunc.blocks.all (fun blk => Fmir.FromSmir.callFree blk.term) = true := by
  obtain ⟨_, calleeFunc, _, _, _, _, _, _,
    _, _, hlowered, hsiteCal, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    inspect_full funcs fid site hi
  exact ⟨calleeFunc, by rwa [hsiteCal], Fmir.FromSmir.lower_callFree hlowered⟩

/-- A lowered inlining result comes from a call-free callee. -/
public theorem lower_callee_callFree (funcs : Array Func) (fid : FuncId) (p : Fmir.Program)
    (lowered : Fmir.InlineFunc.lower funcs fid = some p) :
    ∃ (site : Site) (calleeFunc : Smir.Func),
      Fmir.InlineFunc.inspect funcs fid = some site ∧
      site.check = true ∧ site.program = p ∧
      Fmir.FromSmir.lower calleeFunc = some site.callee ∧
      calleeFunc.blocks.all (fun blk => Fmir.FromSmir.callFree blk.term) = true := by
  obtain ⟨site, hi, checked, prog⟩ := lower_inspect funcs fid p lowered
  obtain ⟨calleeFunc, hlowered, hfree⟩ := inspect_callee_callFree funcs fid site hi
  exact ⟨site, calleeFunc, hi, checked, prog, hlowered, hfree⟩

public theorem lower_exec_of_acyclic (funcs : Array Func) (fid : FuncId)
    (site : Site) (p : Fmir.Program)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site)
    (checked : site.check = true)
    (prog : site.program = p)
    (budget : Nat)
    (certified : ∀ (target : FuncId) (calleeFunc : Func), funcs[target]? = some calleeFunc →
      Fmir.FromSmir.lower calleeFunc = some site.callee →
        AcyclicFuel.infer calleeFunc = some budget)
    (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals) :
    Fmir.exec p (budget / 2 + 2) args mem =
      Smir.execFunc funcs fid (2 * (budget / 2) + 2) args mem := by
  obtain ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
    hcaller, hcal, hlowered, hsiteCal, hentry, hb0, hcont'eq, heparams, hebody, hcparams,
    hcall, hcont, hparams, hresults, hcontOps, hres, hslots⟩ :=
    inspect_full funcs fid site hi
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have hl : Fmir.FromSmir.lower calleeFunc = some site.callee := by
    rwa [← hsiteCal] at hlowered
  have inferred := certified target calleeFunc hcal hl
  have even : 2 * (budget / 2) = budget := by
    unfold AcyclicFuel.infer AcyclicFuel.check at inferred
    split at inferred
    · cases inferred; omega
    · contradiction
  -- finishes holds at k = budget / 2
  have finishes : Fmir.run site.callee.arms (budget / 2) site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout := by
    rw [calleeAgrees funcs calleeFunc site.callee hl]
    have nvals : site.callee.nVals = calleeFunc.nVals := (lower_shape calleeFunc site.callee hl).2.1
    have entryEq : site.callee.entry = calleeFunc.entry := (lower_shape calleeFunc site.callee hl).1
    rw [entryEq]
    have room : (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).length ≤ calleeFunc.nVals := by
      rw [List.length_map]
      have h := arity.2
      rw [← arity.1] at h
      rw [nvals] at h
      exact h
    have sound := AcyclicFuel.infer_sound inferred funcs target hcal
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem budget (Nat.le_refl _)
    rw [Func.execFunc_entry funcs target calleeFunc budget _ mem hcal] at sound
    have envEq := entryEnv_mkFrame calleeFunc
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem room
    rw [envEq] at sound
    rw [even]
    exact sound
  have h := lower_exec_gen_untyped funcs fid site checked caller hcaller calleeFunc target hcal
    (lower_shape calleeFunc site.callee hl).2.1 (budget / 2)
    (fun frame => by
      rw [calleeAgrees funcs calleeFunc site.callee hl frame (budget / 2) site.callee.entry]
      rw [(lower_shape calleeFunc site.callee hl).1])
    hparams hresults hslots
    entry cont contId hb0 hcont'eq hcall (by rw [hres]; exact hcont)
    ⟨hentry, hebody, hcparams⟩
    (by rw [hcontOps])
    args mem (fit caller hcaller)
    (by
      show (site.args.all fun x => decide (x < caller.nVals)) = true
      rwa [← hslots])
    finishes
  rw [prog] at h
  exact h

private theorem fexec_sticky (p : Fmir.Program) (args : List Value) (mem : ByteArray)
    (r : Res) (hnt : r ≠ .timeout) (f g : Nat) (le : f ≤ g)
    (h : Fmir.exec p f args mem = r) : Fmir.exec p g args mem = r := by
  unfold Fmir.exec at h ⊢
  exact run_sticky p.arms r hnt f g p.entry _ le h



private theorem call_noOk (blocks : Array Block) (funcs : Array Func) (st : St) (fid : FuncId)
    (args dsts : List ValId) (cont : BlockId) (contArgs : List ValId)
    (run : Array Block → BlockId → St → Res)
    (hno : ∀ (bs : Array Block) (bid : BlockId) (s s' : St), run bs bid s ≠ .ok s')
    (s : St) : execCall blocks funcs st fid args dsts cont contArgs run ≠ .ok s := by
  unfold execCall
  cases hf : funcs[fid]? with
  | none => intro h; cases h
  | some callee =>
    cases ha : callArgs st args with
    | none => intro h; cases h
    | some vals =>
      dsimp only
      split
      · rename_i valid
        cases hr : run callee.blocks callee.entry (mkFrame callee vals st.mem) with
        | ok s' => intro h; cases h
        | timeout => intro h; cases h
        | trap t => intro h; cases h
        | ret results mem =>
          dsimp only
          split
          · rename_i tyOk
            cases hbd : bindDsts {st with mem := mem} dsts results with
            | none => intro h; cases h
            | some bound =>
              dsimp only
              cases hbp : bindParams blocks cont contArgs bound with
              | none => intro h; cases h
              | some next => intro h; exact hno blocks cont next s h
          · intro h; cases h
      · intro h; cases h

public theorem noOk_aux (funcs : Array Func) :
    ∀ (n : Nat),
      (∀ (blocks : Array Block) (bid : BlockId) (st s : St),
        execBlock blocks funcs n bid st ≠ .ok s) ∧
      (∀ (blocks : Array Block) (term : Terminator) (st s : St),
        execTerm blocks funcs n term st ≠ .ok s) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro blocks bid st s
      rw [Cfg.execBlock_zero_timeout]
      intro h; cases h
    · intro blocks term st s
      rw [Cfg.execTerm_zero_timeout]
      intro h; cases h
  | succ m ih =>
    constructor
    · intro blocks bid st s
      cases found : blocks[bid]? with
      | none => unfold execBlock; rw [found]; intro h; cases h
      | some blk =>
        rw [Cfg.execBlock_unfold blocks funcs bid st blk found m]
        cases hbody : StraightLine.execFrom st blk.body.toList with
        | error t => intro h; cases h
        | ok next => exact ih.2 blocks blk.term next s
    · intro blocks term st s
      have base := ih.1
      unfold execTerm
      cases term with
      | jmp dst args =>
        simp only
        cases bindParams blocks dst args st with
        | none => intro h; cases h
        | some s' => exact base blocks dst s' s
      | brIf cond bid args elseBid elseArgs =>
        simp only
        cases st.env[cond]? with
        | none => intro h; cases h
        | some v =>
          cases v with
          | i32 c =>
            simp only
            split
            · cases bindParams blocks bid args st with
              | none => intro h; cases h
              | some s' => exact base blocks bid s' s
            · cases bindParams blocks elseBid elseArgs st with
              | none => intro h; cases h
              | some s' => exact base blocks elseBid s' s
          | _ => intro h; cases h
      | switch scrut targets fallback args =>
        simp only
        cases st.env[scrut]? with
        | none => intro h; cases h
        | some v =>
          cases v with
          | i32 c =>
            simp only
            cases bindParams blocks (targets[c.toNat]?.getD fallback) args st with
            | none => intro h; cases h
            | some s' => exact base blocks _ s' s
          | _ => intro h; cases h
      | call f fnArgs dsts cont contArgs =>
        simp only
        exact call_noOk blocks funcs st f fnArgs dsts cont contArgs
          (fun bs bid next => execBlock bs funcs m bid next) base s
      | callIndirect expected table selector fnArgs dsts cont contArgs =>
        simp only
        cases st.env[selector]? with
        | none => intro h; cases h
        | some v =>
          cases v with
          | i32 slot =>
            simp only
            cases resolveIndirect funcs expected table slot.toNat with
            | error t => intro h; cases h
            | ok fid =>
              simp only
              exact call_noOk blocks funcs st fid fnArgs dsts cont contArgs
                (fun bs bid next => execBlock bs funcs m bid next) base s
          | _ => intro h; cases h
      | ret vals =>
        intro h; cases h

/-- SMIR `execFunc` never produces an intermediate `.ok` state. -/
public theorem execFunc_noOk (funcs : Array Func) (fid : FuncId) (fuel : Nat)
    (args : List Value) (mem : ByteArray) (s : St) :
    Smir.execFunc funcs fid fuel args mem ≠ .ok s := by
  unfold Smir.execFunc
  cases funcs[fid]? with
  | none => intro h; cases h
  | some f => exact (noOk_aux funcs fuel).1 f.blocks f.entry _ s


/-- Both-direction preservation for one accepted call site: some FMIR tick
budget yields a finished result `res` iff some SMIR fuel does. The callee and
module settlements come from the checked acyclic certificates, so no semantic
side conditions remain beyond the static typing of the call arguments. -/
public theorem lower_equiv_of_acyclic (funcs : Array Func) (fid : FuncId)
    (site : Site) (p : Fmir.Program)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site)
    (checked : site.check = true)
    (prog : site.program = p)
    (calleeBudget moduleBudget : Nat)
    (certified : ∀ (target : FuncId) (calleeFunc : Func), funcs[target]? = some calleeFunc →
      Fmir.FromSmir.lower calleeFunc = some site.callee →
        Revold.Theorems.AcyclicFuel.infer calleeFunc = some calleeBudget)
    (moduleCert : Revold.Theorems.ModuleFuel.infer funcs fid = some moduleBudget)
    (k : Nat) (hk : calleeBudget ≤ 2 * k) (hmod : moduleBudget ≤ 2 * k + 2)
    (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals)
    (typed : ∀ caller : Func, funcs[fid]? = some caller →
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map
        Value.ty = site.paramTypes)
    (res : Res) (finished : res ≠ .timeout) :
    (∃ ticks, Fmir.exec p ticks args mem = res) ↔
      (∃ fuel, Smir.execFunc funcs fid fuel args mem = res) := by
  obtain ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
    hcaller, hcal, hlowered, hsiteCal, hentry, hb0, hcont'eq, heparams, hebody, hcparams,
    hcall, hcont, hparams, hresults, hcontOps, hres, hslots⟩ :=
    inspect_full funcs fid site hi
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have hl : Fmir.FromSmir.lower calleeFunc = some site.callee := by
    rwa [← hsiteCal] at hlowered
  have inferred := certified target calleeFunc hcal hl
  have even : 2 * (calleeBudget / 2) = calleeBudget := by
    unfold Revold.Theorems.AcyclicFuel.infer Revold.Theorems.AcyclicFuel.check at inferred
    split at inferred
    · cases inferred; omega
    · contradiction
  have nvals : site.callee.nVals = calleeFunc.nVals := (lower_shape calleeFunc site.callee hl).2.1
  have entryEq : site.callee.entry = calleeFunc.entry := (lower_shape calleeFunc site.callee hl).1
  have room : (site.args.map (fun id =>
      (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).length ≤ calleeFunc.nVals := by
    rw [List.length_map]
    have h := arity.2
    rw [← arity.1] at h
    rw [nvals] at h
    exact h
  have sound := Revold.Theorems.AcyclicFuel.infer_sound inferred funcs target hcal
    (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem calleeBudget
    (Nat.le_refl _)
  rw [Func.execFunc_entry funcs target calleeFunc calleeBudget _ mem hcal,
    entryEnv_mkFrame calleeFunc _ mem room] at sound
  change Smir.execBlock calleeFunc.blocks funcs calleeBudget calleeFunc.entry
    (Smir.mkFrame calleeFunc
      (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout at sound
  have base : Fmir.run site.callee.arms (calleeBudget / 2) site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout := by
    rw [calleeAgrees funcs calleeFunc site.callee hl, entryEq, even]
    exact sound
  have finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout := by
    have hk2 : calleeBudget / 2 ≤ k := by omega
    cases hr : Fmir.run site.callee.arms (calleeBudget / 2) site.callee.entry
        (Smir.mkFrame calleeFunc
          (site.args.map (fun id =>
            (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) with
    | timeout => exact absurd hr base
    | ok s => exact (fmir_noOk site.callee.arms (calleeBudget / 2) _ _ (.ok s) hr s rfl).elim
    | ret vals m =>
      rw [run_sticky site.callee.arms (.ret vals m) (by intro h; cases h)
        _ _ _ _ hk2 hr]
      intro h; cases h
    | trap t =>
      rw [run_sticky site.callee.arms (.trap t) (by intro h; cases h)
        _ _ _ _ hk2 hr]
      intro h; cases h
  have hmain : Fmir.exec p (k + 2) args mem =
      Smir.execFunc funcs fid (2 * k + 2) args mem := by
    have h := lower_exec funcs fid site checked caller hcaller calleeFunc target hcal
      hl hparams hresults hslots
      entry cont contId hb0 hcont'eq hcall (by rw [hres]; exact hcont)
      ⟨hentry, hebody, hcparams⟩
      (by rw [hcontOps])
      k args mem (fit caller hcaller)
      (by rwa [← hslots])
      (typed caller hcaller) finishes
    rwa [prog] at h
  have sNonT : Smir.execFunc funcs fid (2 * k + 2) args mem ≠ .timeout := by
    have hnt := Revold.Theorems.ModuleFuel.infer_sound moduleCert args mem
    cases hr : Smir.execFunc funcs fid moduleBudget args mem with
    | timeout => exact absurd hr hnt
    | ret vals m =>
      exact fun h => by
        rw [SmirFuel.execFunc_of_le funcs fid args mem hmod hr (by intro h; cases h)] at h
        cases h
    | trap t =>
      exact fun h => by
        rw [SmirFuel.execFunc_of_le funcs fid args mem hmod hr (by intro h; cases h)] at h
        cases h
    | ok s => exact absurd hr (by
        intro h; exact execFunc_noOk funcs fid moduleBudget args mem s h)
  have fNonT : Fmir.exec p (k + 2) args mem ≠ .timeout := by
    rw [hmain]; exact sNonT
  have fFixed : (∃ ticks, Fmir.exec p ticks args mem = res) ↔
      Fmir.exec p (k + 2) args mem = res := by
    constructor
    · rintro ⟨ticks, ht⟩
      by_cases le : ticks ≤ k + 2
      · exact fexec_sticky p args mem res finished ticks (k + 2) le ht
      · have le' : k + 2 ≤ ticks := Nat.le_of_not_le le
        cases hr : Fmir.exec p (k + 2) args mem with
        | timeout => exact absurd hr fNonT
        | ok s => exact (fmir_noOk p.arms (k + 2) p.entry _ (.ok s) hr s rfl).elim
        | ret vals m =>
          have h := fexec_sticky p args mem (.ret vals m) (by intro h; cases h) (k + 2) ticks le' hr
          rw [h] at ht; exact ht
        | trap t =>
          have h := fexec_sticky p args mem (.trap t) (by intro h; cases h) (k + 2) ticks le' hr
          rw [h] at ht; exact ht
    · intro h; exact ⟨k + 2, h⟩
  have sFixed : (∃ fuel, Smir.execFunc funcs fid fuel args mem = res) ↔
      Smir.execFunc funcs fid (2 * k + 2) args mem = res := by
    constructor
    · rintro ⟨fuel, hf⟩
      by_cases le : fuel ≤ 2 * k + 2
      · exact SmirFuel.execFunc_of_le funcs fid args mem le hf finished
      · have le' : 2 * k + 2 ≤ fuel := Nat.le_of_not_le le
        cases hr : Smir.execFunc funcs fid (2 * k + 2) args mem with
        | timeout => exact absurd hr sNonT
        | ok s => exact absurd hr (by
            intro h; exact execFunc_noOk funcs fid (2 * k + 2) args mem s h)
        | ret vals m =>
          have h := SmirFuel.execFunc_of_le funcs fid args mem le' hr (by intro h; cases h)
          rw [h] at hf; exact hf
        | trap t =>
          have h := SmirFuel.execFunc_of_le funcs fid args mem le' hr (by intro h; cases h)
          rw [h] at hf; exact hf
    · intro h; exact ⟨2 * k + 2, h⟩
  rw [fFixed, sFixed, hmain]

/-- `portBound` is never a timeout: it either traps or returns. -/
public theorem portBound_noTimeout (cont : Array Instr) (results : List ValId) (bound : St) :
    portBound cont results bound ≠ .timeout := by
  unfold portBound
  cases runInstrsFrom bound cont 0 <;> simp

/-- `portRet` is never a timeout: it either traps or returns. -/
public theorem portRet_noTimeout (before : Array Value) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId) (vals : List Value) (mem : ByteArray) :
    portRet before dsts types cont results vals mem ≠ .timeout := by
  unfold portRet
  split
  · cases Smir.bindDsts ⟨before, mem⟩ dsts vals with
    | none => simp
    | some bound => exact portBound_noTimeout cont results bound
  · simp

/-- The spliced program does not time out when the callee settles within the
tick budget. Derived from `splicedAgrees` by cases on the callee's outcome,
after the dispatch tick advances into the spliced callee. -/
public theorem spliced_noTimeout (site : Site)
    (checked : site.check = true)
    (caller : Func)
    (calleeFunc : Func)
    (lowered : Fmir.FromSmir.lower calleeFunc = some site.callee)
    (slotAgree : site.callerSlots = caller.nVals)
    (k : Nat) (args : List Value) (mem : ByteArray)
    (fit : args.length ≤ caller.nVals)
    (frameRoom : site.args.all (· < caller.nVals) = true)
    (typed : (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map Value.ty = site.paramTypes)
    (finishes : Fmir.run site.callee.arms k site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout) :
    Fmir.exec site.program (k + 2) args mem ≠ .timeout := by
  -- the state bridge (identical to lower_exec)
  have emitNVals : site.program.nVals = caller.nVals + site.callee.nVals := by
    unfold Site.program emit
    rw [slotAgree]
  have nvalsEq : site.callee.nVals = calleeFunc.nVals := (lower_shape calleeFunc site.callee lowered).2.1
  have mkFrameNil : (Smir.mkFrame calleeFunc #[] mem).env =
      Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals := by
    simp [Smir.mkFrame, Revold.Theorems.InlineLeaf.zeros]
  have envEq : List.foldl (fun e i => e.set! i args[i]!)
      (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
      (List.range args.length)
      = Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env := by
    rw [show (List.replicate (caller.nVals + site.callee.nVals) (Value.i32 0)).toArray
        = Revold.Theorems.InlineLeaf.zeros (caller.nVals + site.callee.nVals) from rfl]
    rw [nvalsEq, Revold.Theorems.InlineLeaf.zeros_add,
      Revold.Theorems.InlineLeaf.append_arg_writes
        (Revold.Theorems.InlineLeaf.zeros caller.nVals)
        (Revold.Theorems.InlineLeaf.zeros calleeFunc.nVals)
        args (List.range args.length) (by
        intro i hi
        rw [Revold.Theorems.InlineLeaf.zeros_size]
        exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) fit)]
    rw [mkFrameNil]
    rfl
  have initIs : (⟨Func.entryEnv caller args ++ (Smir.mkFrame calleeFunc #[] mem).env, mem⟩ : St)
      = Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc #[] mem) := by
    unfold Relocate.embed
    rfl
  have envLen : (Func.entryEnv caller args).size = caller.nVals :=
    Func.entryEnv_length caller args
  have readRoom : site.args.all (· < (Func.entryEnv caller args).size) = true := by
    rw [envLen]; exact frameRoom
  obtain ⟨vals, readOK, lenOK⟩ :=
    Revold.Theorems.InlineLeaf.read_call ⟨Func.entryEnv caller args, mem⟩ site.args readRoom
  have valsForm : vals = site.args.map (fun id =>
      ((Func.entryEnv caller args)[id]?).getD (Value.i32 0)) :=
    Revold.Theorems.InlineLeaf.mapM_getD _ _ _ _ readOK
  rw [valsForm] at lenOK
  have guardRoom : vals.length ≤ calleeFunc.nVals := by
    rw [valsForm, lenOK]
    have h := (checkedSite site checked).arity.2
    rw [← (checkedSite site checked).arity.1] at h
    rw [nvalsEq] at h
    exact h
  have ebound := entry_bound_of_check site checked
  have frameSz : (Smir.mkFrame calleeFunc #[] mem).env.size = site.callee.nVals := by
    rw [nvalsEq]
    exact Revold.Theorems.InlineLeaf.frame_size calleeFunc #[] mem
  have step := dispatchStep site checked (Func.entryEnv caller args)
    (Smir.mkFrame calleeFunc #[] mem) (by rw [Func.entryEnv_length, ← slotAgree])
    frameSz vals (by
      have h : site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0)) = vals :=
        valsForm.symm
      simp [h]) (by rw [valsForm]; exact typed)
  obtain ⟨bound, hstep, hbind, hsize⟩ := step
  have lenVals : vals.length = site.args.length := by
    rw [valsForm]; exact lenOK
  have hinit := Revold.Theorems.InlineLeaf.bindFrame_init calleeFunc vals mem guardRoom
  rw [lenVals] at hinit
  rw [hbind] at hinit
  have hboundEq : bound = Smir.mkFrame calleeFunc vals.toArray mem :=
    Option.some.inj hinit
  have beforeSz : (Func.entryEnv caller args).size = site.callerSlots := by
    rw [Func.entryEnv_length, ← slotAgree]
  have agrees := splicedAgrees (Func.entryEnv caller args) #[] site.callee
    site.args site.dsts site.resultTypes site.continuationOps site.results
    (good_of_check site checked).1
    (Smir.mkFrame calleeFunc vals.toArray mem)
    (by
      rw [Revold.Theorems.InlineLeaf.frame_size]
      exact ((lower_shape calleeFunc site.callee lowered).2.1).symm)
    (by
      have h := (checkedSite site checked).dstRoom
      rwa [← beforeSz] at h)
    (checkedSite site checked).unique.1
    (checkedSite site checked).unique.2
    (by
      have h := (checkedSite site checked).contFits
      rwa [← beforeSz] at h)
    (by
      have h := (checkedSite site checked).resultRoom
      rwa [← beforeSz] at h)
    (good_of_check site checked).2
    k site.callee.entry ebound
  -- the spliced run after dispatch, at k+1 ticks, is not a timeout
  have runNoT : Fmir.run site.program.arms (k + 1) (1 + site.callee.entry)
      (Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc vals.toArray mem))
      ≠ .timeout := by
    have progIs : site.program = emit site.callee (Func.entryEnv caller args).size
        (Func.entryEnv caller args).size (1 + site.callee.arms.size) site.args site.dsts
        site.resultTypes site.continuationOps site.results := by
      unfold Site.program emit
      rw [beforeSz]
    cases calleeRun : Fmir.run site.callee.arms k site.callee.entry
        (Smir.mkFrame calleeFunc vals.toArray mem) with
    | timeout =>
      have fin2 : Fmir.run site.callee.arms k site.callee.entry
          (Smir.mkFrame calleeFunc vals.toArray mem) ≠ .timeout := by
        simpa [valsForm] using finishes
      exact absurd calleeRun fin2
    | ok st => exact (fmir_noOk site.callee.arms k site.callee.entry _ (.ok st) calleeRun st rfl).elim
    | trap t =>
      simp only [calleeRun] at agrees
      rw [show site.callee.arms.size + 1 = 1 + site.callee.arms.size from Nat.add_comm ..] at agrees
      rw [progIs]
      have sticky := run_sticky (emit site.callee (Func.entryEnv caller args).size
        (Func.entryEnv caller args).size (1 + site.callee.arms.size) site.args site.dsts
        site.resultTypes site.continuationOps site.results).arms (.trap t)
        (by intro h; cases h) k (k + 1) (1 + site.callee.entry) _
        (Nat.le_succ k) agrees
      rw [sticky]
      intro h; cases h
    | ret results mem' =>
      simp only [calleeRun] at agrees
      rw [show site.callee.arms.size + 1 = 1 + site.callee.arms.size from Nat.add_comm ..] at agrees
      rw [progIs, agrees]
      exact portRet_noTimeout _ _ _ _ _ _ _
  -- dispatch: Fmir.exec p (k+2) = the spliced run at k+1 from the bound frame
  have hrun : Fmir.exec site.program (k + 2) args mem =
      Fmir.run site.program.arms (k + 1) (1 + site.callee.entry)
        (Relocate.embed (Func.entryEnv caller args) #[] (Smir.mkFrame calleeFunc vals.toArray mem)) := by
    unfold Fmir.exec
    rw [emitNVals]
    dsimp only
    rw [envEq]
    rw [initIs]
    show Fmir.run site.program.arms ((k + 1) + 1) site.program.entry _ = _
    rw [Fmir.run.eq_def]
    dsimp only
    show (match Fmir.step site.program.arms 0 _ with
          | .next dst next => Fmir.run site.program.arms (k + 1) dst next
          | .ret v m => .ret v m
          | .trap reason => .trap reason) = _
    rw [hstep]
    simp only
    rw [hboundEq]
  rw [hrun]
  exact runNoT


/-- Call-site execution preservation with a *cyclic* callee: the settlement
condition of `lower_exec` is discharged by a `BoundedPipeline.Budget`
certificate over the callee, which may contain loops. The caller supplies the
admissible-input predicate and shows the call arguments satisfy it. -/
public theorem lower_exec_of_bounded (funcs : Array Func) (fid : FuncId)
    (site : Site) (p : Fmir.Program)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site)
    (checked : site.check = true)
    (prog : site.program = p)
    (calleeTicks : Nat)
    (admissible : List Value → ByteArray → Prop)
    (certified : ∀ (target : FuncId) (calleeFunc : Func),
      funcs[target]? = some calleeFunc →
      Fmir.FromSmir.lower calleeFunc = some site.callee →
        BoundedPipeline.Budget calleeFunc calleeTicks admissible)
    (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals)
    (typed : ∀ caller : Func, funcs[fid]? = some caller →
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map
        Value.ty = site.paramTypes)
    (admitted : ∀ caller : Func, funcs[fid]? = some caller →
      admissible (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem) :
    Fmir.exec p (calleeTicks + 2) args mem =
      Smir.execFunc funcs fid (2 * calleeTicks + 2) args mem := by
  obtain ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
    hcaller, hcal, hlowered, hsiteCal, hentry, hb0, hcont'eq, heparams, hebody, hcparams,
    hcall, hcont, hparams, hresults, hcontOps, hres, hslots⟩ :=
    inspect_full funcs fid site hi
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have hl : Fmir.FromSmir.lower calleeFunc = some site.callee := by
    rwa [← hsiteCal] at hlowered
  have nvals : site.callee.nVals = calleeFunc.nVals := (lower_shape calleeFunc site.callee hl).2.1
  have entryEq : site.callee.entry = calleeFunc.entry := (lower_shape calleeFunc site.callee hl).1
  have room : (site.args.map (fun id =>
      (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).length ≤ calleeFunc.nVals := by
    rw [List.length_map]
    have h := arity.2
    rw [← arity.1] at h
    rw [nvals] at h
    exact h
  have budget := certified target calleeFunc hcal hl
  have sound := BoundedPipeline.Budget.noTimeout budget funcs target hcal
    (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem
    (admitted caller hcaller)
  rw [Func.execFunc_entry funcs target calleeFunc (2 * calleeTicks) _ mem hcal,
    entryEnv_mkFrame calleeFunc _ mem room] at sound
  change Smir.execBlock calleeFunc.blocks funcs (2 * calleeTicks) calleeFunc.entry
    (Smir.mkFrame calleeFunc
      (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout at sound
  have finishes : Fmir.run site.callee.arms calleeTicks site.callee.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout := by
    rw [calleeAgrees funcs calleeFunc site.callee hl, entryEq]
    exact sound
  have h := lower_exec funcs fid site checked caller hcaller calleeFunc target hcal
    hl hparams hresults hslots
    entry cont contId hb0 hcont'eq hcall (by rw [hres]; exact hcont)
    ⟨hentry, hebody, hcparams⟩
    (by rw [hcontOps])
    calleeTicks args mem (fit caller hcaller)
    (by rwa [← hslots])
    (typed caller hcaller) finishes
  rwa [prog] at h

/-- Both-direction preservation for a *cyclic* callee under a bounded
certificate: some FMIR tick budget yields a finished result `res` iff some
SMIR fuel does. -/
public theorem lower_equiv_of_bounded (funcs : Array Func) (fid : FuncId)
    (site : Site) (p : Fmir.Program)
    (hi : Fmir.InlineFunc.inspect funcs fid = some site)
    (checked : site.check = true)
    (prog : site.program = p)
    (calleeTicks : Nat)
    (admissible : List Value → ByteArray → Prop)
    (certified : ∀ (target : FuncId) (calleeFunc : Func),
      funcs[target]? = some calleeFunc →
      Fmir.FromSmir.lower calleeFunc = some site.callee →
        BoundedPipeline.Budget calleeFunc calleeTicks admissible)
    (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals)
    (typed : ∀ caller : Func, funcs[fid]? = some caller →
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).map
        Value.ty = site.paramTypes)
    (admitted : ∀ caller : Func, funcs[fid]? = some caller →
      admissible (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem)
    (res : Res) (finished : res ≠ .timeout) :
    (∃ ticks, Fmir.exec p ticks args mem = res) ↔
      (∃ fuel, Smir.execFunc funcs fid fuel args mem = res) := by
  obtain ⟨caller, calleeFunc, callee, target, entry, cont, contId, results,
    hcaller, hcal, hlowered, hsiteCal, hentry, hb0, hcont'eq, heparams, hebody, hcparams,
    hcall, hcont, hparams, hresults, hcontOps, hres, hslots⟩ :=
    inspect_full funcs fid site hi
  have hmain := lower_exec_of_bounded funcs fid site p hi checked prog calleeTicks admissible
    certified args mem fit typed admitted
  have hl : Fmir.FromSmir.lower calleeFunc = some site.callee := by
    rwa [← hsiteCal] at hlowered
  have budget := certified target calleeFunc hcal hl
  -- FMIR is finished at calleeTicks + 2 because the callee settles there
  have fNonT : Fmir.exec p (calleeTicks + 2) args mem ≠ .timeout := by
    have nvals : site.callee.nVals = calleeFunc.nVals :=
      (lower_shape calleeFunc site.callee hl).2.1
    have room : (site.args.map (fun id =>
        (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).length ≤ calleeFunc.nVals := by
      rw [List.length_map]
      have h := (checkedSite site checked).arity.2
      rw [← (checkedSite site checked).arity.1] at h
      rw [nvals] at h
      exact h
    have sound := BoundedPipeline.Budget.noTimeout budget funcs target hcal
      (site.args.map (fun id => (Func.entryEnv caller args)[id]?.getD (Value.i32 0))) mem
      (admitted caller hcaller)
    rw [Func.execFunc_entry funcs target calleeFunc (2 * calleeTicks) _ mem hcal,
      entryEnv_mkFrame calleeFunc _ mem room] at sound
    change Smir.execBlock calleeFunc.blocks funcs (2 * calleeTicks) calleeFunc.entry
      (Smir.mkFrame calleeFunc
        (site.args.map (fun id =>
          (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout at sound
    have finishes : Fmir.run site.callee.arms calleeTicks site.callee.entry
        (Smir.mkFrame calleeFunc
          (site.args.map (fun id =>
            (Func.entryEnv caller args)[id]?.getD (Value.i32 0))).toArray mem) ≠ .timeout := by
      rw [calleeAgrees funcs calleeFunc site.callee hl, (lower_shape calleeFunc site.callee hl).1]
      exact sound
    rw [← prog]
    exact spliced_noTimeout site checked caller calleeFunc hl hslots calleeTicks args mem
      (fit caller hcaller)
      (by rw [← hslots]; exact (checkedSite site checked).argsRoom)
      (typed caller hcaller) finishes
  have sNonT : Smir.execFunc funcs fid (2 * calleeTicks + 2) args mem ≠ .timeout := by
    rw [← hmain]; exact fNonT
  have fFixed : (∃ ticks, Fmir.exec p ticks args mem = res) ↔
      Fmir.exec p (calleeTicks + 2) args mem = res := by
    constructor
    · rintro ⟨ticks, ht⟩
      by_cases le : ticks ≤ calleeTicks + 2
      · unfold Fmir.exec at ht ⊢
        exact run_sticky p.arms res finished ticks (calleeTicks + 2) p.entry _ le ht
      · have le' : calleeTicks + 2 ≤ ticks := Nat.le_of_not_le le
        cases hr : Fmir.exec p (calleeTicks + 2) args mem with
        | timeout => exact absurd hr fNonT
        | ok s => exact (fmir_noOk p.arms (calleeTicks + 2) p.entry _ (.ok s) hr s rfl).elim
        | ret vals m =>
          unfold Fmir.exec at hr
          have h := run_sticky p.arms (.ret vals m) (by intro h; cases h) _ _ _ _ le' hr
          unfold Fmir.exec at ht
          rw [h] at ht; exact ht
        | trap t =>
          unfold Fmir.exec at hr
          have h := run_sticky p.arms (.trap t) (by intro h; cases h) _ _ _ _ le' hr
          unfold Fmir.exec at ht
          rw [h] at ht; exact ht
    · intro h; exact ⟨calleeTicks + 2, h⟩
  have sFixed : (∃ fuel, Smir.execFunc funcs fid fuel args mem = res) ↔
      Smir.execFunc funcs fid (2 * calleeTicks + 2) args mem = res := by
    constructor
    · rintro ⟨fuel, hf⟩
      by_cases le : fuel ≤ 2 * calleeTicks + 2
      · exact SmirFuel.execFunc_of_le funcs fid args mem le hf finished
      · have le' : 2 * calleeTicks + 2 ≤ fuel := Nat.le_of_not_le le
        cases hr : Smir.execFunc funcs fid (2 * calleeTicks + 2) args mem with
        | timeout => exact absurd hr sNonT
        | ok s => exact absurd hr (execFunc_noOk funcs fid (2 * calleeTicks + 2) args mem s)
        | ret vals m =>
          have h := SmirFuel.execFunc_of_le funcs fid args mem le' hr (by intro h; cases h)
          rw [h] at hf; exact hf
        | trap t =>
          have h := SmirFuel.execFunc_of_le funcs fid args mem le' hr (by intro h; cases h)
          rw [h] at hf; exact hf
    · intro h; exact ⟨2 * calleeTicks + 2, h⟩
  rw [fFixed, sFixed, hmain]

/-- A body that fits a frame of size `n` also fits the relocated frame. -/
public theorem fits_shift (base n : Nat) (ops : Array Instr)
    (h : Smir.Relocate.fits n ops = true) :
    Smir.Relocate.fits (base + n) (ops.map (Smir.Relocate.instr base)) = true := by
  unfold Smir.Relocate.fits at h ⊢
  rw [Array.all_map]
  refine Array.all_iff_forall.mpr fun i hi _ => ?_
  have h' := Array.all_iff_forall.mp h i hi ⟨Nat.zero_le _, hi⟩
  exact Relocate.instr_fits base n (ops[i]'hi) h'

/-- Fitting a frame is monotone in the frame size. -/
public theorem fits_mono {n m : Nat} (le : n ≤ m) (ops : Array Instr)
    (h : Smir.Relocate.fits n ops = true) : Smir.Relocate.fits m ops = true := by
  unfold Smir.Relocate.fits at h ⊢
  refine Array.all_iff_forall.mpr fun i hi _ => ?_
  have h' := Array.all_iff_forall.mp h i hi ⟨Nat.zero_le _, hi⟩
  rewrite [List.all_eq_true] at h' ⊢
  intro id hid
  exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp (h' id hid)) le)

/-- Every slot bound is monotone in the bound. -/
public theorem all_lt_mono {l : List ValId} {n m : Nat} (le : n ≤ m)
    (h : l.all (· < n) = true) : l.all (· < m) = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp (h x hx)) le)

/-- Shifting a bounded list shifts its bound. -/
public theorem all_lt_shift {l : List ValId} {n : Nat} (base : Nat)
    (h : l.all (· < n) = true) : (l.map (base + ·)).all (· < base + n) = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact decide_eq_true (Nat.add_lt_add_left (decide_eq_true_eq.mp (h y hy)) base)

public theorem transferVals_shift (base pc landing : Nat) (t : Fmir.Transfer) :
    transferVals (shiftTransfer base pc landing t) = (transferVals t).map (base + ·) := by
  cases t <;> simp [shiftTransfer, transferVals]

public theorem nodup_shift (base : Nat) (l : List ValId) (h : l.Nodup) :
    (l.map (base + ·)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have : x = y := Nat.add_left_cancel heq.symm
    exact h.1 (this ▸ hy)

/-- Every arm of the spliced layout comes from one of its three regions. -/
public theorem emit_region (p : Fmir.Program) (cs landing : Nat) (args : List ValId)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (i : Nat) (a : Fmir.Arm)
    (found : (emit p cs cs landing args dsts types cont results).arms[i]? = some a) :
    (i = 0 ∧ a = ⟨[], #[], .jump (1 + p.entry) args⟩) ∨
    (∃ (j : Nat) (b : Fmir.Arm), p.arms[j]? = some b ∧ i = j + 1 ∧
      a = shiftArm cs 1 landing b) ∨
    (i = p.arms.size + 1 ∧ a = ⟨dsts.zip types, cont, .ret results⟩) := by
  have size : (emit p cs cs landing args dsts types cont results).arms.size = p.arms.size + 2 := by
    unfold emit; simp; omega
  have bound : i < p.arms.size + 2 := by rw [← size]; exact (Array.getElem?_eq_some_iff.mp found).1
  by_cases h0 : i = 0
  · left
    refine ⟨h0, ?_⟩
    subst h0
    have e := Fmir.InlineFunc.emit_entry p cs cs landing args dsts types cont results
    rw [e] at found
    exact (Option.some.inj found).symm
  · by_cases hlast : i = p.arms.size + 1
    · right; right
      refine ⟨hlast, ?_⟩
      subst hlast
      have e := Fmir.InlineFunc.emit_landing p cs cs landing args dsts types cont results
      rw [e] at found
      exact (Option.some.inj found).symm
    · right; left
      have hj : i - 1 < p.arms.size := by omega
      refine ⟨i - 1, p.arms[i - 1]'hj, Array.getElem?_eq_getElem hj, by omega, ?_⟩
      have e := armAt p cs cs landing args dsts types cont results (i - 1) (p.arms[i - 1]'hj)
        (Array.getElem?_eq_getElem hj)
      have hidx : i - 1 + 1 = i := by omega
      rw [hidx] at e
      rw [e] at found
      exact (Option.some.inj found).symm

/-- A checked site's spliced program is a valid `Good` callee: this is the
invariant needed to splice an already-spliced program in dependency order. -/
public theorem emit_good (site : Site) (checked : site.check = true) :
    Good site.program := by
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have good := (good_of_check site checked).1
  have nv : site.program.nVals = site.callerSlots + site.callee.nVals := by
    unfold Site.program emit; rfl
  have progIs : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  -- per-region arm facts
  have dOps : Smir.Relocate.fits site.program.nVals (#[] : Array Instr) = true := by
    simp [Smir.Relocate.fits]
  have dParams : ((([] : List (ValId × Ty)).map Prod.fst).Nodup) ∧
      ((([] : List (ValId × Ty)).map Prod.fst).all (· < site.program.nVals)) = true := by
    simp
  have dTrans : (transferVals (.jump (1 + site.callee.entry) site.args)).all
      (· < site.program.nVals) = true := by
    simp only [transferVals]
    rw [nv]
    exact all_lt_mono (Nat.le_add_right _ _) argsRoom
  have lOps : Smir.Relocate.fits site.program.nVals site.continuationOps = true := by
    rw [nv]
    exact fits_mono (Nat.le_add_right _ _) site.continuationOps contFits
  have lParams : ((site.dsts.zip site.resultTypes).map Prod.fst).Nodup ∧
      ((site.dsts.zip site.resultTypes).map Prod.fst).all (· < site.program.nVals) = true := by
    have fstEq : (site.dsts.zip site.resultTypes).map Prod.fst = site.dsts := by
      rw [List.map_fst_zip (by omega)]
    rw [fstEq]
    refine ⟨unique.1, ?_⟩
    rw [nv]
    exact all_lt_mono (Nat.le_add_right _ _) dstRoom
  have lTrans : (transferVals (.ret site.results)).all (· < site.program.nVals) = true := by
    simp only [transferVals]
    rw [nv]
    exact all_lt_mono (Nat.le_add_right _ _) resultRoom
  -- helper: per-arm facts for a shifted callee arm
  have sOps : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      Smir.Relocate.fits site.program.nVals
        (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).ops = true := by
    intro j b hb
    have h := (good.ops j b hb)
    have opsEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).ops =
        b.ops.map (Smir.Relocate.instr site.callerSlots) := rfl
    rw [opsEq, nv]
    exact fits_shift site.callerSlots site.callee.nVals b.ops h
  have sParams : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      ((shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst).Nodup ∧
      ((shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst).all
        (· < site.program.nVals) = true := by
    intro j b hb
    have h := good.params j b hb
    have pEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst =
        (b.params.map Prod.fst).map (site.callerSlots + ·) := by
      unfold shiftArm
      rw [List.map_map, List.map_map]
      congr 1
    rw [pEq]
    refine ⟨nodup_shift site.callerSlots _ h.1, ?_⟩
    rw [nv]
    exact all_lt_shift site.callerSlots h.2
  have sTrans : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      (transferVals (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).transfer).all
        (· < site.program.nVals) = true := by
    intro j b hb
    have h := good.transferRoom j b hb
    have tEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).transfer =
        shiftTransfer site.callerSlots 1 (1 + site.callee.arms.size) b.transfer := rfl
    rw [tEq, transferVals_shift, nv]
    exact all_lt_shift site.callerSlots h
  -- assemble: each field by region
  have region : ∀ (i : Nat) (a : Fmir.Arm), site.program.arms[i]? = some a →
      (site.program.nVals = site.callerSlots + site.callee.nVals) := fun _ _ _ => nv
  refine ⟨?_, ?_, ?_⟩
  · -- ops
    intro i a found
    rw [progIs] at found
    rcases emit_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps site.results i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dOps
    · exact sOps j b hb
    · exact lOps
  · -- params
    intro i a found
    rw [progIs] at found
    rcases emit_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps site.results i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dParams
    · exact sParams j b hb
    · exact lParams
  · -- transfer room
    intro i a found
    rw [progIs] at found
    rcases emit_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps site.results i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dTrans
    · exact sTrans j b hb
    · exact lTrans

/-- `emitWith` is `Good` when the landing transfer's value operands fit the
caller frame: the dispatch and shifted-callee arms are unchanged from `emit`,
and the landing arm's ops and params are the same (only its transfer differs). -/
public theorem emitWith_good (site : Site) (checked : site.check = true)
    (transfer : Fmir.Transfer)
    (tRoom : (transferVals transfer).all (· < site.callerSlots) = true) :
    Good (Fmir.InlineFunc.emitWith site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps transfer) := by
  obtain ⟨argsRoom, arity, entryOk, entryBound, dstRoom, unique, resultRoom,
    contFits, arms⟩ := checkedSite site checked
  have good := (good_of_check site checked).1
  have nv : (Fmir.InlineFunc.emitWith site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps transfer).nVals = site.callerSlots + site.callee.nVals := rfl
  have dOps : Smir.Relocate.fits (site.callerSlots + site.callee.nVals)
      (#[] : Array Instr) = true := by simp [Smir.Relocate.fits]
  have dParams : ((([] : List (ValId × Ty)).map Prod.fst).Nodup) ∧
      ((([] : List (ValId × Ty)).map Prod.fst).all
        (· < site.callerSlots + site.callee.nVals)) = true := by simp
  have dTrans : (transferVals (.jump (1 + site.callee.entry) site.args)).all
      (· < site.callerSlots + site.callee.nVals) = true := by
    simp only [transferVals]
    exact all_lt_mono (Nat.le_add_right _ _) argsRoom
  have lOps : Smir.Relocate.fits (site.callerSlots + site.callee.nVals)
      site.continuationOps = true :=
    fits_mono (Nat.le_add_right _ _) site.continuationOps contFits
  have lParams : ((site.dsts.zip site.resultTypes).map Prod.fst).Nodup ∧
      ((site.dsts.zip site.resultTypes).map Prod.fst).all
        (· < site.callerSlots + site.callee.nVals) = true := by
    have fstEq : (site.dsts.zip site.resultTypes).map Prod.fst = site.dsts := by
      rw [List.map_fst_zip (by omega)]
    rw [fstEq]
    exact ⟨unique.1, all_lt_mono (Nat.le_add_right _ _) dstRoom⟩
  have lTrans : (transferVals transfer).all (· < site.callerSlots + site.callee.nVals) = true :=
    all_lt_mono (Nat.le_add_right _ _) tRoom
  have sOps : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      Smir.Relocate.fits (site.callerSlots + site.callee.nVals)
        (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).ops = true := by
    intro j b hb
    have opsEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).ops =
        b.ops.map (Smir.Relocate.instr site.callerSlots) := rfl
    rw [opsEq]
    exact fits_shift site.callerSlots site.callee.nVals b.ops (good.ops j b hb)
  have sParams : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      ((shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst).Nodup ∧
      ((shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst).all
        (· < site.callerSlots + site.callee.nVals) = true := by
    intro j b hb
    have h := good.params j b hb
    have pEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).params.map Prod.fst =
        (b.params.map Prod.fst).map (site.callerSlots + ·) := by
      unfold shiftArm
      rw [List.map_map, List.map_map]
      congr 1
    rw [pEq]
    exact ⟨nodup_shift site.callerSlots _ h.1, all_lt_shift site.callerSlots h.2⟩
  have sTrans : ∀ (j : Nat) (b : Fmir.Arm) (hb : site.callee.arms[j]? = some b),
      (transferVals (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).transfer).all
        (· < site.callerSlots + site.callee.nVals) = true := by
    intro j b hb
    have tEq : (shiftArm site.callerSlots 1 (1 + site.callee.arms.size) b).transfer =
        shiftTransfer site.callerSlots 1 (1 + site.callee.arms.size) b.transfer := rfl
    rw [tEq, transferVals_shift]
    exact all_lt_shift site.callerSlots (good.transferRoom j b hb)
  refine ⟨?_, ?_, ?_⟩
  · intro i a found
    rcases emitWith_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps transfer i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dOps
    · exact sOps j b hb
    · exact lOps
  · intro i a found
    rcases emitWith_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps transfer i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dParams
    · exact sParams j b hb
    · exact lParams
  · intro i a found
    rcases emitWith_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
        site.dsts site.resultTypes site.continuationOps transfer i a found with
      ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
    · exact dTrans
    · exact sTrans j b hb
    · exact lTrans

public theorem blocks_all_lt_of_all_lt_shift {l : List BlockId} {base n m : Nat}
    (h : l.all (· < n) = true) (le : base + n ≤ m) :
    (l.map (base + ·)).all (· < m) = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact decide_eq_true (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (decide_eq_true_eq.mp (h y hy)) base) le)


/-- The bound `1 + x < n + 2` from `x < n`. -/
public theorem succ_lt_add_two {x n : Nat} (h : x < n) : 1 + x < n + 2 := by
  rw [Nat.add_comm]
  exact Nat.lt_trans (Nat.succ_lt_succ h) (Nat.lt_succ_self (n + 1))

/-- The spliced program contains no checked-indirect edge when the callee's
own does not (holds for every `FromSmir`-lowered callee). -/
public theorem emit_noChecked (site : Site) (calleeNo : NoChecked site.callee) :
    NoChecked site.program := by
  have progIs : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  have hno := calleeNo
  unfold NoChecked at hno
  show ∀ (i : Nat) (a : Fmir.Arm), site.program.arms[i]? = some a →
    ∀ sel tgts sargs, a.transfer ≠ .selectChecked sel tgts sargs
  intro i a found sel tgts sargs heq
  rw [progIs] at found
  rcases emit_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
      site.dsts site.resultTypes site.continuationOps site.results i a found with
    ⟨_, rfl⟩ | ⟨j, b, hb, _, rfl⟩ | ⟨_, rfl⟩
  · simp at heq
  · simp only [shiftArm, shiftTransfer] at heq
    cases ht : b.transfer with
    | selectChecked s t ar => exact hno j b hb s t ar ht
    | _ => simp [ht] at heq
  · simp at heq

/-- Every successor edge of the spliced program stays inside its own arm
array, given the same for the callee. -/
public theorem emit_targetsIn (site : Site) (checked : site.check = true)
    (calleeNo : NoChecked site.callee)
    (calleeIn : ∀ (j : Nat) (b : Fmir.Arm), site.callee.arms[j]? = some b →
      (transferTargets b.transfer).all (· < site.callee.arms.size) = true) :
    ∀ (i : Nat) (a : Fmir.Arm), site.program.arms[i]? = some a →
      (transferTargets a.transfer).all (· < site.program.arms.size) = true := by
  have progIs : site.program = emit site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps site.results := rfl
  have psize : site.program.arms.size = site.callee.arms.size + 2 := by
    rw [progIs]; unfold emit; simp; omega
  have hno := calleeNo
  unfold NoChecked at hno
  intro i a found
  rw [progIs] at found
  rcases emit_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
      site.dsts site.resultTypes site.continuationOps site.results i a found with
    ⟨h0, rfl⟩ | ⟨j, b, hb, hij, rfl⟩ | ⟨hlast, rfl⟩
  · -- dispatch arm
    have eb := entry_bound_of_check site checked
    subst h0
    simp only [transferTargets, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    rw [psize]
    exact succ_lt_add_two eb
  · -- shifted callee arm
    have hin := calleeIn j b hb
    have hnoB := hno j b hb
    rw [psize]
    cases ht : b.transfer with
    | jump dst args =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hin ⊢
      exact succ_lt_add_two hin
    | branch c yes ya no na =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq] at hin ⊢
      exact ⟨succ_lt_add_two hin.1, succ_lt_add_two hin.2⟩
    | select sel tgts fallback args =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, Array.toList_map, List.all_map] at hin ⊢
      constructor
      · rw [← List.all_map]
        exact blocks_all_lt_of_all_lt_shift (base := 1) (m := site.callee.arms.size + 2)
          hin.1 (by rw [Nat.add_comm]; exact Nat.le_succ _)
      · exact succ_lt_add_two hin.2
    | selectChecked sel tgts args => exact absurd ht (hnoB sel tgts args)
    | ret vals =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      rw [Nat.add_comm]
      exact Nat.lt_succ_self _
  · -- landing arm
    subst hlast
    simp [transferTargets]

/-- `emitWith` keeps every transfer target inside its own arm array, when the
landing transfer's targets do. -/
public theorem emitWith_targetsIn (site : Site) (checked : site.check = true)
    (calleeNo : NoChecked site.callee)
    (calleeIn : ∀ (j : Nat) (b : Fmir.Arm), site.callee.arms[j]? = some b →
      (transferTargets b.transfer).all (· < site.callee.arms.size) = true)
    (transfer : Fmir.Transfer)
    (tTargets : (transferTargets transfer).all
      (· < site.callee.arms.size + 2) = true) :
    ∀ (i : Nat) (a : Fmir.Arm),
      (Fmir.InlineFunc.emitWith site.callee site.callerSlots site.callerSlots
        (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
        site.continuationOps transfer).arms[i]? = some a →
      (transferTargets a.transfer).all
        (· < (Fmir.InlineFunc.emitWith site.callee site.callerSlots site.callerSlots
          (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
          site.continuationOps transfer).arms.size) = true := by
  have psize : (Fmir.InlineFunc.emitWith site.callee site.callerSlots site.callerSlots
      (1 + site.callee.arms.size) site.args site.dsts site.resultTypes
      site.continuationOps transfer).arms.size = site.callee.arms.size + 2 := by
    unfold Fmir.InlineFunc.emitWith; simp; omega
  have hno := calleeNo
  unfold NoChecked at hno
  intro i a found
  rcases emitWith_region site.callee site.callerSlots (1 + site.callee.arms.size) site.args
      site.dsts site.resultTypes site.continuationOps transfer i a found with
    ⟨h0, rfl⟩ | ⟨j, b, hb, hij, rfl⟩ | ⟨hlast, rfl⟩
  · have eb := entry_bound_of_check site checked
    subst h0
    simp only [transferTargets, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    rw [psize]
    exact succ_lt_add_two eb
  · have hin := calleeIn j b hb
    have hnoB := hno j b hb
    rw [psize]
    cases ht : b.transfer with
    | jump dst args =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hin ⊢
      exact succ_lt_add_two hin
    | branch c yes ya no na =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq] at hin ⊢
      exact ⟨succ_lt_add_two hin.1, succ_lt_add_two hin.2⟩
    | select sel tgts fallback args =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets] at hin ⊢
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq, Array.toList_map, List.all_map] at hin ⊢
      constructor
      · rw [← List.all_map]
        exact blocks_all_lt_of_all_lt_shift (base := 1) (m := site.callee.arms.size + 2)
          hin.1 (by rw [Nat.add_comm]; exact Nat.le_succ _)
      · exact succ_lt_add_two hin.2
    | selectChecked sel tgts args => exact absurd ht (hnoB sel tgts args)
    | ret vals =>
      simp only [shiftArm, shiftTransfer, ht, transferTargets]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      rw [Nat.add_comm]
      exact Nat.lt_succ_self _
  · subst hlast
    rw [psize]
    exact tTargets

/-- The three structural invariants `splicedAgrees` needs of a spliced
program, bundled: a checked site whose callee is well-formed produces a
spliced program that is itself well-formed, so a spliced program can be fed
to the splice again (dependency-order composition). -/
public structure WellFormed (p : Fmir.Program) : Prop where
  good : Good p
  targetsIn : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
    (transferTargets a.transfer).all (· < p.arms.size) = true
  noChecked : NoChecked p

/-- A checked site over a well-formed callee yields a well-formed splice. -/
public theorem emit_wellFormed (site : Site) (checked : site.check = true)
    (calleeWf : WellFormed site.callee) :
    WellFormed site.program := by
  have good := (good_of_check site checked).1
  have tgt := (good_of_check site checked).2
  exact ⟨emit_good site checked,
    emit_targetsIn site checked calleeWf.noChecked (fun j b hb =>
      calleeWf.targetsIn j b hb),
    emit_noChecked site calleeWf.noChecked⟩

/-- A `FromSmir`-lowered callee is well-formed whenever its cells are checked:
this gives the base case for nested splicing. -/
public theorem lower_wellFormed (site : Site) (checked : site.check = true)
    (calleeFunc : Func) (lowered : Fmir.FromSmir.lower calleeFunc = some site.callee) :
    WellFormed site.callee := by
  have good := (good_of_check site checked).1
  have tgt := (good_of_check site checked).2
  have noChk := lower_noChecked calleeFunc site.callee lowered
  exact ⟨good, tgt, by
    intro i a found sel tgts sargs
    exact noChk i a found sel tgts sargs⟩

/-- A `WellFormed` spliced program can be used as the callee of a further
splice: `splicedAgrees`' structural hypotheses all follow from `WellFormed`. -/
public theorem spliced_agrees_of_wf (before after : Array Value) (p : Fmir.Program)
    (eargs dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (wf : WellFormed p) (callee : St) (size : callee.env.size = p.nVals)
    (dstRoom : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length)
    (contFits : Smir.Relocate.fits before.size cont = true)
    (resultRoom : results.all (· < before.size) = true)
    (k : Nat) (bid : BlockId) (hbound : bid < p.arms.size) :
    (match Fmir.run p.arms k bid callee with
     | .timeout =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           k (1 + bid) (Relocate.embed before after callee) = .timeout
     | .trap t =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           k (1 + bid) (Relocate.embed before after callee) = .trap t
     | .ret vals mem =>
       Fmir.run (emit p before.size before.size (p.arms.size + 1) eargs dsts types cont results).arms
           (k + 1) (1 + bid) (Relocate.embed before after callee) =
         portRet before dsts types cont results vals mem
     | .ok _ => True) := by
  exact splicedAgrees before after p eargs dsts types cont results wf.good callee size dstRoom
    unique arity contFits resultRoom wf.targetsIn k bid hbound

end Revold.Theorems.InlineFunc
