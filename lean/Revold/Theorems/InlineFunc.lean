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
    (caller : St) (args : List ValId) (entry : Fmir.Arm) (params : List (ValId × Ty))
    (entryFound : p.arms[p.entry]? = some entry) (entryParams : entry.params = params)
    (room : args.all (· < before.size) = true)
    (frameRoom : (params.map Prod.fst).all (· < caller.env.size) = true) :
    Fmir.step (emit p before.size before.size landing args [] [] #[] []).arms 0
        (Relocate.embed before after caller) =
      let vals := args.map (fun id => before[id]?.getD (.i32 0))
      if vals.map Value.ty = params.map Prod.snd ∧ (params.map Prod.fst).Nodup then
        match Smir.bindDsts caller (params.map Prod.fst) vals with
        | some bound => .next (1 + p.entry) (Relocate.embed before after bound)
        | none => .trap .unreachable
      else .trap .unreachable := by
  have dispatch := Fmir.InlineFunc.emit_entry p before.size before.size landing args [] [] #[] []
  unfold Fmir.step
  rw [dispatch]
  simp only [Cfg.runInstrsFrom_zero, StraightLine.execFrom]
  rw [show 1 + p.entry = p.entry + 1 from Nat.add_comm 1 p.entry]
  unfold Fmir.jump
  rw [armAt p before.size before.size landing args [] [] #[] [] p.entry entry entryFound]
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
public theorem landingStep (p : Fmir.Program) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId)
    (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true)
    (resultRoom : results.all (· < pre.env.size) = true) :
    Fmir.step (emit p pre.env.size pre.env.size (p.arms.size + 1) [] dsts types cont results).arms
        (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      match runInstrsFrom pre cont 0 with
      | .error t => .trap t
      | .ok next => .ret (results.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  unfold Fmir.step
  rw [Fmir.InlineFunc.emit_landing p pre.env.size pre.env.size (p.arms.size + 1) [] dsts types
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


/-- The returning case as a conditional: the landing jump fires only when the
callee's result types match `types`, and a mismatch traps. This mirrors the
type check in `execCall`, so the run correspondence can case on it. -/
public theorem stepShiftRetIte (before after : Array Value) (p : Fmir.Program)
    (dst : BlockId) (callee next : St) (a : Fmir.Arm) (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (reads : vals.all (· < next.env.size) = true)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms (1 + dst)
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
  rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results dst a found]
  obtain ⟨params, ops, tr⟩ := a
  simp only at transferEq
  subst transferEq
  simp only [shiftArm, shiftTransfer, body, ran, Except.map]
  unfold Fmir.jump
  rw [Fmir.InlineFunc.emit_landing p before.size before.size (p.arms.size + 1) [] dsts types cont results]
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
  exact stepShiftRetIte before after p dst callee next a found fits ran vals transferEq
    dsts types cont results reads room unique arity


/-- Once the spliced program reaches its landing arm, any further tick budget
yields exactly the caller's continuation outcome. This is what makes the
landing step absorb the extra tick a spliced callee needs. -/
public theorem landingRun (p : Fmir.Program) (dsts : List ValId) (types : List Ty)
    (cont : Array Instr) (results : List ValId) (pre : St) (past : Array Value)
    (fits : Smir.Relocate.fits pre.env.size cont = true)
    (resultRoom : results.all (· < pre.env.size) = true) :
    ∀ n : Nat,
      Fmir.run (Fmir.InlineFunc.emit p pre.env.size pre.env.size (p.arms.size + 1) [] dsts types
          cont results).arms
        (n + 1) (p.arms.size + 1) (⟨pre.env ++ past, pre.mem⟩ : St) =
      match runInstrsFrom pre cont 0 with
      | .error t => .trap t
      | .ok next => .ret (results.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  intro n
  rw [Fmir.run, landingStep p dsts types cont results pre past fits resultRoom]
  cases runInstrsFrom pre cont 0 with
  | error t => rfl
  | ok next => rfl


/-- A spliced callee contains no checked-indirect transfer. -/
public def NoChecked (p : Fmir.Program) : Prop :=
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
public theorem returnPort (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (vals : List Value) (mem : ByteArray) (bound : St)
    (boundArgs : Smir.bindDsts ⟨before, mem⟩ dsts vals = some bound)
    (fits : Smir.Relocate.fits bound.env.size cont = true)
    (resultRoom : results.all (· < bound.env.size) = true) (past : Array Value) (n : Nat) :
    Fmir.run (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
        (n + 1) (p.arms.size + 1) (⟨(bound.env ++ past) ++ after, mem⟩ : St) =
      portBound cont results bound := by
  have sz : bound.env.size = before.size :=
    (bindDsts_size ⟨before, mem⟩ dsts vals bound boundArgs)
  have memEq : bound.mem = mem := bindDsts_mem ⟨before, mem⟩ dsts vals bound boundArgs
  have h := landingRun p dsts types cont results bound (past ++ after) fits resultRoom n
  rw [sz] at h
  rw [← memEq]
  rw [Array.append_assoc]
  rw [h]
  rfl


/-- Every callee `jump` step maps to a spliced step one block further, binding
the target's parameters inside the private frame. Stated as an equation on the
spliced step, matching on the same argument binding. -/
public theorem spliceJump (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (bid : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[bid]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (target : BlockId) (jargs : List ValId) (transferEq : a.transfer = .jump target jargs)
    (b : Fmir.Arm) (targetFound : p.arms[target]? = some b) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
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
  rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results bid
    ⟨params, ops, .jump target jargs⟩ found]
  dsimp only
  simp only [shiftArm, shiftTransfer]
  rw [bodyShift before after callee ⟨params, ops, .jump target jargs⟩ fits, ran]
  dsimp only [Except.map]
  cases hb : Smir.bindArgs b.params jargs next with
  | none =>
    exact jumpShiftGenNone before after p (p.arms.size + 1) before.size [] dsts types cont results
      target jargs next b targetFound jroom paramsRoom hb
  | some bound =>
    exact jumpShiftGen before after p (p.arms.size + 1) before.size [] dsts types cont results
      target jargs next bound b targetFound jroom paramsRoom hb


/-- A callee branch step, as an equation on the spliced step. The spliced
branch reads the relocated condition and takes the relocated edge, binding the
target's parameters inside the private frame. -/
public theorem branchCase (before after : Array Value) (p : Fmir.Program)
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
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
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
  have armEq : (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .branch (before.size + cond) (1 + yes) (ya.map (before.size + ·))
          (1 + no) (na.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results dst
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
      have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size [] dsts types cont
        results yes ya next b f yaRoom paramsRoom hb
      rw [jn]
    | some bound =>
      have js := jumpShiftGen before after p (p.arms.size + 1) before.size [] dsts types cont
        results yes ya next bound b f yaRoom paramsRoom hb
      rw [js]
  · have z : (c != 0) = false := Bool.eq_false_iff.mpr h
    have f : p.arms[no]? = some b := by rw [z] at targetFound; simpa using targetFound
    simp only [z, Bool.false_eq_true, ite_false]
    cases hb : Smir.bindArgs b.params na next with
    | none =>
      have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size [] dsts types cont
        results no na next b f naRoom paramsRoom hb
      rw [jn]
    | some bound =>
      have js := jumpShiftGen before after p (p.arms.size + 1) before.size [] dsts types cont
        results no na next bound b f naRoom paramsRoom hb
      rw [js]



/-- A callee switch step, as an equation on the spliced step: the relocated
targets are indexed by the same scrutinee value. -/
public theorem selectCase (before after : Array Value) (p : Fmir.Program)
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
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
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
  have armEq : (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms[1 + dst]? =
      some ⟨params.map (fun q => (before.size + q.1, q.2)),
        ops.map (Smir.Relocate.instr before.size),
        .select (before.size + sel) (targets.map (1 + ·)) (1 + fallback)
          (sargs.map (before.size + ·))⟩ := by
    rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
    rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results dst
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
    have jn := jumpShiftGenNone before after p (p.arms.size + 1) before.size [] dsts types cont
      results (targets[c.toNat]?.getD fallback) sargs next b targetFound sargsRoom paramsRoom hb
    rw [jn]
  | some bound =>
    have js := jumpShiftGen before after p (p.arms.size + 1) before.size [] dsts types cont
      results (targets[c.toNat]?.getD fallback) sargs next bound b targetFound sargsRoom paramsRoom hb
    rw [js]


/-- A callee return diverts to the caller's landing arm, binding the caller's
destinations from the callee's private result slots. When the result types do
not match, both programs trap. -/
public theorem returnCase (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (dst : BlockId) (callee next : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true)
    (ran : runInstrsFrom callee a.ops 0 = .ok next)
    (size : callee.env.size = p.nVals)
    (vals : List ValId) (transferEq : a.transfer = .ret vals)
    (room : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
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
  exact stepShiftRetIte before after p dst callee next ⟨params, ops, .ret vals⟩ found fits ran
    vals rfl dsts types cont results reads room unique arity


/-- A callee body that traps makes the spliced step trap identically, for any
spliced layout. -/
public theorem trapCase (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (dst : BlockId) (callee : St) (a : Fmir.Arm)
    (found : p.arms[dst]? = some a)
    (fits : Smir.Relocate.fits callee.env.size a.ops = true) (t : Trap)
    (ran : runInstrsFrom callee a.ops 0 = .error t) :
    Fmir.step (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
        (1 + dst) (Relocate.embed before after callee) = .trap t := by
  have body := bodyShift before after callee a fits
  unfold Fmir.step
  rw [show 1 + dst = dst + 1 from Nat.add_comm 1 dst]
  rw [armAt p before.size before.size (p.arms.size + 1) [] dsts types cont results dst a found]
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

end Revold.Theorems.InlineFunc
