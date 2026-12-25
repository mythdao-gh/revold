module

public import Revold.Fmir.InlineLeaf
public import Revold.Theorems.Relocate
public import Revold.Theorems.Func

set_option autoImplicit false

namespace Revold.Theorems.InlineLeaf

open Smir
open Fmir.InlineLeaf (Site Chain inspectFrom lower)

@[expose] public def zeros (n : Nat) : Array Value := (List.replicate n (.i32 0)).toArray

public theorem zeros_add (a b : Nat) : zeros (a + b) = zeros a ++ zeros b := by
  have splitZeros : List.replicate (a + b) (Value.i32 0) =
      List.replicate a (.i32 0) ++ List.replicate b (.i32 0) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
  exact (congrArg List.toArray splitZeros).trans (List.append_toArray _ _).symm

private def extend (st : St) (slots : Array Value) : St := ⟨st.env ++ slots, st.mem⟩

private theorem extend_append (st : St) (a b : Array Value) :
    extend st (a ++ b) = extend (extend st a) b := by simp only [extend, Array.append_assoc]

public theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros]

private theorem bindDsts_frame (st next : St) (dsts : List ValId) (vals : List Value)
    (bound : bindDsts st dsts vals = some next) : next.env.size = st.env.size ∧ next.mem = st.mem := by
  unfold bindDsts at bound
  split at bound
  · cases bound
    have foldSize (writes : List (ValId × Value)) (env : Array Value) :
        (writes.foldl (fun a p => a.setIfInBounds p.1 p.2) env).size = env.size := by
      induction writes generalizing env with
      | nil => rfl
      | cons w ws ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]
    exact ⟨foldSize _ _, rfl⟩
  · contradiction

private theorem bind_extend (st : St) (past : Array Value) (dsts : List ValId) (vals : List Value)
    (room : dsts.all (· < st.env.size) = true) :
    bindDsts (extend st past) dsts vals = (bindDsts st dsts vals).map (extend · past) := by
  have eq := Relocate.bindPrefix st.env #[] ⟨past, st.mem⟩ dsts vals room
  simp only [Relocate.embed, Array.append_empty] at eq
  rw [show (⟨st.env, st.mem⟩ : St) = st by cases st; rfl] at eq
  change _ = _
  rw [show extend st past = ⟨st.env ++ past, st.mem⟩ from rfl, eq]
  cases bound : bindDsts st dsts vals with
  | none => rfl
  | some next => rw [← (bindDsts_frame _ _ _ _ bound).2]; rfl

public theorem finish_exec (blocks : Array Block) (funcs : Array Func) (pc : BlockId)
    (st : St) (block : Block) (found : blocks[pc]? = some block) (ids : List ValId)
    (term : block.term = .ret ids) (fuel : Nat) :
    execBlock blocks funcs (fuel + 2) pc st =
      match runInstrsFrom st block.body 0 with
      | .error t => .trap t
      | .ok next => .ret (ids.map (fun id => next.env[id]?.getD (.i32 0))) next.mem := by
  rw [Cfg.execBlock_unfold _ _ _ _ _ found (fuel + 1), ← Cfg.runInstrsFrom_zero]
  cases runInstrsFrom st block.body 0 with
  | error => rfl
  | ok next =>
    change execTerm blocks funcs (fuel + 1) block.term next = _
    rw [term, execTerm]

private inductive Layout (funcs : Array Func) (blocks : List Block) : BlockId → Chain → Prop where
  | ret {pc ops ids} (found : blocks[pc]? = some ⟨[], ops, .ret ids⟩) :
      Layout funcs blocks pc (.ret ops ids)
  | call {pc ops s tail} (callee : Func)
      (found : blocks[pc]? = some ⟨[], ops, .call s.target s.args s.dsts (pc + 1) []⟩)
      (target : funcs[s.target]? = some callee)
      (entry : callee.entry = 0) (size : callee.nVals = s.calleeSlots)
      (paramTypes : callee.signature.params = s.paramTypes)
      (resultTypes : callee.signature.results = s.resultTypes)
      (leaf : callee.blocks[0]? = some ⟨[], s.calleeOps, .ret s.calleeResults⟩)
      (next : Layout funcs blocks (pc + 1) tail) : Layout funcs blocks pc (.call ops s tail)

private theorem inspect_layout (funcs : Array Func) (pre rest : List Block) (ch : Chain)
    (inspected : inspectFrom funcs pre.length rest = some ch) :
    Layout funcs (pre ++ rest) pre.length ch := by
  induction rest generalizing pre ch with
  | nil => simp [inspectFrom] at inspected
  | cons blk rest ih =>
    unfold inspectFrom at inspected
    split at inspected
    · rename_i ops ids pc eq
      cases inspected
      apply Layout.ret
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rename_i _ _ ops target args dsts cont
      simp only [bind, Option.bind] at inspected
      split at inspected
      · contradiction
      · rename_i different
        have same : cont = pre.length + 1 := by simpa using different
        cases lookup : funcs[target]? with
        | none => simp [lookup] at inspected
        | some callee =>
          rw [lookup] at inspected
          dsimp only at inspected
          split at inspected <;> try contradiction
          rename_i _ entry
          split at inspected <;> try contradiction
          rename_i _ body ids leaf
          cases recur : inspectFrom funcs (pre.length + 1) rest with
          | none => simp [recur] at inspected
          | some tail =>
            rw [recur] at inspected
            dsimp only at inspected
            cases inspected
            subst cont
            let blk : Block := ⟨[], ops, .call target args dsts (pre.length + 1) []⟩
            have leafAt : callee.blocks[0]? = some ⟨[], body, .ret ids⟩ := by
              rw [← Array.getElem?_toList, leaf]; rfl
            have next := ih (pre ++ [blk]) tail (by simpa using recur)
            rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at next
            refine Layout.call callee ?_ lookup entry rfl rfl rfl leafAt next
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · contradiction

public theorem bindFrame_init (f : Func) (vals : List Value) (mem : ByteArray)
    (room : vals.length ≤ f.nVals) :
    bindDsts (mkFrame f #[] mem) (List.range vals.length) vals =
      some (mkFrame f vals.toArray mem) := by
  have fits : (List.range vals.length).all (· < f.nVals) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    exact decide_eq_true (Nat.lt_of_lt_of_le (List.mem_range.mp hi) room)
  have zipped : (List.range vals.length).zip vals =
      (List.range vals.length).map (fun i => (i, vals.toArray[i]!)) := by
    apply List.ext_getElem
    · simp
    · intro i _ h
      have inside : i < vals.length := by simpa using h
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
      rw [getElem!_pos _ _ (by simpa using inside)]
      simp
  simp [bindDsts, mkFrame, fits, zipped, List.foldl_map]

public theorem frame_size (f : Func) (vals : Array Value) (mem : ByteArray) :
    (mkFrame f vals mem).env.size = f.nVals := by
  have foldSize (idxs : List Nat) (env : Array Value) :
      (idxs.foldl (fun e i => e.setIfInBounds i vals[i]!) env).size = env.size := by
    induction idxs generalizing env with
    | nil => rfl
    | cons i rest ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]
  simp only [mkFrame, foldSize, List.size_toArray, List.length_replicate]


/-- A successful `mapM` over optional reads yields exactly the list of
results read, with absent reads replaced by the default. This bridges
`read_call`'s `mapM` witness to the goal-side `map ... getD` form. -/
public theorem mapM_getD {α β : Type} (f : α → Option β) (d : β) (xs : List α) :
    ∀ ys, xs.mapM f = some ys → ys = xs.map (fun x => (f x).getD d) := by
  induction xs with
  | nil => intro ys h; simp only [List.mapM_nil, Option.pure_def] at h; cases h; rfl
  | cons x rest ih =>
    intro ys h
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    cases hf : f x with
    | none => rw [hf] at h; contradiction
    | some v =>
      rw [hf] at h
      change ((List.mapM f rest).bind fun l => pure (v :: l)) = some ys at h
      cases hl : List.mapM f rest with
      | none => rw [hl] at h; contradiction
      | some ws =>
        rw [hl] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        cases h
        rw [List.map_cons, hf, Option.getD_some, ih ws hl]

public theorem read_call (st : St) (ids : List ValId)
    (room : ids.all (· < st.env.size) = true) :
    ∃ vals : List Value, ids.mapM (fun id => st.env[id]?) = some vals ∧ vals.length = ids.length := by
  induction ids with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons id ids ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at room
    obtain ⟨vals, read, size⟩ := ih room.2
    refine ⟨st.env[id]'room.1 :: vals, ?_, by simp [size]⟩
    simp only [List.mapM_cons, Array.getElem?_eq_getElem room.1, read]
    rfl

private theorem paramSlots_nodup (base count : Nat) : (List.range' base count).Nodup := by
  induction count generalizing base with
  | zero => exact List.nodup_nil
  | succ count ih =>
    change (base :: List.range' (base + 1) count).Nodup
    exact List.nodup_cons.mpr ⟨fun h => Nat.not_succ_le_self base (List.mem_range'_1.mp h).1, ih _⟩

private theorem enter_jump (s : Site) (caller : St) (past after : Array Value) (callee : Func)
    (arms : Array Fmir.Arm) (pc : Nat)
    (landing : arms[pc + 1]? = some (s.leaf (caller.env ++ past).size pc))
    (readOK : s.args.all (· < caller.env.size) = true)
    (room : s.paramTypes.length ≤ callee.nVals) (vals : List Value)
    (read : s.args.mapM (fun id => caller.env[id]?) = some vals)
    (length : vals.length = s.paramTypes.length) :
    Fmir.jump arms (pc + 1) s.args (Relocate.embed (caller.env ++ past) after (mkFrame callee #[] caller.mem)) =
      if vals.map Value.ty = s.paramTypes then
        .next (pc + 1) (Relocate.embed (caller.env ++ past) after (mkFrame callee vals.toArray caller.mem))
      else .trap .unreachable := by
  let before := caller.env ++ past
  let frame := mkFrame callee #[] caller.mem
  let ids := List.range s.paramTypes.length
  let dsts := ids.map (before.size + ·)
  have reads : s.args.mapM (fun id => (Relocate.embed before after frame).env[id]?) = some vals := by
    simp only [Relocate.embed, before, Array.append_assoc]
    rw [Relocate.readPrefix caller _ s.args readOK, read]
  have len : dsts.length = s.paramTypes.length := by simp [dsts, ids]
  have fstZip : (dsts.zip s.paramTypes).map Prod.fst = dsts := by simp [List.map_fst_zip, len]
  have sndZip : (dsts.zip s.paramTypes).map Prod.snd = s.paramTypes := by simp [List.map_snd_zip, len]
  have nodup : dsts.Nodup := by
    dsimp [dsts, ids]
    rw [← List.range'_eq_map_range]
    exact paramSlots_nodup _ _
  have params : (s.leaf before.size pc).params = dsts.zip s.paramTypes := rfl
  unfold Fmir.jump
  rw [landing]
  simp only [Option.bind_some]
  change (match bindArgs (s.leaf before.size pc).params s.args (Relocate.embed before after frame) with
    | some next => Fmir.Step.next (pc + 1) next
    | none => Fmir.Step.trap .unreachable) = _
  rw [params, bindArgs]
  change (match (s.args.mapM (fun id => (Relocate.embed before after frame).env[id]?)).bind
      (fun vs => if vs.map Value.ty = (dsts.zip s.paramTypes).map Prod.snd ∧
        ((dsts.zip s.paramTypes).map Prod.fst).Nodup then
        bindDsts (Relocate.embed before after frame) ((dsts.zip s.paramTypes).map Prod.fst) vs else none) with
    | some next => Fmir.Step.next (pc + 1) next
    | none => Fmir.Step.trap .unreachable) = _
  simp only [reads, Option.bind_some, fstZip, sndZip, nodup, and_true]
  change (match (if vals.map Value.ty = s.paramTypes then
    bindDsts (Relocate.embed before after frame) dsts vals else none) with
    | some next => Fmir.Step.next (pc + 1) next
    | none => Fmir.Step.trap .unreachable) = _
  by_cases typed : vals.map Value.ty = s.paramTypes
  · simp only [typed, ite_true]
    have paramFit : vals.length ≤ callee.nVals := length ▸ room
    have inFrame : ids.all (· < frame.env.size) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      simpa only [frame, frame_size, decide_eq_true_eq] using Nat.lt_of_lt_of_le (List.mem_range.mp hi) room
    change (match bindDsts (Relocate.embed before after frame) (ids.map (before.size + ·)) vals with
      | some next => Fmir.Step.next (pc + 1) next
      | none => Fmir.Step.trap .unreachable) = _
    rw [Relocate.bindFrame before after frame ids vals inFrame]
    have bindInit : bindDsts frame ids vals = some (mkFrame callee vals.toArray caller.mem) := by
      simpa only [ids, length] using bindFrame_init callee vals caller.mem paramFit
    rw [bindInit]
    rfl
  · simp only [typed, ite_false]

private theorem chain_lookup {α : Type} (pre xs : List α) (i : Nat) :
    (pre ++ xs).toArray[pre.length + i]? = xs[i]? := by
  rw [← Array.getElem?_toList, List.toList_toArray,
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

public theorem call_exec (funcs : Array Func) (blocks : Array Block) (spc fuel : Nat)
    (s : Site) (callee : Func) (caller : St)
    (target : funcs[s.target]? = some callee) (entry : callee.entry = 0)
    (params : callee.signature.params = s.paramTypes) (types : callee.signature.results = s.resultTypes)
    (leaf : callee.blocks[0]? = some ⟨[], s.calleeOps, .ret s.calleeResults⟩)
    (cont : ∃ (block : Block), blocks[spc + 1]? = some block ∧ block.params = [])
    (vals : List Value) (read : callArgs caller s.args = some vals.toArray)
    (room : vals.length ≤ callee.nVals) :
    execTerm blocks funcs (fuel + 3) (.call s.target s.args s.dsts (spc + 1) []) caller =
      if vals.map Value.ty = s.paramTypes then
        match runInstrsFrom (mkFrame callee vals.toArray caller.mem) s.calleeOps 0 with
        | .error t => .trap t
        | .ok next =>
          let results := s.calleeResults.map (fun id => next.env[id]?.getD (.i32 0))
          if results.map Value.ty = s.resultTypes then
            match bindDsts ⟨caller.env, next.mem⟩ s.dsts results with
            | some bound => execBlock blocks funcs (fuel + 2) (spc + 1) bound
            | none => .trap .unreachable
          else .trap .unreachable
      else .trap .unreachable := by
  rw [execTerm]
  simp only [execCall, target, read, params, List.size_toArray, room, true_and, entry, types]
  split <;> try rfl
  rw [finish_exec _ _ _ _ _ leaf _ rfl fuel]
  cases runInstrsFrom (mkFrame callee vals.toArray caller.mem) s.calleeOps 0 with
  | error => rfl
  | ok next =>
    dsimp only
    split <;> try rfl
    cases bindDsts (⟨caller.env, next.mem⟩ : St) s.dsts
        (s.calleeResults.map (fun id => next.env[id]?.getD (.i32 0))) with
    | none => rfl
    | some bound =>
      obtain ⟨block, atCont, empty⟩ := cont
      have edge : bindParams blocks (spc + 1) [] bound = some bound := by
        cases bound
        simp [bindParams, atCont, empty, bindArgs, bindDsts]
      dsimp only
      rw [edge]

private theorem Layout.head {funcs : Array Func} {blocks : List Block} {pc : BlockId} {chain : Chain}
    (lay : Layout funcs blocks pc chain) : ∃ (block : Block), blocks.toArray[pc]? = some block ∧ block.params = [] := by
  cases lay with
  | ret found => exact ⟨_, by rwa [← Array.getElem?_toList], rfl⟩
  | call _ found => exact ⟨_, by rwa [← Array.getElem?_toList], rfl⟩

private theorem Chain.arms_length (ch : Chain) (base pc : Nat) (params : List (ValId × Ty)) :
    (ch.arms base pc params).length = ch.ticks := by
  induction ch generalizing base pc params with
  | ret => rfl
  | call ops s tail ih => simp only [Fmir.InlineLeaf.Chain.arms, Fmir.InlineLeaf.Chain.ticks, List.length_cons, ih]

private theorem Chain.arms_head (ch : Chain) (base pc : Nat) (params : List (ValId × Ty)) :
    ∃ (arm : Fmir.Arm), (ch.arms base pc params)[0]? = some arm ∧ arm.params = params := by
  cases ch <;> exact ⟨_, rfl, rfl⟩

private theorem chain_run (funcs : Array Func) (blocks : List Block) (ch : Chain) (spc : BlockId)
    (lay : Layout funcs blocks spc ch) (callerSlots : Nat) (checked : ch.check callerSlots = true)
    (pre : List Fmir.Arm) (params : List (ValId × Ty)) (caller : St) (past : Array Value)
    (size : caller.env.size = callerSlots) :
    Fmir.run (pre ++ ch.arms (caller.env ++ past).size pre.length params).toArray
        ch.ticks pre.length (extend (extend caller past) (zeros ch.extraSlots)) =
      execBlock blocks.toArray funcs (ch.ticks + 1) spc caller := by
  induction lay generalizing pre params caller past with
  | @ret spc ops ids found =>
    simp only [Fmir.InlineLeaf.Chain.check, Bool.and_eq_true] at checked
    let arm : Fmir.Arm := ⟨params, ops, .ret ids⟩
    let arms := (pre ++ [arm]).toArray
    have located : arms[pre.length]? = some arm := chain_lookup pre [arm] 0
    have ops0 : arm.ops = ops.map (Smir.Relocate.instr 0) := by
      change ops = ops.map (Smir.Relocate.instr 0)
      rw [show Smir.Relocate.instr 0 = id from funext Relocate.instr_zero, Array.map_id]
    have ret0 : arm.transfer = .ret (ids.map (0 + ·)) := by simp [arm]
    have actual := Relocate.returnStepAt #[] past caller ops ids
      (by rw [size]; exact checked.1) (by rw [size]; exact checked.2)
      arms pre.length arm located ops0 ret0
    have block : blocks.toArray[spc]? = some ⟨[], ops, .ret ids⟩ := by rwa [← Array.getElem?_toList]
    change Fmir.run arms 1 pre.length (extend (extend caller past) #[]) =
      execBlock blocks.toArray funcs 2 spc caller
    rw [show extend (extend caller past) #[] = Relocate.embed #[] past caller by
      simp [extend, Relocate.embed], Fmir.run, actual, finish_exec _ _ _ _ _ block _ rfl 0]
    cases runInstrsFrom caller ops 0 <;> rfl
  | @call spc ops s tail callee found target entry calleeSize paramTypes resultTypes leaf next ih =>
    simp only [Fmir.InlineLeaf.Chain.check, Fmir.InlineLeaf.Site.check, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨callerOps, ⟨⟨⟨⟨readOK, arity, room⟩, leafOps⟩, retOK⟩, dstOK⟩, unique, dstArity⟩, tailOK⟩ := checked
    let base := (caller.env ++ past).size
    let pc := pre.length
    let dispatch := s.dispatch pc params ops
    let code := s.leaf base pc
    let landingParams := s.dsts.zip s.resultTypes
    let rest := tail.arms (base + s.calleeSlots) (pc + 2) landingParams
    let asms := dispatch :: code :: rest
    let arms := (pre ++ asms).toArray
    have located : arms[pc]? = some dispatch := chain_lookup pre asms 0
    have calleeAt : arms[pc + 1]? = some code := chain_lookup pre asms 1
    obtain ⟨exit, atExit, exitParams⟩ := Chain.arms_head tail (base + s.calleeSlots) (pc + 2) landingParams
    have contAt : arms[pc + 2]? = some exit := (chain_lookup pre asms 2).trans atExit
    have block : blocks.toArray[spc]? = some ⟨[], ops, .call s.target s.args s.dsts (spc + 1) []⟩ := by
      rwa [← Array.getElem?_toList]
    have start : extend (extend caller past) (zeros (s.calleeSlots + tail.extraSlots)) =
        Relocate.embed #[] (past ++ zeros (s.calleeSlots + tail.extraSlots)) caller := by
      simp [extend, Relocate.embed, Array.append_assoc]
    change Fmir.run arms (tail.ticks + 2) pc
        (extend (extend caller past) (zeros (s.calleeSlots + tail.extraSlots))) =
      execBlock blocks.toArray funcs (tail.ticks + 2 + 1) spc caller
    rw [start, Fmir.run, Cfg.execBlock_unfold _ _ _ _ _ block (tail.ticks + 2), ← Cfg.runInstrsFrom_zero]
    unfold Fmir.step
    rw [located]
    dsimp only
    have body := Relocate.runInstrs #[] (past ++ zeros (s.calleeSlots + tail.extraSlots)) ops caller (by rwa [size])
    have idMap : Smir.Relocate.instr 0 = id := funext Relocate.instr_zero
    simp only [Array.size_empty, idMap, Array.map_id] at body
    change (match (match runInstrsFrom (Relocate.embed #[] _ caller) ops 0 with
      | .error t => Fmir.Step.trap t
      | .ok st => Fmir.jump arms (pc + 1) s.args st) with
      | .next dst st => Fmir.run arms (tail.ticks + 1) dst st
      | .ret vs mem => .ret vs mem
      | .trap t => .trap t) = _
    rw [body]
    cases ran : runInstrsFrom caller ops 0 with
    | error => rfl
    | ok st =>
      have stSize := (Relocate.runInstrs_size ops caller st ran).trans size
      have beforeSize : (st.env ++ past).size = base := by
        simp only [base, Array.size_append, stSize, size]
      let unused := zeros tail.extraSlots
      have prep : Relocate.embed #[] (past ++ zeros (s.calleeSlots + tail.extraSlots)) st =
          Relocate.embed (st.env ++ past) unused (mkFrame callee #[] st.mem) := by
        have init : (mkFrame callee #[] st.mem).env = zeros s.calleeSlots := by
          simp [mkFrame, zeros, calleeSize]
        change (⟨#[] ++ st.env ++ (past ++ zeros (s.calleeSlots + tail.extraSlots)), st.mem⟩ : St) =
          ⟨((st.env ++ past) ++ (mkFrame callee #[] st.mem).env) ++ unused, st.mem⟩
        simp only [Array.empty_append, zeros_add, init, unused, Array.append_assoc]
      have reads : s.args.all (· < st.env.size) = true := by rwa [stSize]
      obtain ⟨args, read, length⟩ := read_call st s.args reads
      have count := length.trans arity
      have argRoom : s.paramTypes.length ≤ callee.nVals := by rwa [calleeSize]
      have entered := enter_jump s st past unused callee arms pc (by rwa [beforeSize]) reads argRoom args read count
      have called := call_exec funcs blocks.toArray spc (tail.ticks - 1) s callee st target entry paramTypes
        resultTypes leaf next.head args (by simp [callArgs, read]) (count ▸ argRoom)
      have ticksPos : 0 < tail.ticks := by cases tail <;> simp [Fmir.InlineLeaf.Chain.ticks]
      have fuel : tail.ticks - 1 + 3 = tail.ticks + 2 := by omega
      have leftFuel : tail.ticks - 1 + 2 = tail.ticks + 1 := by omega
      rw [fuel, leftFuel] at called
      dsimp only [Except.map]
      rw [prep, entered, called]
      by_cases typed : args.map Value.ty = s.paramTypes
      · simp only [typed, ite_true]
        let frame := mkFrame callee args.toArray st.mem
        have frameSize : frame.env.size = s.calleeSlots := (frame_size ..).trans calleeSize
        have jumped := Relocate.jumpStep (st.env ++ past) unused frame s.calleeOps s.calleeResults s.dsts
          s.resultTypes arms (pc + 1) (pc + 2) code exit calleeAt contAt
          (by rw [beforeSize]; rfl) (by rw [beforeSize]; rfl) exitParams (by rwa [frameSize])
          (by rwa [frameSize])
          (by
            rw [beforeSize]
            simp only [base, Array.size_append, size]
            exact List.all_eq_true.mpr fun id hi => decide_eq_true
              (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp (List.all_eq_true.mp dstOK id hi)) (Nat.le_add_right ..)))
          unique dstArity
        change Fmir.run arms (tail.ticks + 1) (pc + 1) _ = _
        rw [Fmir.run, jumped]
        cases ranLeaf : runInstrsFrom frame s.calleeOps 0 with
        | error => rfl
        | ok ended =>
          let vs := s.calleeResults.map (fun id => ended.env[id]?.getD (.i32 0))
          change (match (if vs.map Value.ty = s.resultTypes then _ else _ : Fmir.Step) with
            | .next dst state => Fmir.run arms tail.ticks dst state
            | .ret vs mem => .ret vs mem
            | .trap t => .trap t) =
            if vs.map Value.ty = s.resultTypes then _ else _
          by_cases good : vs.map Value.ty = s.resultTypes
          · simp only [good, ite_true]
            let updated : St := ⟨st.env, ended.mem⟩
            have dstRoom : s.dsts.all (· < updated.env.size) = true := by
              change s.dsts.all (· < st.env.size) = true
              rwa [stSize]
            have extending := bind_extend updated past s.dsts vs dstRoom
            change (match (match bindDsts (extend updated past) s.dsts vs with
              | some bound => Fmir.Step.next (pc + 2) (Relocate.embed bound.env unused ended)
              | none => Fmir.Step.trap .unreachable) with
              | .next dst state => Fmir.run arms tail.ticks dst state
              | .ret vs mem => .ret vs mem
              | .trap t => .trap t) =
              match bindDsts updated s.dsts vs with
              | some bound => execBlock blocks.toArray funcs (tail.ticks + 1) (spc + 1) bound
              | none => .trap .unreachable
            rw [extending]
            cases bound : bindDsts updated s.dsts vs with
            | none => rfl
            | some resumed =>
              obtain ⟨resumedSize, memEq⟩ := bindDsts_frame _ _ _ _ bound
              have resSize : resumed.env.size = callerSlots := resumedSize.trans stSize
              let history := past ++ ended.env
              have newBase : (resumed.env ++ history).size = base + s.calleeSlots := by
                have endedSize := (Relocate.runInstrs_size _ _ _ ranLeaf).trans frameSize
                simp only [history, Array.size_append, resSize, endedSize, base, size, Nat.add_assoc]
              have newPc : (pre ++ [dispatch, code]).length = pc + 2 := by simp [pc]
              have codeEq : ((pre ++ [dispatch, code]) ++ tail.arms (resumed.env ++ history).size
                  (pre ++ [dispatch, code]).length landingParams).toArray = arms := by
                simp [newBase, newPc, arms, asms, rest, List.append_assoc]
              have stateEq : extend (extend resumed history) unused =
                  Relocate.embed (extend resumed past).env unused ended := by
                change (⟨(resumed.env ++ history) ++ unused, resumed.mem⟩ : St) =
                  ⟨((resumed.env ++ past) ++ ended.env) ++ unused, ended.mem⟩
                rw [show resumed.mem = ended.mem from memEq, Array.append_assoc (xs := resumed.env) (ys := past) (zs := ended.env)]
              have ranTail := ih tailOK (pre ++ [dispatch, code]) landingParams resumed history resSize
              rw [codeEq, newPc, stateEq] at ranTail
              exact ranTail
          · simp only [good, ite_false]
      · simp only [typed, ite_false]

public theorem append_arg_writes (before after : Array Value) (args : List Value)
    (idxs : List Nat) (room : ∀ i ∈ idxs, i < before.size) :
    idxs.foldl (fun (e : Array Value) i => e.set! i args[i]!) (before ++ after) =
      idxs.foldl (fun (e : Array Value) i => e.set! i args[i]!) before ++ after := by
  induction idxs generalizing before with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, Array.set!_eq_setIfInBounds,
      Array.setIfInBounds_append_left (room i List.mem_cons_self)]
    apply ih
    intro j hj
    simpa only [Array.size_setIfInBounds] using room j (List.mem_cons_of_mem _ hj)

/-- Every accepted chain agrees with the SMIR executor, including exact traps,
return values and final memory. The number of emitted arms suffices as a tick
budget; SMIR takes one more unit of depth fuel. Entry arguments must fit the
original caller frame. -/
public theorem lower_exec (funcs : Array Func) (fid : FuncId) (p : Fmir.Program)
    (lowered : lower funcs fid = some p) (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals) :
    Fmir.exec p p.arms.size args mem = execFunc funcs fid (p.arms.size + 1) args mem := by
  unfold lower at lowered
  cases hc : funcs[fid]? with
  | none => simp [hc] at lowered
  | some caller =>
    simp only [hc, bind, Option.bind] at lowered
    split at lowered <;> try contradiction
    rename_i _ entry
    cases hi : inspectFrom funcs 0 caller.blocks.toList with
    | none => simp [hi] at lowered
    | some ch =>
      rw [hi] at lowered
      dsimp only at lowered
      split at lowered <;> try contradiction
      rename_i checked
      cases lowered
      let st : St := ⟨Func.entryEnv caller args, mem⟩
      have size : st.env.size = caller.nVals := Func.entryEnv_length caller args
      have layout := inspect_layout funcs [] caller.blocks.toList ch hi
      have exec := chain_run funcs caller.blocks.toList ch 0 layout caller.nVals checked [] [] st #[] size
      have ticks : (ch.arms caller.nVals 0 []).toArray.size = ch.ticks := by
        rw [List.size_toArray, Chain.arms_length]
      change Fmir.exec ⟨0, caller.nVals + ch.extraSlots, (ch.arms caller.nVals 0 []).toArray⟩
          (ch.arms caller.nVals 0 []).toArray.size args mem =
        execFunc funcs fid ((ch.arms caller.nVals 0 []).toArray.size + 1) args mem
      rw [ticks, Func.execFunc_entry _ _ _ _ _ _ hc, entry]
      simp only [List.length_nil, List.nil_append, Array.append_empty, Array.toArray_toList, size] at exec
      rw [← exec]
      unfold Fmir.exec
      change Fmir.run _ ch.ticks 0 ⟨(List.range args.length).foldl
        (fun e i => e.set! i args[i]!) (zeros (caller.nVals + ch.extraSlots)), mem⟩ = _
      rw [zeros_add, append_arg_writes]
      · simp only [extend, Array.append_empty]
        rfl
      · intro i hi'
        rw [zeros_size]
        exact Nat.lt_of_lt_of_le (List.mem_range.mp hi') (fit caller hc)

end Revold.Theorems.InlineLeaf
