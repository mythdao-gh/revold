module

public import Revold.Fmir.InlineLeaf
public import Revold.Theorems.Relocate
public import Revold.Theorems.Func

set_option autoImplicit false

namespace Revold.Theorems.InlineLeaf

open Smir
open Fmir.InlineLeaf (Site inspect lower)

private def finish (body : Array Instr) (ids : List ValId) (st : St) : Res :=
  match runInstrsFrom st body 0 with
  | .error t => .trap t
  | .ok next => .ret (ids.map (fun id => next.env[id]?.getD (.i32 0))) next.mem

private theorem finish_exec (blocks : Array Block) (funcs : Array Func) (pc : BlockId)
    (st : St) (block : Block) (found : blocks[pc]? = some block) (ids : List ValId)
    (term : block.term = .ret ids) :
    execBlock blocks funcs 2 pc st = finish block.body ids st := by
  rw [Cfg.execBlock_unfold _ _ _ _ _ found 1, ← Cfg.runInstrsFrom_zero]
  unfold finish
  cases runInstrsFrom st block.body 0 with
  | error t => rfl
  | ok next =>
    change execTerm blocks funcs 1 block.term next = _
    rw [term, Cfg.execTerm_ret_nil]

private def resume (s : Site) (caller : Array Value) (result : Res) : Res :=
  match result with
  | .ret vals mem =>
    if vals.map Value.ty = s.resultTypes then
      match bindDsts ⟨caller, mem⟩ s.dsts vals with
      | some bound => finish s.continuationOps s.results bound
      | none => .trap .unreachable
    else .trap .unreachable
  | .trap t => .trap t
  | .timeout => .timeout
  | .ok _ => .trap .unreachable

private theorem bindDsts_size (st next : St) (dsts : List ValId) (vals : List Value)
    (h : bindDsts st dsts vals = some next) : next.env.size = st.env.size := by
  unfold bindDsts at h
  split at h
  · cases h
    have foldSize (writes : List (ValId × Value)) (env : Array Value) :
        (writes.foldl (fun a p => a.setIfInBounds p.1 p.2) env).size = env.size := by
      induction writes generalizing env with
      | nil => rfl
      | cons w ws ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]
    exact foldSize _ _
  · contradiction

private theorem emit_run (s : Site) (caller : Array Value) (callee : St)
    (hcaller : caller.size = s.callerSlots) (hcallee : callee.env.size = s.calleeSlots)
    (checked : s.check = true) :
    Fmir.run s.emit.arms 2 1 (Relocate.embed caller #[] callee) =
      resume s caller (finish s.calleeOps s.calleeResults callee) := by
  simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨_, opsOK⟩, readsOK⟩, dstsOK⟩, unique, arity⟩, contOK⟩, returnOK⟩ := checked
  have landing := Relocate.jumpStep caller #[] callee s.calleeOps s.calleeResults s.dsts
    s.resultTypes s.emit.arms 1 2 _ _ rfl rfl (by rw [hcaller]; rfl)
    (by rw [hcaller]; rfl) rfl (by rwa [hcallee]) (by rwa [hcallee])
    (by rwa [hcaller]) unique arity
  rw [Fmir.run, landing, finish]
  cases ran : runInstrsFrom callee s.calleeOps 0 with
  | error t => rfl
  | ok next =>
    dsimp only [resume]
    by_cases typed : (s.calleeResults.map (fun id => next.env[id]?.getD (.i32 0))).map Value.ty = s.resultTypes
    · simp only [typed, ite_true]
      cases bound : bindDsts (⟨caller, next.mem⟩ : St) s.dsts
          (s.calleeResults.map (fun id => next.env[id]?.getD (.i32 0))) with
      | none => rfl
      | some prefixState =>
        have size := (bindDsts_size _ _ _ _ bound).trans hcaller
        have memory : prefixState.mem = next.mem := by
          unfold bindDsts at bound
          split at bound
          · cases bound; rfl
          · contradiction
        have embedded : Relocate.embed prefixState.env #[] next =
            Relocate.embed #[] next.env prefixState := by
          simp only [Relocate.embed, Array.append_empty, Array.empty_append, memory]
        change Fmir.run s.emit.arms 1 2 (Relocate.embed prefixState.env #[] next) =
          finish s.continuationOps s.results prefixState
        let cont : Fmir.Arm := ⟨s.dsts.zip s.resultTypes, s.continuationOps, .ret s.results⟩
        have returned := Relocate.returnStepAt #[] next.env prefixState s.continuationOps s.results
          (by rwa [size]) (by rwa [size]) s.emit.arms 2 cont rfl
          (by change s.continuationOps = s.continuationOps.map (Smir.Relocate.instr 0)
              have idMap : Smir.Relocate.instr 0 = id := funext Relocate.instr_zero
              rw [idMap, Array.map_id])
          (by change Fmir.Transfer.ret s.results = .ret (s.results.map (0 + ·)); simp)
        rw [embedded, Fmir.run, returned, finish]
        cases runInstrsFrom prefixState s.continuationOps 0 <;> rfl
    · simp only [typed, ite_false]

private theorem inspect_layout (funcs : Array Func) (fid : FuncId) (s : Site)
    (inspected : inspect funcs fid = some s) :
    ∃ (caller callee : Func) (target : FuncId),
      funcs[fid]? = some caller ∧ funcs[target]? = some callee ∧
      caller.entry = 0 ∧ callee.entry = 0 ∧ callee.signature.params = s.paramTypes ∧
      caller.nVals = s.callerSlots ∧ callee.nVals = s.calleeSlots ∧
      callee.signature.results = s.resultTypes ∧
      caller.blocks = #[⟨[], #[], .call target s.args s.dsts 1 []⟩,
                        ⟨[], s.continuationOps, .ret s.results⟩] ∧
      callee.blocks = #[⟨[], s.calleeOps, .ret s.calleeResults⟩] := by
  unfold inspect at inspected
  cases found : funcs[fid]? with
  | none => simp [found] at inspected
  | some caller =>
    simp only [found, bind, Option.bind] at inspected
    split at inspected
    · rename_i _ entry
      split at inspected
      · next _ ops target args dsts cont results callerBlocks =>
        split at inspected
        · contradiction
        · next nonempty =>
          have empty : ops = #[] := by
            have he : ops.isEmpty = true := by
              cases h : ops.isEmpty <;> simp [h] at nonempty ⊢
            simpa using he
          cases foundCallee : funcs[target]? with
          | none => simp [foundCallee] at inspected
          | some callee =>
            rw [foundCallee] at inspected
            dsimp only at inspected
            split at inspected <;> try contradiction
            rename_i _ calleeEntry
            split at inspected <;> try contradiction
            rename_i _ body ids calleeBlocks
            cases inspected
            refine ⟨caller, callee, target, rfl, foundCallee, entry, calleeEntry, rfl,
              rfl, rfl, rfl, ?_, ?_⟩
            · simpa [empty] using congrArg List.toArray callerBlocks
            · simpa using congrArg List.toArray calleeBlocks
      · contradiction
    · contradiction

private theorem call_exec (s : Site) (funcs : Array Func) (callee : Func) (target : FuncId)
    (caller : St) (found : funcs[target]? = some callee)
    (entry : callee.entry = 0) (params : callee.signature.params = s.paramTypes)
    (types : callee.signature.results = s.resultTypes)
    (calleeBlocks : callee.blocks = #[⟨[], s.calleeOps, .ret s.calleeResults⟩])
    (vals : List Value) (read : callArgs caller s.args = some vals.toArray)
    (room : vals.length ≤ callee.nVals) :
    execBlock #[⟨[], #[], .call target s.args s.dsts 1 []⟩,
      ⟨[], s.continuationOps, .ret s.results⟩] funcs 4 0 caller =
      if vals.map Value.ty = s.paramTypes then
        resume s caller.env (finish s.calleeOps s.calleeResults (mkFrame callee vals.toArray caller.mem))
      else .trap .unreachable := by
  let blocks : Array Block := #[⟨[], #[], .call target s.args s.dsts 1 []⟩,
    ⟨[], s.continuationOps, .ret s.results⟩]
  change execBlock blocks funcs 4 0 caller = _
  have first : blocks[0]? = some ⟨[], #[], .call target s.args s.dsts 1 []⟩ := rfl
  rw [Cfg.execBlock_unfold _ _ _ _ _ first 3]
  change execTerm blocks funcs 3 (.call target s.args s.dsts 1 []) caller = _
  rw [execTerm]
  simp only [execCall, found, read, params, List.size_toArray, room,
    true_and, entry, types]
  split <;> try rfl
  have leaf : callee.blocks[0]? = some ⟨[], s.calleeOps, .ret s.calleeResults⟩ := by
    rw [calleeBlocks]; rfl
  rw [finish_exec _ _ _ _ _ leaf _ rfl]
  cases finish s.calleeOps s.calleeResults (mkFrame callee vals.toArray caller.mem) with
  | ret vals mem =>
    dsimp only [resume]
    split
    · cases bound : bindDsts (⟨caller.env, mem⟩ : St) s.dsts vals with
      | none => rfl
      | some next =>
        have edge : bindParams blocks 1 [] next = some next := by
          have lookup : blocks[1]? = some ⟨[], s.continuationOps, .ret s.results⟩ := rfl
          cases next
          simp [bindParams, lookup, bindArgs, bindDsts]
        dsimp only
        rw [edge]
        exact finish_exec blocks funcs 1 next _ rfl s.results rfl
    · rfl
  | trap | timeout | ok => rfl

private theorem append_zeros_write (before after : Array Value) (args : List Value)
    (rest : List Nat) (room : ∀ i ∈ rest, i < before.size) :
    rest.foldl (fun (e : Array Value) i => e.set! i args[i]!) (before ++ after) =
      rest.foldl (fun (e : Array Value) i => e.set! i args[i]!) before ++ after := by
  induction rest generalizing before with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, Array.set!_eq_setIfInBounds,
      Array.setIfInBounds_append_left (room i List.mem_cons_self)]
    apply ih
    intro j hj
    simpa only [Array.size_setIfInBounds] using room j (List.mem_cons_of_mem _ hj)

private theorem bindFrame_init (f : Func) (vals : List Value) (mem : ByteArray)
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
    · intro i h₁ h₂
      have inside : i < vals.length := by simpa using h₂
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
      rw [getElem!_pos _ _ (by simpa using inside)]
      simp
  simp [bindDsts, mkFrame, fits, zipped, List.foldl_map]

private theorem read_call (st : St) (ids : List ValId)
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

private theorem enter_step (s : Site) (caller : St) (callee : Func)
    (hcaller : caller.env.size = s.callerSlots) (hcallee : callee.nVals = s.calleeSlots)
    (checked : s.check = true) (vals : List Value)
    (read : s.args.mapM (fun id => caller.env[id]?) = some vals)
    (size : vals.length = s.args.length) :
    Fmir.step s.emit.arms 0 (Relocate.embed caller.env #[] (mkFrame callee #[] caller.mem)) =
      if vals.map Value.ty = s.paramTypes then
        .next 1 (Relocate.embed caller.env #[] (mkFrame callee vals.toArray caller.mem))
      else .trap .unreachable := by
  simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨readOK, arity, room⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
  let frame := mkFrame callee #[] caller.mem
  let ids := List.range s.paramTypes.length
  let dsts := ids.map (caller.env.size + ·)
  have reads : s.args.mapM (fun id => (Relocate.embed caller.env #[] frame).env[id]?) = some vals := by
    simp only [Relocate.embed, Array.append_empty]
    rw [Relocate.readPrefix caller frame.env s.args (by rwa [hcaller]), read]
  have first : s.emit.arms[0]? = some ⟨[], #[], .jump 1 s.args⟩ := rfl
  let arm : Fmir.Arm := ⟨dsts.zip s.paramTypes,
    s.calleeOps.map (Smir.Relocate.instr s.callerSlots),
    .jump 2 (s.calleeResults.map (s.callerSlots + ·))⟩
  have landing : s.emit.arms[1]? = some arm := by
    have layout : dsts = (List.range s.paramTypes.length).map (s.callerSlots + ·) := by
      dsimp [dsts, ids]
      rw [hcaller]
    simp only [arm, layout]
    rfl
  have len : dsts.length = s.paramTypes.length := by simp [dsts, ids]
  have fstZip : (dsts.zip s.paramTypes).map Prod.fst = dsts := by simp [List.map_fst_zip, len]
  have sndZip : (dsts.zip s.paramTypes).map Prod.snd = s.paramTypes := by simp [List.map_snd_zip, len]
  have nodup : dsts.Nodup := by
    dsimp [dsts, ids]
    rw [← List.range'_eq_map_range]
    exact paramSlots_nodup _ _
  unfold Fmir.step
  rw [first]
  dsimp only
  rw [Cfg.runInstrsFrom_zero]
  change Fmir.jump s.emit.arms 1 s.args (Relocate.embed caller.env #[] frame) = _
  simp only [Fmir.jump, landing, Option.bind_some, arm, bindArgs, reads, fstZip, sndZip,
    nodup, and_true]
  change (match (if vals.map Value.ty = s.paramTypes then
    bindDsts (Relocate.embed caller.env #[] frame) dsts vals else none) with
    | some next => Fmir.Step.next 1 next
    | none => Fmir.Step.trap .unreachable) = _
  by_cases typed : vals.map Value.ty = s.paramTypes
  · simp only [typed, ite_true]
    have length : vals.length = s.paramTypes.length := size.trans arity
    have paramFit : vals.length ≤ callee.nVals := by rw [length, hcallee]; exact room
    have inFrame : ids.all (· < frame.env.size) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have inside := Nat.lt_of_lt_of_le (List.mem_range.mp hi) room
      simpa [frame, mkFrame, hcallee] using inside
    change (match bindDsts (Relocate.embed caller.env #[] frame)
        (ids.map (caller.env.size + ·)) vals with
      | some next => Fmir.Step.next 1 next
      | none => Fmir.Step.trap .unreachable) = _
    rw [Relocate.bindFrame caller.env #[] frame ids vals inFrame]
    have bindInit : bindDsts frame ids vals = some (mkFrame callee vals.toArray caller.mem) := by
      simpa only [ids, length] using bindFrame_init callee vals caller.mem paramFit
    rw [bindInit]
    rfl
  · simp only [typed, ite_false]

/-- This executable splice agrees with the actual SMIR executor. Caller
arguments may occupy only the caller's declared slots. -/
public theorem lower_exec (funcs : Array Func) (fid : FuncId) (p : Fmir.Program)
    (lowered : lower funcs fid = some p) (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals) :
    Fmir.exec p 3 args mem = execFunc funcs fid 4 args mem := by
  unfold lower at lowered
  cases hi : inspect funcs fid with
  | none => simp [hi] at lowered
  | some s =>
    rw [hi] at lowered
    change (if s.check then some s.emit else none) = some p at lowered
    split at lowered
    · next checked =>
      cases lowered
      obtain ⟨caller, callee, target, hc, ht, entry, leafEntry, params, callerSlots, calleeSlots,
        types, callerBlocks, calleeBlocks⟩ := inspect_layout funcs fid s hi
      rw [Func.execFunc_entry _ _ _ _ _ _ hc, entry, callerBlocks]
      let st : St := ⟨Func.entryEnv caller args, mem⟩
      let frame := mkFrame callee #[] mem
      have hcaller : st.env.size = s.callerSlots := by
        change (Func.entryEnv caller args).size = _
        rw [Func.entryEnv_length, callerSlots]
      have checks := checked
      simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at checks
      obtain ⟨⟨⟨⟨⟨⟨⟨readOK, arity, room⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checks
      obtain ⟨vals, read, length⟩ := read_call st s.args (by rwa [hcaller])
      have fits : vals.length ≤ callee.nVals := by rw [length, arity, calleeSlots]; exact room
      have called := call_exec s funcs callee target st ht leafEntry params types calleeBlocks vals
        (by simp [callArgs, read]) fits
      change _ = execBlock _ funcs 4 0 st
      rw [called]
      have init : (List.replicate (s.callerSlots + s.calleeSlots) (.i32 0) : List Value).toArray =
          (List.replicate s.callerSlots (.i32 0) : List Value).toArray ++ frame.env := by
        have splitZeros (a b : Nat) : List.replicate (a + b) (Value.i32 0) =
            List.replicate a (.i32 0) ++ List.replicate b (.i32 0) := by
          induction a with
          | zero => simp
          | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
        have zeros : frame.env = (List.replicate s.calleeSlots (.i32 0) : List Value).toArray := by
          simp [frame, mkFrame, calleeSlots]
        rw [zeros, splitZeros s.callerSlots s.calleeSlots, List.append_toArray]
      have start : Fmir.exec s.emit 3 args mem =
          Fmir.run s.emit.arms 3 0 (Relocate.embed st.env #[] frame) := by
        unfold Fmir.exec
        change Fmir.run s.emit.arms 3 0
          ⟨(List.range args.length).foldl (fun e i => e.set! i args[i]!)
            (List.replicate (s.callerSlots + s.calleeSlots) (.i32 0)).toArray, mem⟩ = _
        rw [init, append_zeros_write]
        · simp only [Relocate.embed, Array.append_empty, st, Func.entryEnv, callerSlots]
          rfl
        · intro i hi'
          simpa using Nat.lt_of_lt_of_le (List.mem_range.mp hi') (callerSlots ▸ fit caller hc)
      rw [start, Fmir.run, enter_step s st callee hcaller calleeSlots checked vals read length]
      by_cases typed : vals.map Value.ty = s.paramTypes
      · simp only [typed, ite_true]
        have envSize (idxs : List Nat) (env : Array Value) :
            (idxs.foldl (fun e i => e.setIfInBounds i vals.toArray[i]!) env).size = env.size := by
          induction idxs generalizing env with
          | nil => rfl
          | cons i rest ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]
        exact emit_run s st.env _ hcaller (by simp only [mkFrame, envSize, List.size_toArray, List.length_replicate, calleeSlots]) checked
      · simp only [typed, ite_false]
    · contradiction

end Revold.Theorems.InlineLeaf
