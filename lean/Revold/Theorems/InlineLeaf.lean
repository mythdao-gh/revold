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
    Fmir.run s.emit.arms 2 0 (Relocate.embed caller #[] callee) =
      resume s caller (finish s.calleeOps s.calleeResults callee) := by
  simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨opsOK, readsOK⟩, dstsOK⟩, unique, arity⟩, contOK⟩, returnOK⟩ := checked
  have landing := Relocate.jumpStep caller #[] callee s.calleeOps s.calleeResults s.dsts
    s.resultTypes s.emit.arms 0 1 _ _ rfl rfl (by rw [hcaller]; rfl)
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
        change Fmir.run s.emit.arms 1 1 (Relocate.embed prefixState.env #[] next) =
          finish s.continuationOps s.results prefixState
        let cont : Fmir.Arm := ⟨s.dsts.zip s.resultTypes, s.continuationOps, .ret s.results⟩
        have returned := Relocate.returnStepAt #[] next.env prefixState s.continuationOps s.results
          (by rwa [size]) (by rwa [size]) s.emit.arms 1 cont rfl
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
      caller.entry = 0 ∧ callee.entry = 0 ∧ callee.signature.params = [] ∧
      caller.nVals = s.callerSlots ∧ callee.nVals = s.calleeSlots ∧
      callee.signature.results = s.resultTypes ∧
      caller.blocks = #[⟨[], #[], .call target [] s.dsts 1 []⟩,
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
      · next _ ops target dsts cont results callerBlocks =>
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
            rename_i _ calleeParams
            split at inspected <;> try contradiction
            rename_i _ body ids calleeBlocks
            cases inspected
            refine ⟨caller, callee, target, rfl, foundCallee, entry, calleeEntry, calleeParams,
              rfl, rfl, rfl, ?_, ?_⟩
            · simpa [empty] using congrArg List.toArray callerBlocks
            · simpa using congrArg List.toArray calleeBlocks
      · contradiction
    · contradiction

private theorem call_exec (s : Site) (funcs : Array Func) (callee : Func) (target : FuncId)
    (caller : St) (found : funcs[target]? = some callee)
    (entry : callee.entry = 0) (params : callee.signature.params = [])
    (types : callee.signature.results = s.resultTypes)
    (calleeBlocks : callee.blocks = #[⟨[], s.calleeOps, .ret s.calleeResults⟩]) :
    execBlock #[⟨[], #[], .call target [] s.dsts 1 []⟩,
      ⟨[], s.continuationOps, .ret s.results⟩] funcs 4 0 caller =
      resume s caller.env (finish s.calleeOps s.calleeResults (mkFrame callee #[] caller.mem)) := by
  let blocks : Array Block := #[⟨[], #[], .call target [] s.dsts 1 []⟩,
    ⟨[], s.continuationOps, .ret s.results⟩]
  change execBlock blocks funcs 4 0 caller = _
  have first : blocks[0]? = some ⟨[], #[], .call target [] s.dsts 1 []⟩ := rfl
  rw [Cfg.execBlock_unfold _ _ _ _ _ first 3]
  change execTerm blocks funcs 3 (.call target [] s.dsts 1 []) caller = _
  rw [execTerm]
  simp only [execCall, found, show callArgs caller [] = some #[] from rfl, params,
    Array.size_empty, Nat.zero_le, List.map_nil, and_self, ite_true,
    entry, types]
  have leaf : callee.blocks[0]? = some ⟨[], s.calleeOps, .ret s.calleeResults⟩ := by
    rw [calleeBlocks]; rfl
  rw [finish_exec _ _ _ _ _ leaf _ rfl]
  cases finish s.calleeOps s.calleeResults (mkFrame callee #[] caller.mem) with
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

/-- This executable splice agrees with the actual SMIR executor. The call
is nullary; caller arguments may occupy only the caller's declared slots. -/
public theorem lower_exec (funcs : Array Func) (fid : FuncId) (p : Fmir.Program)
    (lowered : lower funcs fid = some p) (args : List Value) (mem : ByteArray)
    (fit : ∀ caller, funcs[fid]? = some caller → args.length ≤ caller.nVals) :
    Fmir.exec p 2 args mem = execFunc funcs fid 4 args mem := by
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
      rw [Func.execFunc_entry _ _ _ _ _ _ hc, entry, callerBlocks,
        call_exec _ _ _ _ _ ht leafEntry params types calleeBlocks]
      let frame := mkFrame callee #[] mem
      have hcaller : (Func.entryEnv caller args).size = s.callerSlots := by
        rw [Func.entryEnv_length, callerSlots]
      have hcallee : frame.env.size = s.calleeSlots := by
        simp [frame, mkFrame, calleeSlots]
      rw [← emit_run s _ frame hcaller hcallee checked]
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
      unfold Fmir.exec
      change Fmir.run s.emit.arms 2 0 ⟨_, mem⟩ = _
      change Fmir.run s.emit.arms 2 0
        ⟨(List.range args.length).foldl (fun e i => e.set! i args[i]!)
          (List.replicate (s.callerSlots + s.calleeSlots) (.i32 0)).toArray, mem⟩ = _
      rw [init, append_zeros_write]
      · simp only [Relocate.embed, Array.append_empty, Func.entryEnv, callerSlots]
        rfl
      · intro i hi'
        simpa using Nat.lt_of_lt_of_le (List.mem_range.mp hi') (callerSlots ▸ fit caller hc)
    · contradiction

end Revold.Theorems.InlineLeaf
