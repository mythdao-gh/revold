module

public import Revold.Theorems.CompilerSites
public import Revold.Theorems.SmirFuel

set_option autoImplicit false

namespace Revold.Theorems.CallAgreement

open Smir.FromWasm (transTy transFuncTy transFunc transModule)
open Reachability (TrapMatches)
open StraightLine (toSmirVal)
open Linear (StackAt)

private def sourceTy : Smir.Ty → Wasm.ValType
  | .i32 => .i32
  | .i64 => .i64
  | .funcref => .funcref
  | .externref => .externref

private def sourceSig (ft : Smir.FuncType) : Wasm.FuncType :=
  ⟨ft.params.map sourceTy, ft.results.map sourceTy⟩

private theorem sourceTy_transTy (ty : Wasm.ValType) : sourceTy (transTy ty) = ty := by
  cases ty <;> rfl

private theorem sourceSig_transFuncTy (ft : Wasm.FuncType) : sourceSig (transFuncTy ft) = ft := by
  cases ft
  simp [sourceSig, transFuncTy, List.map_map, Function.comp_def, sourceTy_transTy]

public theorem transFuncTy_eq_iff (a b : Wasm.FuncType) : transFuncTy a = transFuncTy b ↔ a = b := by
  constructor
  · intro h
    simpa only [sourceSig_transFuncTy] using congrArg sourceSig h
  · intro h
    cases h
    rfl

/-- For every source function index, either both runtime tables lack the
function or the target has a function with the translated signature. -/
public def FunctionIndices (mi : Wasm.ModuleInst) (funcs : Array Smir.Func) : Prop :=
  ∀ (fid : Nat), match mi.funcs[fid]? with
  | none => funcs[fid]? = none
  | some wf => ∃ (ft : Wasm.FuncType) (fn : Smir.Func), mi.types[wf.typeIdx]? = some ft ∧
      funcs[fid]? = some fn ∧ fn.signature = transFuncTy ft

/-- Recover the index and signature correspondence from module compilation,
not an independent annotation on the target table. -/
public theorem transModule_functionIndices (bounds : List Nat) (m : Wasm.Module)
    (out : Smir.Module) (mi : Wasm.ModuleInst)
    (translated : transModule bounds m = some out)
    (functions : mi.funcs = m.funcs) (types : mi.types = m.types) :
    FunctionIndices mi out.funcs := by
  intro fid
  rw [functions, types]
  cases h : m.funcs[fid]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp h
    have size := Smir.FromWasm.transModule_size bounds m out translated
    exact Array.getElem?_eq_none_iff.mpr (size.symm ▸ outside)
  | some wf =>
    obtain ⟨ft, fn, typeIdx, found, lowered⟩ :=
      Smir.FromWasm.transModule_lookup bounds m out fid wf translated h
    exact ⟨ft, fn, typeIdx, found, Smir.FromWasm.transFunc_signature bounds ft wf fn lowered⟩

/-- Successful resolution identifies the same function index. Failed
resolution produces the same trap kind, including signature mismatch. -/
public inductive DispatchMatches (mi : Wasm.ModuleInst) (funcs : Array Smir.Func) :
    Except Wasm.Trap (Wasm.Func × Wasm.FuncType) → Except Smir.Trap Smir.FuncId → Prop where
  | success (fid : Smir.FuncId) (wf : Wasm.Func) (ft : Wasm.FuncType) (fn : Smir.Func) :
      mi.funcs[fid]? = some wf → funcs[fid]? = some fn → fn.signature = transFuncTy ft →
      DispatchMatches mi funcs (.ok (wf, ft)) (.ok fid)
  | trap {wt : Wasm.Trap} {mt : Smir.Trap} : TrapMatches wt mt →
      DispatchMatches mi funcs (.error wt) (.error mt)

/-- The immutable table snapshot and expected signature embedded in SMIR
resolve just as the corresponding Wasm module table and type index do. -/
public theorem resolveIndirect_agrees (mi : Wasm.ModuleInst) (funcs : Array Smir.Func)
    (related : FunctionIndices mi funcs) (ty tableIdx slot : Nat) (ft : Wasm.FuncType)
    (table : Array (Option Nat))
    (expected : mi.types[ty]? = some ft) (tableLookup : mi.tables[tableIdx]? = some table) :
    DispatchMatches mi funcs (mi.resolveIndirect ty tableIdx slot)
      (Smir.resolveIndirect funcs (transFuncTy ft) table slot) := by
  unfold Wasm.ModuleInst.resolveIndirect Smir.resolveIndirect
  rw [expected, tableLookup]
  dsimp only
  cases entry : table[slot]? with
  | none => exact .trap .undefinedElem
  | some entry' =>
    cases entry' with
    | none => exact .trap .undefinedElem
    | some fid =>
      have h := related fid
      unfold Wasm.ModuleInst.resolveFunc
      dsimp only
      cases found : mi.funcs[fid]? with
      | none =>
        rw [found] at h
        rw [h]
        exact .trap .undefinedElem
      | some wf =>
        rw [found] at h
        obtain ⟨actual, fn, actualType, target, signature⟩ := h
        dsimp only
        rw [actualType, target]
        change DispatchMatches mi funcs
          (if actual = ft then .ok (wf, actual) else .error .indirectCallTypeMismatch)
          (if fn.signature = transFuncTy ft then .ok fid else .error .indirectCallTypeMismatch)
        by_cases same : actual = ft
        · have eq : fn.signature = transFuncTy ft := signature.trans (congrArg transFuncTy same)
          simp only [same, eq, ite_true]
          exact .success fid wf ft fn found target eq
        · have ne : fn.signature ≠ transFuncTy ft := fun eq =>
            same ((transFuncTy_eq_iff actual ft).mp (signature.symm.trans eq))
          simp only [same, ne, ite_false]
          exact .trap .indirectCallTypeMismatch

/-- A snapshot from the same module as the compiled functions preserves
indirect dispatch, without assuming independently populated runtime tables. -/
public theorem transModule_resolveIndirect (bounds : List Nat) (m : Wasm.Module)
    (out : Smir.Module) (mi : Wasm.ModuleInst) (tables : Array (Array (Option Nat)))
    (typeIdx tableIdx slot : Nat) (ft : Wasm.FuncType) (table : Array (Option Nat))
    (translated : transModule bounds m = some out) (instantiated : m.instantiate = some mi)
    (snapshot : m.tableSnapshot = some tables) (expected : m.types[typeIdx]? = some ft)
    (selected : tables[tableIdx]? = some table) :
    DispatchMatches mi out.funcs (mi.resolveIndirect typeIdx tableIdx slot)
      (Smir.resolveIndirect out.funcs (transFuncTy ft) table slot) := by
  obtain ⟨funcs, types, runtime, _⟩ := Wasm.Module.instantiate_indices instantiated
  have same : mi.tables = tables := Option.some.inj (runtime.symm.trans snapshot)
  apply resolveIndirect_agrees mi out.funcs
    (transModule_functionIndices bounds m out mi translated funcs types) typeIdx tableIdx slot ft table
  · rw [types]; exact expected
  · rw [same]; exact selected

private theorem mapM_lookup (env : Array Smir.Value) (ids : List Smir.ValId)
    (vs : List Wasm.Value) (stack : StackAt env ids vs) :
    ids.mapM (fun id => env[id]?) = some (vs.map toSmirVal) := by
  induction stack with
  | nil => rfl
  | cons h _ ih => simp [List.mapM_cons, h, ih]

private theorem stack_reverse (env : Array Smir.Value) (ids : List Smir.ValId)
    (vs : List Wasm.Value) (stack : StackAt env ids vs) : StackAt env ids.reverse vs.reverse := by
  have append {xs ys : List Smir.ValId} {as bs : List Wasm.Value}
      (left : StackAt env xs as) (right : StackAt env ys bs) : StackAt env (xs ++ ys) (as ++ bs) := by
    induction left with
    | nil => exact right
    | cons h _ ih => exact .cons h ih
  induction stack with
  | nil => exact .nil
  | cons h _ ih => simpa only [List.reverse_cons] using append ih (StackAt.cons h .nil)

/-- The translator reverses top-first operands into declaration-order
arguments. Lookup uses the same stack relation as the linear proof. -/
public theorem callArgs_agree (st : Smir.St) (ids : List Smir.ValId)
    (vs : List Wasm.Value) (stack : StackAt st.env ids vs) :
    Smir.callArgs st ids.reverse = some ((vs.reverse.map toSmirVal).toArray) := by
  unfold Smir.callArgs
  rw [mapM_lookup _ _ _ (stack_reverse _ _ _ stack)]

private theorem value_ty (v : Wasm.Value) : (toSmirVal v).ty = transTy v.typeOf := by
  cases v <;> rfl

private theorem argument_types (vals : List Wasm.Value) :
    (vals.map toSmirVal).map Smir.Value.ty = (vals.map Wasm.Value.typeOf).map transTy := by
  induction vals with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons, value_ty, ih]

private theorem StackAt.splitAt {env : Array Smir.Value} {ids : List Smir.ValId}
    {vs : List Wasm.Value} (h : StackAt env ids vs) (n : Nat) :
    StackAt env (ids.take n) (vs.take n) ∧ StackAt env (ids.drop n) (vs.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil, List.drop_nil]; exact ⟨.nil, .nil⟩
  | cons hx _ ih =>
    cases n with
    | zero => exact ⟨.nil, .cons hx (ih 0).2⟩
    | succ n => exact ⟨.cons hx (ih n).1, (ih n).2⟩

/-- A checked Wasm call frame supplies exactly the arguments read by the
SMIR call terminator. The untouched caller stack remains related. -/
public theorem prepareCall_agrees (ty : Wasm.FuncType) (caller entry : Wasm.St)
    (below : List Wasm.Value) (st : Smir.St) (ids : List Smir.ValId)
    (stack : StackAt st.env ids caller.stack) (memory : st.mem = caller.mem)
    (prepared : Wasm.prepareCall ty caller = some (entry, below)) :
    Smir.callArgs st (ids.take ty.params.length).reverse = some (entry.locals.map toSmirVal) ∧
    (entry.locals.map toSmirVal).toList.map Smir.Value.ty = (transFuncTy ty).params ∧
    StackAt st.env (ids.drop ty.params.length) below ∧ entry.stack = [] ∧ st.mem = entry.mem := by
  unfold Wasm.prepareCall at prepared
  dsimp only at prepared
  split at prepared
  · next wellTyped =>
    cases prepared
    have parts := StackAt.splitAt stack ty.params.length
    refine ⟨?_, ?_, parts.2, rfl, memory⟩
    · rw [callArgs_agree _ _ _ parts.1]
      simp
    · simp only [Array.toList_map, argument_types, wellTyped, transFuncTy]
  · contradiction

private def writeResults (env : Array Smir.Value) (dsts : List Smir.ValId)
    (vals : List Wasm.Value) : Array Smir.Value :=
  (dsts.zip (vals.map toSmirVal)).foldl (fun e pair => e.setIfInBounds pair.1 pair.2) env

private theorem writeResults_other (env : Array Smir.Value) (dsts : List Smir.ValId)
    (vals : List Wasm.Value) (id : Smir.ValId) (fresh : id ∉ dsts) :
    (writeResults env dsts vals)[id]? = env[id]? := by
  induction dsts generalizing env vals with
  | nil => rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      have hd : d ≠ id := fun eq => fresh (eq ▸ List.mem_cons_self)
      have ht : id ∉ ds := fun h => fresh (List.mem_cons_of_mem _ h)
      change (writeResults (env.setIfInBounds d (toSmirVal v)) ds vs)[id]? = env[id]?
      rw [ih _ _ ht, Array.getElem?_setIfInBounds_ne hd]

private theorem writeResults_new (env : Array Smir.Value) (dsts : List Smir.ValId)
    (vals : List Wasm.Value) (len : dsts.length = vals.length) (unique : dsts.Nodup)
    (room : ∀ d ∈ dsts, d < env.size) : StackAt (writeResults env dsts vals) dsts vals := by
  induction dsts generalizing env vals with
  | nil => cases vals with
    | nil => exact .nil
    | cons => simp at len
  | cons d ds ih =>
    cases vals with
    | nil => simp at len
    | cons v vs =>
      have hd := room d List.mem_cons_self
      have hu := List.nodup_cons.mp unique
      change StackAt (writeResults (env.setIfInBounds d (toSmirVal v)) ds vs) (d :: ds) (v :: vs)
      refine .cons ?_ (ih _ _ (by simpa using len) hu.2 ?_)
      · rw [writeResults_other _ _ _ _ hu.1, Array.getElem?_setIfInBounds_self, ite_eq_left hd]
      · intro id hm
        simpa only [Array.size_setIfInBounds] using room id (List.mem_cons_of_mem _ hm)

private theorem StackAt.append {env : Array Smir.Value} {xs ys : List Smir.ValId}
    {as bs : List Wasm.Value} (left : StackAt env xs as) (right : StackAt env ys bs) :
    StackAt env (xs ++ ys) (as ++ bs) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

/-- Bind callee results in declaration order. Distinct, in-bounds result
slots disjoint from the surviving stack preserve the caller correspondence. -/
public theorem bindDsts_agree (st : Smir.St) (dsts surviving : List Smir.ValId)
    (results below : List Wasm.Value) (len : dsts.length = results.length)
    (unique : dsts.Nodup) (room : ∀ id ∈ dsts, id < st.env.size)
    (fresh : ∀ id ∈ surviving, id ∉ dsts) (stack : StackAt st.env surviving below) :
    ∃ next, Smir.bindDsts st dsts (results.map toSmirVal) = some next ∧ next.mem = st.mem ∧
      StackAt next.env (dsts.reverse ++ surviving) (results.reverse ++ below) := by
  let env := writeResults st.env dsts results
  have newSlots : StackAt env dsts results := writeResults_new st.env dsts results len unique room
  have oldSlots : StackAt env surviving below := by
    induction stack with
    | nil => exact .nil
    | @cons id ids v vs read _ ih =>
      refine .cons ?_ (ih (fun i hm => fresh i (List.mem_cons_of_mem _ hm)))
      change (writeResults st.env dsts results)[id]? = _
      rw [writeResults_other _ _ _ _ (fresh id List.mem_cons_self), read]
  have check : dsts.all (fun id => decide (id < st.env.size)) = true :=
    List.all_eq_true.mpr (fun id hm => decide_eq_true (room id hm))
  refine ⟨{st with env := env}, ?_, rfl, StackAt.append (stack_reverse _ _ _ newSlots) oldSlots⟩
  simp only [Smir.bindDsts, List.length_map, len, BEq.refl, check, Bool.and_self, ite_true]
  rfl

/-- A typed edge transfers the declaration-order arguments to the block's
parameter destinations while preserving other live values and memory. The
source slots may overlap the destination slots; all reads precede writes. -/
public theorem bindParams_agree (blocks : Array Smir.Block) (bid : Smir.BlockId)
    (blk : Smir.Block) (st : Smir.St) (args surviving : List Smir.ValId)
    (values below : List Wasm.Value) (found : blocks[bid]? = some blk)
    (inputs : StackAt st.env args values) (stack : StackAt st.env surviving below)
    (types : (values.map Wasm.Value.typeOf).map transTy = blk.params.map Prod.snd)
    (unique : (blk.params.map Prod.fst).Nodup)
    (room : ∀ id ∈ blk.params.map Prod.fst, id < st.env.size)
    (fresh : ∀ id ∈ surviving, id ∉ blk.params.map Prod.fst) :
    ∃ next, Smir.bindParams blocks bid args st = some next ∧ next.mem = st.mem ∧
      StackAt next.env ((blk.params.map Prod.fst).reverse ++ surviving) (values.reverse ++ below) := by
  have len : (blk.params.map Prod.fst).length = values.length := by
    simpa only [List.length_map] using (congrArg List.length types).symm
  obtain ⟨next, written, memory, live⟩ :=
    bindDsts_agree st (blk.params.map Prod.fst) surviving values below len unique room fresh stack
  refine ⟨next, ?_, memory, live⟩
  have typed := (argument_types values).trans types
  simp [Smir.bindParams, Smir.bindArgs, found, mapM_lookup _ _ _ inputs, typed, unique, written]

/-- Resume the two callers after a successful callee return. The SMIR
continuation sees the same memory and stack values as the Wasm suffix. -/
public theorem resumeCall_agrees (ty : Wasm.FuncType) (caller returned : Wasm.St)
    (below : List Wasm.Value) (st : Smir.St) (dsts surviving : List Smir.ValId)
    (unique : dsts.Nodup) (room : ∀ id ∈ dsts, id < st.env.size)
    (fresh : ∀ id ∈ surviving, id ∉ dsts) (stack : StackAt st.env surviving below)
    (arity : dsts.length = ty.results.length)
    (resultTypes : ((returned.stack.take ty.results.length).reverse.map Wasm.Value.typeOf) = ty.results)
    (resume : Wasm.St → Wasm.Res) :
    ∃ next : Smir.St, ∃ source : Wasm.St,
      Wasm.Res.onCall (.ret returned) ty caller below resume = resume source ∧
      Smir.bindDsts {st with mem := returned.mem} dsts
        ((returned.stack.take ty.results.length).reverse.map toSmirVal) = some next ∧
      source.locals = caller.locals ∧ next.mem = source.mem ∧
      StackAt next.env (dsts.reverse ++ surviving) source.stack := by
  let results := (returned.stack.take ty.results.length).reverse
  have len : dsts.length = results.length := by
    have h := congrArg List.length resultTypes
    exact arity.trans (by simpa only [List.length_map, results] using h.symm)
  obtain ⟨next, bound, mem, live⟩ := bindDsts_agree {st with mem := returned.mem}
    dsts surviving results below len unique room fresh stack
  let source : Wasm.St := {caller with stack := results.reverse ++ below, mem := returned.mem}
  refine ⟨next, source, ?_, bound, rfl, mem, live⟩
  simp only [Wasm.Res.onCall, resultTypes, ite_true, source, results, List.reverse_reverse]

/-- At a call boundary the callee either traps or supplies exactly its
signature's result stack. Timeout is not a finished callee outcome. -/
public inductive CalleeMatches (ty : Wasm.FuncType) : Wasm.Res → Smir.Res → Prop where
  | normal (ws : Wasm.St) : ws.stack.reverse.map Wasm.Value.typeOf = ty.results →
      CalleeMatches ty (.ok ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | explicit (ws : Wasm.St) : ws.stack.reverse.map Wasm.Value.typeOf = ty.results →
      CalleeMatches ty (.ret ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | implicit (ws : Wasm.St) : ws.stack.reverse.map Wasm.Value.typeOf = ty.results →
      CalleeMatches ty (.br 0 ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | trap {wt : Wasm.Trap} {mt : Smir.Trap} : TrapMatches wt mt →
      CalleeMatches ty (.trap wt) (.trap mt)

/-- Observable outcomes after the caller resumes. -/
public inductive CallMatches : Wasm.Res → Smir.Res → Prop where
  | normal (ws : Wasm.St) : CallMatches (.ok ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | explicit (ws : Wasm.St) : CallMatches (.ret ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | trap {wt : Wasm.Trap} {mt : Smir.Trap} : TrapMatches wt mt → CallMatches (.trap wt) (.trap mt)

/-- Local simulation for the actual call executors, given agreement of
recursive execution in the callee and in the continuation. The latter
receives the updated memory, the fresh result slots, and the unchanged
surviving caller slots. This does not assert that the translator emits calls. -/
public theorem invoke_agrees (ty : Wasm.FuncType) (wf : Wasm.Func) (callee : Smir.Func)
    (funcs : Array Smir.Func) (fid : Smir.FuncId) (blocks : Array Smir.Block)
    (cont : Smir.BlockId) (block : Smir.Block) (caller entry : Wasm.St)
    (below : List Wasm.Value) (st : Smir.St) (ids dsts : List Smir.ValId)
    (wrun : List Wasm.Instr → Wasm.St → Wasm.Res) (wresume : Wasm.St → Wasm.Res)
    (run : Array Smir.Block → Smir.BlockId → Smir.St → Smir.Res)
    (found : funcs[fid]? = some callee) (sig : callee.signature = transFuncTy ty)
    (nextBlock : blocks[cont]? = some block) (noParams : block.params = [])
    (stack : StackAt st.env ids caller.stack) (memory : st.mem = caller.mem)
    (prepared : Wasm.prepareCall ty caller = some (entry, below))
    (capacity : entry.locals.size ≤ callee.nVals)
    (distinct : dsts.Nodup) (room : ∀ id ∈ dsts, id < st.env.size)
    (fresh : ∀ id ∈ ids.drop ty.params.length, id ∉ dsts) (arity : dsts.length = ty.results.length)
    (body : CalleeMatches ty (wrun wf.body.toList entry)
      (run callee.blocks callee.entry (Smir.mkFrame callee (entry.locals.map toSmirVal) st.mem)))
    (suffix : ∀ source next, source.locals = caller.locals → next.mem = source.mem →
      StackAt next.env (dsts.reverse ++ ids.drop ty.params.length) source.stack →
      CallMatches (wresume source) (run blocks cont next)) :
    CallMatches (Wasm.invoke (.ok (wf, ty)) caller wrun wresume)
      (Smir.execCall blocks funcs st fid (ids.take ty.params.length).reverse dsts cont [] run) := by
  obtain ⟨args, types, tail, _, _⟩ := prepareCall_agrees ty caller entry below st ids stack memory prepared
  have valid : (entry.locals.map toSmirVal).size ≤ callee.nVals ∧
      (entry.locals.map toSmirVal).toList.map Smir.Value.ty = callee.signature.params :=
    ⟨by simpa only [Array.size_map] using capacity, by rw [sig]; exact types⟩
  simp only [Wasm.invoke, prepared, Smir.execCall, found, args]
  rw [ite_eq_left valid]
  generalize wrun wf.body.toList entry = w at body ⊢
  generalize run callee.blocks callee.entry (Smir.mkFrame callee (entry.locals.map toSmirVal) st.mem) = r at body ⊢
  cases body with
  | trap h => exact .trap h
  | normal ws h | explicit ws h | implicit ws h =>
    have length : ws.stack.length = ty.results.length := by
      simpa only [List.length_map, List.length_reverse] using congrArg List.length h
    have take : ws.stack.take ty.results.length = ws.stack := List.take_of_length_le (Nat.le_of_eq length)
    have expected : (ws.stack.reverse.map toSmirVal).map Smir.Value.ty = callee.signature.results := by
      rw [argument_types, h, sig]
      rfl
    obtain ⟨next, source, resume, bound, locals, mem, live⟩ :=
      resumeCall_agrees ty caller ws below st dsts (ids.drop ty.params.length) distinct room fresh tail arity
        (by rw [take]; exact h) wresume
    rw [take] at bound
    have continuation := Cfg.bindParams_nil blocks cont next block nextBlock noParams
    simp only [Wasm.Res.onCall, take, h, ite_true, expected, bound, continuation] at resume ⊢
    rw [resume]
    exact suffix source next locals mem live

private theorem direct_source_eq (mi : Wasm.ModuleInst) (fid fuel : Nat)
    (rest : List Wasm.Instr) (caller : Wasm.St) :
    Wasm.evalSeq (fuel + 1) (.call fid :: rest) mi caller =
      Wasm.invoke (mi.resolveFunc fid) caller (fun code => Wasm.evalSeq fuel code mi)
        (Wasm.evalSeq fuel rest mi) := by
  rw [Wasm.evalSeq.eq_def (fuel+1)]

/-- A direct call and its zero-parameter continuation agree at the actual
terminator dispatch. The callee and continuation premises are the two
recursive simulation obligations, at the residual budgets. -/
public theorem execDirect_agrees (mi : Wasm.ModuleInst) (ty : Wasm.FuncType)
    (wf : Wasm.Func) (callee : Smir.Func) (funcs : Array Smir.Func) (fid : Smir.FuncId)
    (blocks : Array Smir.Block) (cont : Smir.BlockId) (block : Smir.Block)
    (rest : List Wasm.Instr) (caller entry : Wasm.St) (below : List Wasm.Value)
    (st : Smir.St) (ids dsts : List Smir.ValId) (sourceFuel targetFuel : Nat)
    (resolved : mi.resolveFunc fid = .ok (wf, ty))
    (found : funcs[fid]? = some callee) (sig : callee.signature = transFuncTy ty)
    (nextBlock : blocks[cont]? = some block) (noParams : block.params = [])
    (stack : StackAt st.env ids caller.stack) (memory : st.mem = caller.mem)
    (prepared : Wasm.prepareCall ty caller = some (entry, below))
    (capacity : entry.locals.size ≤ callee.nVals)
    (distinct : dsts.Nodup) (room : ∀ id ∈ dsts, id < st.env.size)
    (fresh : ∀ id ∈ ids.drop ty.params.length, id ∉ dsts) (arity : dsts.length = ty.results.length)
    (body : CalleeMatches ty (Wasm.evalSeq sourceFuel wf.body.toList mi entry)
      (Smir.execBlock callee.blocks funcs targetFuel callee.entry
        (Smir.mkFrame callee (entry.locals.map toSmirVal) st.mem)))
    (suffix : ∀ source next, source.locals = caller.locals → next.mem = source.mem →
      StackAt next.env (dsts.reverse ++ ids.drop ty.params.length) source.stack →
      CallMatches (Wasm.evalSeq sourceFuel rest mi source)
        (Smir.execBlock blocks funcs targetFuel cont next)) :
    CallMatches (Wasm.evalSeq (sourceFuel + 1) (.call fid :: rest) mi caller)
      (Smir.execTerm blocks funcs (targetFuel + 1)
        (.call fid (ids.take ty.params.length).reverse dsts cont []) st) := by
  rw [direct_source_eq, resolved]
  unfold Smir.execTerm
  exact invoke_agrees ty wf callee funcs fid blocks cont block caller entry below st ids dsts
    (fun code => Wasm.evalSeq sourceFuel code mi) (Wasm.evalSeq sourceFuel rest mi)
    (fun bs bid next => Smir.execBlock bs funcs targetFuel bid next)
    found sig nextBlock noParams stack memory prepared capacity distinct room fresh arity body suffix

/-- For a failed indirect lookup the callee is never run: the executed
instructions agree on the trap, independently of either remaining budget. -/
public theorem execIndirect_trap_agrees (mi : Wasm.ModuleInst) (funcs : Array Smir.Func)
    (related : FunctionIndices mi funcs) (typeIdx tableIdx : Nat) (ty : Wasm.FuncType)
    (table : Array (Option Nat)) (expected : mi.types[typeIdx]? = some ty)
    (tableLookup : mi.tables[tableIdx]? = some table) (slot : UInt32)
    (caller : Wasm.St) (below : List Wasm.Value) (stack : caller.stack = .i32 slot :: below)
    (st : Smir.St) (selector : Smir.ValId) (lookup : st.env[selector]? = some (.i32 slot))
    (rest : List Wasm.Instr) (blocks : Array Smir.Block) (args dsts : List Smir.ValId)
    (cont : Smir.BlockId) (contArgs : List Smir.ValId) (sourceFuel targetFuel : Nat)
    (wt : Wasm.Trap) (failed : mi.resolveIndirect typeIdx tableIdx slot.toNat = .error wt) :
    CallMatches (Wasm.evalSeq (sourceFuel + 1) (.callIndirect typeIdx tableIdx :: rest) mi caller)
      (Smir.execTerm blocks funcs (targetFuel + 1)
        (.callIndirect (transFuncTy ty) table selector args dsts cont contArgs) st) := by
  have dispatch := resolveIndirect_agrees mi funcs related typeIdx tableIdx slot.toNat ty table
    expected tableLookup
  rw [failed] at dispatch
  generalize target : Smir.resolveIndirect funcs (transFuncTy ty) table slot.toNat = result at dispatch
  cases dispatch with
  | trap hmatch =>
    rw [Wasm.evalSeq.eq_def (sourceFuel+1)]
    dsimp only
    rw [stack]
    dsimp only
    rw [failed]
    unfold Smir.execTerm
    dsimp only
    rw [lookup]
    dsimp only
    rw [target]
    exact .trap hmatch

private theorem indirect_source_eq (mi : Wasm.ModuleInst) (typeIdx tableIdx fuel : Nat)
    (rest : List Wasm.Instr) (caller : Wasm.St) (slot : UInt32) (values : List Wasm.Value)
    (stack : caller.stack = .i32 slot :: values) :
    Wasm.evalSeq (fuel + 1) (.callIndirect typeIdx tableIdx :: rest) mi caller =
      Wasm.invoke (mi.resolveIndirect typeIdx tableIdx slot.toNat) {caller with stack := values}
        (fun code => Wasm.evalSeq fuel code mi) (Wasm.evalSeq fuel rest mi) := by
  rw [Wasm.evalSeq.eq_def (fuel+1)]
  dsimp only
  rw [stack]

/-- A successful indirect dispatch has the same local simulation as a
successful direct call once the selector is consumed and the table resolves. -/
public theorem execIndirect_agrees (mi : Wasm.ModuleInst) (ty : Wasm.FuncType)
    (funcs : Array Smir.Func) (indices : FunctionIndices mi funcs)
    (typeIdx tableIdx : Nat) (expectedTy : Wasm.FuncType) (table : Array (Option Nat))
    (expected : mi.types[typeIdx]? = some expectedTy) (tableLookup : mi.tables[tableIdx]? = some table)
    (slot : UInt32) (selector : Smir.ValId) (values : List Wasm.Value)
    (wf : Wasm.Func) (blocks : Array Smir.Block) (cont : Smir.BlockId) (block : Smir.Block)
    (rest : List Wasm.Instr) (caller entry : Wasm.St) (below : List Wasm.Value)
    (st : Smir.St) (ids dsts : List Smir.ValId) (sourceFuel targetFuel : Nat)
    (resolved : mi.resolveIndirect typeIdx tableIdx slot.toNat = .ok (wf, ty))
    (nextBlock : blocks[cont]? = some block) (noParams : block.params = [])
    (sourceSelector : caller.stack = .i32 slot :: values)
    (targetSelector : st.env[selector]? = some (.i32 slot))
    (stack : StackAt st.env ids values) (memory : st.mem = caller.mem)
    (prepared : Wasm.prepareCall ty {caller with stack := values} = some (entry, below))
    (distinct : dsts.Nodup) (room : ∀ id ∈ dsts, id < st.env.size)
    (fresh : ∀ id ∈ ids.drop ty.params.length, id ∉ dsts) (arity : dsts.length = ty.results.length)
    (body : ∀ (fid : Smir.FuncId) (callee : Smir.Func), mi.funcs[fid]? = some wf → funcs[fid]? = some callee →
      callee.signature = transFuncTy ty → entry.locals.size ≤ callee.nVals ∧
      CalleeMatches ty (Wasm.evalSeq sourceFuel wf.body.toList mi entry)
        (Smir.execBlock callee.blocks funcs targetFuel callee.entry
          (Smir.mkFrame callee (entry.locals.map toSmirVal) st.mem)))
    (suffix : ∀ source next, source.locals = caller.locals → next.mem = source.mem →
      StackAt next.env (dsts.reverse ++ ids.drop ty.params.length) source.stack →
      CallMatches (Wasm.evalSeq sourceFuel rest mi source)
        (Smir.execBlock blocks funcs targetFuel cont next)) :
    CallMatches (Wasm.evalSeq (sourceFuel + 1) (.callIndirect typeIdx tableIdx :: rest) mi caller)
      (Smir.execTerm blocks funcs (targetFuel + 1)
        (.callIndirect (transFuncTy expectedTy) table selector
          (ids.take ty.params.length).reverse dsts cont []) st) := by
  have dispatch := resolveIndirect_agrees mi funcs indices typeIdx tableIdx slot.toNat expectedTy table
    expected tableLookup
  rw [resolved] at dispatch
  generalize target : Smir.resolveIndirect funcs (transFuncTy expectedTy) table slot.toNat = result at dispatch
  cases dispatch with
  | success fid _ _ callee src found sig =>
    obtain ⟨capacity, calleeRun⟩ := body fid callee src found sig
    rw [indirect_source_eq mi typeIdx tableIdx sourceFuel rest caller slot values sourceSelector, resolved]
    unfold Smir.execTerm
    dsimp only
    rw [targetSelector]
    dsimp only
    rw [target]
    exact invoke_agrees ty wf callee funcs fid blocks cont block {caller with stack := values}
      entry below st ids dsts (fun code => Wasm.evalSeq sourceFuel code mi)
      (Wasm.evalSeq sourceFuel rest mi) (fun bs bid next => Smir.execBlock bs funcs targetFuel bid next)
      found sig nextBlock noParams stack memory prepared capacity distinct room fresh arity calleeRun suffix

end Revold.Theorems.CallAgreement
