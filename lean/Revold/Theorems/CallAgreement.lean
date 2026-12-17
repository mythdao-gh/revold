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

end Revold.Theorems.CallAgreement
