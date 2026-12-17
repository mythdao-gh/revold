/-
Revold Theorems: agreement lemmas for the SMIR block-CFG evaluator
(`Smir/Run.lean`).

The v1 L0→L1 translation (`FromWasm.goSeq`) emits joins that pass no
values: each `jmp`, `brIf`, and `switch` carries empty arguments, and each
joined block has no parameters. Under the lookup and selector hypotheses
below, dispatch reaches the selected block with the state unchanged.

These lemmas are the per-construct core the CFG-join preservation theorem
(the block-level analogue of `Theorems/Memory.transPureM_sound`) composes
with `transPureM_sound` per block.

This file covers non-call terminators. Local call agreement lives in
`Theorems/CallAgreement.lean`.
-/
module

public import Revold.Smir.Run
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine

set_option autoImplicit false

namespace Revold.Theorems.Cfg

open Revold.Smir
open Revold.Theorems.StraightLine (execFrom corr toSmirVal)

/-! ## Executor bridge -/

/-- The array-indexed straight-line executor used by `execBlock` agrees
with the list-suffix executor used by the preservation theorems: running
from index `arr.size - k` is exactly `execFrom` over the suffix. Induction
on the distance `k` from the end; generalizes over the state so the step
case can apply the IH to the stepped state. -/
public theorem runInstrsFrom_eq_execFrom (arr : Array Instr) :
    ∀ (st : St) (k : Nat),
      runInstrsFrom st arr (arr.size - k) = execFrom st (arr.toList.drop (arr.size - k)) := by
  intro st k
  induction k generalizing st with
  | zero =>
    simp only [Nat.sub_zero]
    unfold runInstrsFrom
    simp only [Nat.le_refl, ite_true]
    have : arr.toList.drop arr.size = [] := by simp
    rw [this]
    rfl
  | succ k ih =>
    if hle : k + 1 ≤ arr.size then
      have hilt : arr.size - (k+1) < arr.size := by omega
      have hnotge : ¬ (arr.size - (k+1) ≥ arr.size) := by omega
      have hnext : arr.size - (k+1) + 1 = arr.size - k := by omega
      have hdec : arr.toList.drop (arr.size - (k+1))
          = arr.toList[arr.size - (k+1)] :: arr.toList.drop (arr.size - (k+1) + 1) :=
        List.drop_eq_getElem_cons hilt
      rw [hnext] at hdec
      rw [hdec]
      unfold runInstrsFrom
      simp only [hnotge, ite_false]
      split
      · next hnone =>
        exact absurd hnone (by simp [hilt])
      · next instr hsome =>
        have hget : arr.toList[arr.size - (k+1)] = instr := by
          have h2 : arr.toList[arr.size - (k+1)]? = some instr := by
            rw [Array.getElem?_toList]
            exact hsome
          obtain ⟨_, hget⟩ := List.getElem_of_getElem? h2
          exact hget
        rw [hget, hnext]
        simp only [execFrom]
        split
        · next st' hstep =>
          rw [hstep]
          exact ih st'
        · next t heq =>
          rw [heq]
    else
      have h0 : arr.size - (k+1) = 0 := by omega
      have h0k : arr.size - k = 0 := by omega
      rw [h0k] at ih
      rw [h0]
      exact ih st

/-- The entry-point corollary: running a whole block body from index 0 is
`execFrom` over the full instruction list. -/
public theorem runInstrsFrom_zero (arr : Array Instr) (st : St) :
    runInstrsFrom st arr 0 = execFrom st arr.toList := by
  have h := runInstrsFrom_eq_execFrom arr st arr.size
  rw [Nat.sub_self] at h
  exact h

/-! ## execBlock unfold -/

/-- `execBlock` at fuel `fuel+1` over a valid block: run the body through
the list-suffix executor, then dispatch the terminator at the leftover
fuel. (Fuel 0 is `.timeout` by definition; fuel 1 runs an empty body.) -/
public theorem execBlock_unfold (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) (blk : Block)
    (hblock : blocks[bid]? = some blk) :
    ∀ fuel : Nat,
      execBlock blocks funcs (fuel+1) bid st
        = match execFrom st blk.body.toList with
          | .error t => .trap t
          | .ok st' => execTerm blocks funcs fuel blk.term st' := by
  intro fuel
  unfold execBlock
  rw [hblock]
  simp only [runInstrsFrom_zero]
  rfl

/-! ## Zero-fuel helpers -/

/-- Zero fuel traps `.timeout`, never a real trap. -/
public theorem execBlock_zero_timeout (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) :
    execBlock blocks funcs 0 bid st = .timeout := by
  unfold execBlock
  rfl

/-- Zero fuel traps `.timeout`, never a real trap (terminator form). -/
public theorem execTerm_zero_timeout (blocks : Array Block) (funcs : Array Func)
    (term : Terminator) (st : St) :
    execTerm blocks funcs 0 term st = .timeout := by
  unfold execTerm
  rfl

/-! ## Block composition -/

/-- Composition: if running the block body produces `st1` (with the
preservation package for the straight-line fragment) and dispatching the
terminator at fuel 1 reaches `r`, then `execBlock` at fuel 1 reaches `r`. -/
public theorem execBlock_one_compose (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) (blk : Block)
    (hblock : blocks[bid]? = some blk)
    (st1 : St) (hbody : execFrom st blk.body.toList = .ok st1)
    (r : Res) (hterm : execTerm blocks funcs 0 blk.term st1 = r) :
    execBlock blocks funcs 1 bid st = r := by
  rw [execBlock_unfold blocks funcs bid st blk hblock 0, hbody]
  show execTerm blocks funcs 0 blk.term st1 = r
  exact hterm

/-- General composition: at any fuel `fuel+1`, body result `st1` and
terminator dispatch `execTerm fuel blk.term st1 = r` give `execBlock = r`. -/
public theorem execBlock_compose (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) (blk : Block) (fuel : Nat)
    (hblock : blocks[bid]? = some blk)
    (st1 : St) (hbody : execFrom st blk.body.toList = .ok st1)
    (r : Res) (hterm : execTerm blocks funcs fuel blk.term st1 = r) :
    execBlock blocks funcs (fuel+1) bid st = r := by
  rw [execBlock_unfold blocks funcs bid st blk hblock fuel, hbody]
  show execTerm blocks funcs fuel blk.term st1 = r
  exact hterm

/-! ## bindParams agreement -/

/-- Binding no parameters at a zero-parameter block is the identity. -/
public theorem bindParams_nil (blocks : Array Block) (bid : BlockId) (st : St)
    (blk : Block) (hblock : blocks[bid]? = some blk) (hp : blk.params = []) :
    bindParams blocks bid [] st = some st := by
  simp only [bindParams, hblock, hp]
  rfl

/-- Binding no parameters at a block is deterministic: it succeeds iff the
block exists and has no parameters. -/
public theorem bindParams_nil_eq (blocks : Array Block) (bid : BlockId) (st : St)
    (r : Option St) (h : bindParams blocks bid [] st = r) :
    r = some st ∨ r = none := by
  unfold bindParams at h
  split at h
  · -- blocks[bid]? = none: result is none
    exact Or.inr h.symm
  · next blk _heq =>
    cases hz : blk.params.length with
    | zero =>
      rw [hz] at h
      simp only [List.length_nil, BEq.refl, ite_true, List.foldl] at h
      exact Or.inl h.symm
    | succ n =>
      rw [hz] at h
      simp only [List.length_nil] at h
      exact Or.inr h.symm

/-! ## Terminator agreement -/

/-- `jmp` with no args to a zero-param block: the dispatch consumes one
fuel unit and execution continues at the target with the same state. -/
public theorem execTerm_jmp_nil (blocks : Array Block) (funcs : Array Func)
    (bid : BlockId) (st : St) (blk : Block)
    (hblock : blocks[bid]? = some blk) (hp : blk.params = []) :
    ∀ fuel' : CfgFuel,
      execTerm blocks funcs (fuel'+1) (.jmp bid []) st
        = execBlock blocks funcs fuel' bid st := by
  intro fuel'
  have hbp := bindParams_nil blocks bid st blk hblock hp
  cases fuel' with
  | zero =>
    unfold execTerm
    simp only [hbp]
  | succ f =>
    unfold execTerm
    simp only [hbp]

/-- The branch condition's value: `brIf` reads `st.env[cond]?`; a missing
or non-i32 binding traps (validation makes this impossible). -/
public def brIfTarget (cond : BlockId) (bid elseBid : BlockId)
    (st : St) : BlockId :=
  match st.env[cond]? with
  | some (.i32 c) => if c != 0 then bid else elseBid
  | _ => bid

/-- `brIf` with no branch args and no else args, over both zero-param
targets and a bound i32 condition: the dispatch consumes one fuel unit and
continues at whichever side the condition selects, with the state
unchanged. -/
public theorem execTerm_brIf_nil (blocks : Array Block) (funcs : Array Func)
    (cond bid elseBid : BlockId) (st : St) (c : UInt32)
    (tb eb : Block)
    (ht : blocks[bid]? = some tb) (he : blocks[elseBid]? = some eb)
    (hpT : tb.params = []) (hpE : eb.params = [])
    (hcond : st.env[cond]? = some (.i32 c)) :
    ∀ fuel' : CfgFuel,
      execTerm blocks funcs (fuel'+1) (.brIf cond bid [] elseBid []) st
        = execBlock blocks funcs fuel' (if c != 0 then bid else elseBid) st := by
  intro fuel'
  have hbpT := bindParams_nil blocks bid st tb ht hpT
  have hbpE := bindParams_nil blocks elseBid st eb he hpE
  cases fuel' with
  | zero =>
    simp only [execTerm, hcond, hbpT, hbpE]
    split
    · rfl
    · rfl
  | succ f =>
    simp only [execTerm, hcond, hbpT, hbpE]
    split
    · rfl
    · rfl

/-- The `brIfTarget` helper computes the same target the agreement lemma
proves: they agree when the condition is a bound i32. -/
public theorem brIfTarget_eq (cond bid elseBid : BlockId) (st : St) (c : UInt32)
    (hcond : st.env[cond]? = some (.i32 c)) :
    brIfTarget cond bid elseBid st = if c != 0 then bid else elseBid := by
  unfold brIfTarget
  rw [hcond]

/-- The selected switch edge has the same dispatch cost as a jump. -/
public theorem execTerm_switch_nil (blocks : Array Block) (funcs : Array Func)
    (selector : ValId) (targets : Array BlockId) (fallback : BlockId) (st : St)
    (c : UInt32) (blk : Block) (fuel : CfgFuel) (hc : st.env[selector]? = some (.i32 c))
    (hblk : blocks[targets[c.toNat]?.getD fallback]? = some blk) (hp : blk.params = []) :
    execTerm blocks funcs (fuel+1) (.switch selector targets fallback []) st =
      execBlock blocks funcs fuel (targets[c.toNat]?.getD fallback) st := by
  have hbp := bindParams_nil blocks _ st blk hblk hp
  simp only [execTerm, hc, hbp]

/-! ## ret agreement -/

/-- `ret` returns the mapped stack values: dispatching `.ret` yields the
lookup list over the returned ids (fuel is consumed by the dispatch). -/
public theorem execTerm_ret_nil (blocks : Array Block) (funcs : Array Func)
    (vals : List ValId) (st : St) :
    ∀ fuel' : CfgFuel,
      execTerm blocks funcs (fuel'+1) (.ret vals) st
        = .ret (vals.map (fun v => st.env[v]?.getD (.i32 0))) st.mem := by
  intro fuel'
  cases fuel' with
  | zero => simp only [execTerm]
  | succ f => simp only [execTerm]

/-- corr's pointwise map: the id list's env lookups equal the value list's
SMIR encodings, elementwise (both lists top-first, no reverse). -/
public theorem corr_map : ∀ (ids : List ValId) (vs : List Wasm.Value) (env : Array Smir.Value),
    corr env ids vs →
    ids.map (fun v => env[v]?.getD (.i32 0)) = vs.map toSmirVal := by
  intro ids
  induction ids with
  | nil =>
    intro vs env h
    cases vs with
    | nil => rfl
    | cons v tl =>
      simp only [corr, List.length_nil, List.length_cons] at h
      simp at h
  | cons id rest ih =>
    intro vs env h
    cases vs with
    | nil =>
      simp only [corr, List.length_cons, List.length_nil] at h
      simp at h
    | cons v tl =>
      simp only [corr] at h
      obtain ⟨hlen, hpoint⟩ := h
      have hlen' : rest.length = tl.length := by
        simp only [List.length_cons] at hlen
        omega
      have hhead : env[id]?.getD (.i32 0) = toSmirVal v := by
        have hp := hpoint 0 (by simp only [List.length_cons] at hlen ⊢; omega)
        rw [List.getD_cons_zero] at hp
        rw [List.getD_cons_zero] at hp
        rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at hp
        exact hp
      have hrest' : rest.map (fun x => env[x]?.getD (.i32 0)) = tl.map toSmirVal := by
        apply ih tl env
        constructor
        · exact hlen'
        · intro p hp'
          have hidx : p + 1 < (v :: tl).length := by
            simp only [List.length_cons] at hlen ⊢
            omega
          have hp := hpoint (p+1) hidx
          rw [List.getD_cons_succ] at hp
          rw [List.getD_cons_succ] at hp
          exact hp
      simp [List.map_cons, hhead, hrest']

/-- The ret value list of a translated function equals the L0 semantics'
final value stack, element-for-element (via the corr invariant). -/
public theorem ret_list_eq (vals : List ValId) (vs : List Wasm.Value)
    (env : Array Smir.Value)
    (hcorr : corr env vals vs) :
    vals.map (fun v => env[v]?.getD (.i32 0)) = vs.map toSmirVal := by
  apply corr_map vals vs env hcorr

/-! ## Chain composition -/

/-- A two-block chain: A dispatches `jmp b []` (one fuel), B's body runs
(via the executor bridge, no fuel), B dispatches `ret` (one fuel). Total
fuel for a clean run: one per block dispatch, plus one for the ret's
`succ` form. -/
public theorem chain_two :
    ∀ (blocks : Array Block) (funcs : Array Func)
        (a b : BlockId) (blkA blkB : Block) (st : St) (g : Nat)
        (st1 st2 : St) (valsB : List ValId),
    blocks[a]? = some blkA → blocks[b]? = some blkB →
    blkA.term = .jmp b [] → blkB.term = .ret valsB → blkB.params = [] →
    execFrom st blkA.body.toList = .ok st1 →
    execFrom st1 blkB.body.toList = .ok st2 →
    execBlock blocks funcs (g+4) a st
      = .ret (valsB.map (fun v => st2.env[v]?.getD (.i32 0))) st2.mem := by
  intro blocks funcs a b blkA blkB st g st1 st2 valsB
    hA hB htermA htermB hpB hAbody hBbody
  rw [execBlock_unfold blocks funcs a st blkA hA (g+3), hAbody]
  simp only [htermA]
  rw [execTerm_jmp_nil blocks funcs b st1 blkB hB hpB (g+2)]
  rw [execBlock_unfold blocks funcs b st1 blkB hB (g+1), hBbody]
  simp only [htermB]
  rw [execTerm_ret_nil blocks funcs valsB st2 g]

/-! ## execFunc setup -/

/-- General fold invariant: `set!` never changes an array's size. -/
public theorem foldl_size {args : List Value} : ∀ (n : Nat) (base : Array Value),
    ((List.range n).foldl (fun e i => e.set! i args[i]!) base).size = base.size := by
  intro n
  induction n with
  | zero => intro base; simp
  | succ k ih =>
    intro base
    rw [List.range_succ, List.foldl_append, List.foldl_cons]
    simp only [List.foldl_nil, Array.size_set!]
    exact ih _

/-- The entry environment size: `nVals` slots, args written in place. -/
public theorem entryEnv_size (f : Func) (args : List Value) :
    ((List.range args.length).foldl (fun e i => e.set! i args[i]!)
        (List.replicate f.nVals (.i32 0) |>.toArray)).size
      = f.nVals := by
  rw [foldl_size args.length (List.replicate f.nVals (.i32 0) |>.toArray)]
  simp [List.toArray]

/-- `execFunc` at a valid function index unfolds to `execBlock` on the
entry block over the zero-filled environment with args bound. -/
public theorem execFunc_unfold (funcs : Array Func) (f : Func) (fid : FuncId)
    (fuel : CfgFuel) (args : List Value) (mem : ByteArray)
    (hf : funcs[fid]? = some f) :
    execFunc funcs fid (fuel+1) args mem
      = execBlock f.blocks funcs (fuel+1) f.entry
          ⟨(List.range args.length).foldl (fun e i => e.set! i args[i]!)
            (List.replicate f.nVals (.i32 0) |>.toArray), mem⟩ := by
  simp only [execFunc, hf]

end Revold.Theorems.Cfg
