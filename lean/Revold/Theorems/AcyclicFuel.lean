module

public import Revold.Theorems.TargetFuel
public import Revold.Theorems.CompilerSites
public import Revold.Theorems.SmirFuel

set_option autoImplicit false

namespace Revold.Theorems.AcyclicFuel

open Revold.Smir
open TargetFuel (Visit visit jump Ranked)

/-- The outgoing destinations of a call-free terminator. All switch entries,
including the default, are checked whether or not they can be selected. -/
@[expose] public def successors : Terminator → Option (List BlockId)
  | .jmp dst _ => some [dst]
  | .brIf _ yes _ no _ => some [yes, no]
  | .switch _ targets fallback _ => some (fallback :: targets.toList)
  | .ret _ => some []
  | .call .. | .callIndirect .. => none

public def rankAt (ranks : Array Nat) (bid : BlockId) : Nat := ranks[bid]?.getD 0

public def checkBlock (blocks : Array Block) (ranks : Array Nat) (bid : BlockId) : Bool :=
  match blocks[bid]?.bind (fun blk => successors blk.term) with
  | none => false
  | some edges => edges.all (fun dst => decide (dst < blocks.size ∧ rankAt ranks dst < rankAt ranks bid))

/-- Check a proposed reverse topological ranking. `none` is refusal, not an
execution outcome. A successful budget is uniform over arguments and memory. -/
@[expose] public def check (f : Func) (ranks : Array Nat) : Option Nat :=
  if ranks.size = f.blocks.size ∧ f.entry < f.blocks.size ∧
      (List.range f.blocks.size).all (checkBlock f.blocks ranks) then
    some (2 * (rankAt ranks f.entry + 1))
  else none

/-- Propose a reverse topological rank by propagating successor ranks once
per block. A sink stays at zero. The proposal is not trusted: `infer`
checks every edge before using it. -/
public def propose (f : Func) : Array Nat :=
  (List.range f.blocks.size).foldl (fun ranks _ =>
    f.blocks.map fun blk =>
      ((successors blk.term).getD []).foldl
        (fun best dst => max best (rankAt ranks dst + 1)) 0)
    (Array.replicate f.blocks.size 0)

/-- Derive a uniform budget without a caller-provided ranking. Reject any
proposal that cannot certify a call-free acyclic CFG. -/
@[expose] public def infer (f : Func) : Option Nat := check f (propose f)

private def route (edges : List BlockId) : Visit → Prop
  | .next dst _ => dst ∈ edges
  | .ret .. | .trap .. => True

private theorem route_jump {blocks : Array Block} {dst : BlockId} {args : List ValId}
    {st : St} {edges : List BlockId} (mem : dst ∈ edges) : route edges (jump blocks dst args st) := by
  unfold jump
  split
  · exact mem
  · trivial

private theorem switch_mem (targets : Array BlockId) (fallback : BlockId) (idx : Nat) :
    targets[idx]?.getD fallback ∈ fallback :: targets.toList := by
  cases h : targets[idx]? with
  | none => exact List.mem_cons_self
  | some dst =>
    obtain ⟨hi, hd⟩ := Array.getElem_of_getElem? h
    exact List.mem_cons_of_mem _ (hd ▸ Array.getElem_mem_toList (xs := targets) (i := idx) (h := hi))

private theorem visit_routes (blocks : Array Block) (bid : BlockId) (st : St)
    (blk : Block) (edges : List BlockId) (found : blocks[bid]? = some blk)
    (edgesOf : successors blk.term = some edges) :
    ∃ v, visit blocks bid st = some v ∧ route edges v := by
  unfold visit
  rw [found]
  dsimp only
  split
  · exact ⟨_, rfl, trivial⟩
  · rename_i s _
    cases ht : blk.term with
    | jmp dst args =>
      rw [ht] at edgesOf
      cases edgesOf
      exact ⟨_, rfl, route_jump List.mem_cons_self⟩
    | brIf selector yes ya no na =>
      rw [ht] at edgesOf
      cases edgesOf
      dsimp only
      cases s.env[selector]? with
      | none => exact ⟨_, rfl, trivial⟩
      | some w =>
        cases w with
        | i32 c =>
          dsimp only
          split
          · exact ⟨_, rfl, route_jump List.mem_cons_self⟩
          · exact ⟨_, rfl, route_jump (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        | _ => exact ⟨_, rfl, trivial⟩
    | switch selector targets fallback args =>
      rw [ht] at edgesOf
      cases edgesOf
      dsimp only
      cases s.env[selector]? with
      | none => exact ⟨_, rfl, trivial⟩
      | some w =>
        cases w with
        | i32 c => exact ⟨_, rfl, route_jump (switch_mem targets fallback c.toNat)⟩
        | _ => exact ⟨_, rfl, trivial⟩
    | ret _ => exact ⟨_, rfl, trivial⟩
    | call _ _ _ _ _ | callIndirect _ _ _ _ _ _ _ => rw [ht] at edgesOf; contradiction

private theorem checkBlock_edges (blocks : Array Block) (ranks : Array Nat) (bid : BlockId)
    (valid : checkBlock blocks ranks bid = true) :
    ∃ (blk : Block) (edges : List BlockId), blocks[bid]? = some blk ∧ successors blk.term = some edges ∧
      ∀ dst ∈ edges, dst < blocks.size ∧ rankAt ranks dst < rankAt ranks bid := by
  unfold checkBlock at valid
  cases hb : blocks[bid]? with
  | none => simp [hb] at valid
  | some blk =>
    cases hs : successors blk.term with
    | none => simp [hb, hs] at valid
    | some edges =>
      simp only [hb, Option.bind_some, hs, List.all_eq_true, decide_eq_true_eq] at valid
      exact ⟨blk, edges, rfl, hs, valid⟩

private theorem ranked (blocks : Array Block) (ranks : Array Nat)
    (valid : (List.range blocks.size).all (checkBlock blocks ranks) = true) :
    Ranked blocks (fun bid _ => bid < blocks.size) (fun bid _ => rankAt ranks bid) := by
  have atBlock : ∀ bid, bid < blocks.size → checkBlock blocks ranks bid = true :=
    fun bid inside => List.all_eq_true.mp valid bid (List.mem_range.mpr inside)
  constructor
  · intro bid st inside
    obtain ⟨blk, edges, found, hs, _⟩ := checkBlock_edges blocks ranks bid (atBlock bid inside)
    obtain ⟨v, h, _⟩ := visit_routes blocks bid st blk edges found hs
    exact ⟨v, h⟩
  · intro bid st dst next inside actual
    obtain ⟨blk, edges, found, hs, ordered⟩ := checkBlock_edges blocks ranks bid (atBlock bid inside)
    obtain ⟨v, h, path⟩ := visit_routes blocks bid st blk edges found hs
    have eq := Option.some.inj (h.symm.trans actual)
    subst v
    exact ordered dst path

/-- Checked fuel suffices for the real executor, with no dynamic ranking
hypothesis or assumed loop bound. This certifies termination, not typing. -/
public theorem check_sound {f : Func} {ranks : Array Nat} {budget : Nat}
    (checked : check f ranks = some budget) (funcs : Array Func)
    (fid : FuncId) (found : funcs[fid]? = some f) (args : List Value) (mem : ByteArray)
    (fuel : Nat) (ample : budget ≤ fuel) : execFunc funcs fid fuel args mem ≠ .timeout := by
  unfold check at checked
  split at checked
  · next h =>
    cases checked
    exact (ranked f.blocks ranks h.2.2).execFunc funcs fid found args mem h.2.1 fuel ample
  · contradiction

/-- Inference is sound independently of how well the proposal algorithm
finds rankings. The checker is the only source of the termination guarantee. -/
public theorem infer_sound {f : Func} {budget : Nat}
    (inferred : infer f = some budget) (funcs : Array Func)
    (fid : FuncId) (found : funcs[fid]? = some f) (args : List Value) (mem : ByteArray)
    (fuel : Nat) (ample : budget ≤ fuel) : execFunc funcs fid fuel args mem ≠ .timeout :=
  check_sound (show check f (propose f) = some budget from inferred) funcs fid found args mem fuel ample

/-- The inferred budget realizes every finished execution of the function,
even when its original fuel witness was larger than that budget. -/
public theorem infer_exact {f : Func} {budget : Nat}
    (inferred : infer f = some budget) (funcs : Array Func) (fid : FuncId)
    (found : funcs[fid]? = some f) (args : List Value) (mem : ByteArray)
    (res : Res) (finished : res ≠ .timeout) :
    execFunc funcs fid budget args mem = res ↔ ∃ fuel, execFunc funcs fid fuel args mem = res := by
  constructor
  · intro ran
    exact ⟨budget, ran⟩
  · rintro ⟨fuel, ran⟩
    have bounded := infer_sound inferred funcs fid found args mem budget (Nat.le_refl _)
    have left := SmirFuel.execFunc_of_le funcs fid args mem (Nat.le_max_left budget fuel) rfl bounded
    have right := SmirFuel.execFunc_of_le funcs fid args mem (Nat.le_max_right budget fuel) ran finished
    exact left.symm.trans right

/-- For an accepted Wasm function and an inferred acyclic budget, one fixed
SMIR run suffices for both directions of interpreter equivalence. -/
public theorem transModule_equiv_at_budget (bounds : List Nat) (m : Wasm.Module) (out : Module)
    (fid : FuncId) (wf : Wasm.Func) (f : Func) (args : List Value)
    (mi : Wasm.ModuleInst) (ws : Wasm.St) (res : Res) (budget : Nat)
    (translated : FromWasm.transModule bounds m = some out)
    (lookup : m.funcs[fid]? = some wf) (found : out.funcs[fid]? = some f)
    (empty : ws.stack = []) (inferred : infer f = some budget) :
    execFunc out.funcs fid budget args ws.mem = res ↔
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ws⟩ exit ∧ Reachability.ResultMatches exit res := by
  have bounded := infer_sound inferred out.funcs fid found args ws.mem budget (Nat.le_refl _)
  by_cases finished : res = .timeout
  · subst res
    constructor
    · exact fun h => (bounded h).elim
    · rintro ⟨_, _, h⟩
      cases h
  · exact (infer_exact inferred out.funcs fid found args ws.mem res finished).trans
      (CompilerSites.transModule_equiv bounds m out fid wf args mi ws res translated lookup empty finished)

end Revold.Theorems.AcyclicFuel
