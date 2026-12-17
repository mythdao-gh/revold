module

public import Revold.Theorems.TargetFuel

set_option autoImplicit false

namespace Revold.Theorems.AcyclicFuel

open Revold.Smir
open TargetFuel (Visit visit jump Ranked)

/-- The outgoing destinations of a call-free terminator. All switch entries,
including the default, are checked whether or not they can be selected. -/
public def successors : Terminator → Option (List BlockId)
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

end Revold.Theorems.AcyclicFuel
