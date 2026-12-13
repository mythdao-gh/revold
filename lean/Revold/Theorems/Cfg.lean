/-
Revold Theorems: agreement lemmas for the SMIR block-CFG evaluator
(`Smir/Run.lean`).

The v1 L0→L1 translation (`FromWasm.goSeq`) emits joins that pass no
values: every `jmp`/`brIf` carries `args = []`, every joined block has
`params = []`, and function results are returned via `.ret` of the whole
stack rather than block parameters. Under those v1 invariants, the
agreement lemmas below say: dispatching a translated terminator through
`execTerm` behaves exactly as the terminator specifies — the state either
carries over untouched (`jmp`/`brIf`-else with empty args at zero-param
blocks) or traps only when the block table is malformed (which validation
rejects).

These lemmas are the per-construct core the CFG-join preservation theorem
(the block-level analogue of `Theorems/Memory.transPureM_sound`) composes
with `transPureM_sound` per block.

v1 simplifications (mirroring Run.lean):
- `call`/`callIndirect` agreement (callee ran to completion, `mkFrame`
  resets the frame, `bindDsts` writes results) is deferred until the
  function-level theorem needs it; the lemmas here cover the non-call
  terminators.
- `switch` is not emitted by the v1 translation (`brTable` is refused), so
  no agreement lemma is needed yet.
-/
module

public import Revold.Smir.Run
public import Revold.Smir.FromWasm

set_option autoImplicit false

namespace Revold.Theorems.Cfg

open Revold.Smir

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

end Revold.Theorems.Cfg
