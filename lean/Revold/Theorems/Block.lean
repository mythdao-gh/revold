/-
Revold Theorems: block-local preservation for the SMIR block CFG.

Composes the straight-line memory-fragment theorem
(`Theorems/Memory.transPureM_sound`) with the CFG executor agreement
lemmas (`Theorems/Cfg`): executing one *translated* block — body plus
terminator — preserves the `corrM` correspondence and the env/size
invariants.

The key identity making composition possible: a translated block starts
fresh (`t.cur = []`), so the emitted instruction list IS the block body
(`blk.body.toList = t'.cur.toList`), and `execBlock`'s body run (via the
executor bridge) is exactly `execFrom` over that list. The terminator
agreement lemmas then dispatch it.

The terminator cases (`jmp`/`brIf`/`ret` with v1 empty-arg joins) are
composed at the function level: this theorem stops at
`execTerm ... blk.term st1`, handing the *residual terminator* and the
preservation package to the caller — the CFG-wide induction continues
from there.
-/
module

public import Revold.Smir.Run
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine
public import Revold.Theorems.Memory
public import Revold.Theorems.Cfg

set_option autoImplicit false

namespace Revold.Theorems.Block

open Revold.Smir
open Revold.Theorems.StraightLine (execFrom transPure)
open Revold.Smir.FromWasm
open Revold.Theorems.Cfg (execBlock_unfold)

/-- Block-local preservation: whenever the L0 stack+memory semantics of a
translated block's instruction sequence completes (`evalPureM`), executing
that block through the CFG evaluator reaches the terminator dispatch on a
state that preserves everything:

- the block body is executed exactly once (`execBlock = execTerm fuel term st1`)
- the environment size never grows or shrinks
- every stack id stays below `nextVal`
- `nextVal` accounts for every instruction (fuel/size bookkeeping)
- `corrM`: stack ids ↔ values AND SMIR memory ≡ L0 memory

Hypotheses mirror `transPureM_sound` plus the block invariants:
`hcur0` (the block starts fresh) and `hbody` (translation assembled the
body at `bid`). -/
public theorem block_preserve :
    ∀ (ins : List Wasm.Instr) (transFuel : Nat) (t t' : T)
        (st : St) (vs vs' : List Wasm.Value) (mem0 mem1 : ByteArray)
        (blocks : Array Block) (funcs : Array Func) (bid : BlockId)
        (blk : Block) (fuel : Nat),
    transFuel ≥ ins.length + 1 →
    st.env.size ≥ t.nextVal + ins.length →
    (∀ id ∈ t.stack, id < t.nextVal) →
    Revold.Theorems.Memory.corrM st.env st.mem t.stack vs mem0 →
    transPure transFuel t ins = some t' →
    Revold.Theorems.Memory.evalPureM ins mem0 vs = some (vs', mem1) →
    blocks[bid]? = some blk →
    t.cur.toList = [] →
    blk.body.toList = t'.cur.toList →
    ∃ st1,
      execBlock blocks funcs (fuel+1) bid st
        = execTerm blocks funcs fuel blk.term st1 ∧
      st1.env.size = st.env.size ∧
      (∀ id ∈ t'.stack, id < t'.nextVal) ∧
      t'.nextVal ≥ t.nextVal + ins.length ∧
      Revold.Theorems.Memory.corrM st1.env st1.mem t'.stack vs' mem1 := by
  intro ins transFuel t t' st vs vs' mem0 mem1 blocks funcs bid blk fuel
    hfuel hsz hstack hcorrM htp hev hblock hcur0 hbody
  obtain ⟨st1, emitted, hcur, hex, hszz, hstack', hnv, hcorr'⟩ :=
    Revold.Theorems.Memory.transPureM_sound ins transFuel t st vs vs' mem0 mem1 t'
      hfuel hsz hstack hcorrM htp hev
  have hbodyIs : blk.body.toList = emitted := by
    rw [hbody, hcur, hcur0]
    simp
  rw [execBlock_unfold blocks funcs bid st blk hblock fuel, hbodyIs, hex]
  exact ⟨st1, rfl, hszz, hstack', hnv, hcorr'⟩

/-- A block whose body is empty (no instructions): execution dispatches
the terminator on the initial state, unchanged. -/
public theorem block_preserve_nil (t : T) (st : St)
    (mem0 : ByteArray) (vs : List Wasm.Value)
    (blocks : Array Block) (funcs : Array Func) (bid : BlockId)
    (blk : Block) (fuel : Nat)
    (hsz : st.env.size ≥ t.nextVal)
    (hstack : ∀ id ∈ t.stack, id < t.nextVal)
    (hcorrM : Revold.Theorems.Memory.corrM st.env st.mem t.stack vs mem0)
    (hblock : blocks[bid]? = some blk)
    (hcur0 : t.cur.toList = []) (hbody0 : blk.body.toList = []) :
    ∃ st1,
      execBlock blocks funcs (fuel+1) bid st
        = execTerm blocks funcs fuel blk.term st1 ∧
      st1.env.size = st.env.size ∧
      (∀ id ∈ t.stack, id < t.nextVal) ∧
      t.nextVal ≥ t.nextVal ∧
      Revold.Theorems.Memory.corrM st1.env st1.mem t.stack vs mem0 :=
  block_preserve [] (t.nextVal + 1) t t st vs vs mem0 mem0
    blocks funcs bid blk fuel
    (by simp) hsz hstack hcorrM rfl rfl hblock hcur0 (by rw [hcur0]; exact hbody0)

end Revold.Theorems.Block
