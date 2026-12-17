/-
Revold Theorems: function-level preservation for the straight-line
fragment.

Composes `execFunc`'s entry setup (Cfg), the block-local preservation
(Block), and the ret agreement (Cfg) into the end-to-end statement:
`execFunc` over a translated single-block function produces `.ret` of the
translated final stack whenever the L0 stack+memory semantics completes.
-/
module

public import Revold.Smir.Run
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine
public import Revold.Theorems.Memory
public import Revold.Theorems.Cfg
public import Revold.Theorems.Block

set_option autoImplicit false

namespace Revold.Theorems.Func

open Revold.Smir
open Revold.Theorems.StraightLine (execFrom corr toSmirVal transPure)
open Revold.Theorems.Memory (evalPureM corrM)
open Revold.Smir.FromWasm (T)
open Revold.Theorems.Cfg (execFunc_unfold execTerm_ret_nil corr_map)
open Revold.Theorems.Block (block_preserve)

/-- The entry environment a function call starts with: `nVals` zero
slots with the arguments written into slots `0 ..< args.length`. -/
@[expose] public def entryEnv (f : Func) (args : List Value) : Array Value :=
  (List.range args.length).foldl (fun e i => e.set! i args[i]!)
    (List.replicate f.nVals (.i32 0) |>.toArray)

/-- Writing arguments does not change the number of allocated SSA slots. -/
public theorem entryEnv_length (f : Func) (args : List Value) :
    (entryEnv f args).size = f.nVals := Cfg.entryEnv_size f args

/-- At a valid function index, `execFunc` enters the CFG with the initialized state. -/
public theorem execFunc_entry (funcs : Array Func) (fid : FuncId) (f : Func)
    (fuel : CfgFuel) (args : List Value) (mem : ByteArray)
    (hf : funcs[fid]? = some f) :
    execFunc funcs fid fuel args mem =
      execBlock f.blocks funcs fuel f.entry ⟨entryEnv f args, mem⟩ := by
  simp only [execFunc, hf, entryEnv]

/-- Function-level preservation (straight-line fragment): a function whose
body is a straight-line instruction sequence translated to a single block
with a `ret` terminator executes through `execFunc` to `.ret` of the
translated final stack, whenever the L0 stack+memory semantics completes.

This is the end-to-end composition: `execFunc`'s zero-filled entry env
(`execFunc_unfold`, `entryEnv_size`), the block-local body run
(`block_preserve` via the executor bridge), and the `ret` agreement
(`execTerm_ret_nil` + `corr_map`) tied together by the `corr` invariant.

The CFG-wide statement (multi-block, loops with bounds, calls) composes
the same lemmas per reachable block; it requires the evalSeq ↔ CFG
dispatch correspondence layer and is stated separately (see spec/smir.md's
fuel-soundness obligation). -/
public theorem func_preserve_straight
    (ins : List Wasm.Instr) (transFuel : Nat) (t t' : T)
    (f : Func) (funcs : Array Func) (fid : FuncId) (fuel : Nat)
    (args : List Value) (vs vs' : List Wasm.Value)
    (mem0 mem1 : ByteArray)
    (blk : Block)
    (hf : funcs[fid]? = some f)
    (hentry : f.entry = 0)
    (hsingle : f.blocks = #[blk])
    (hstack : ∀ id ∈ t.stack, id < t.nextVal)
    (hcorr : corrM (entryEnv f args) mem0 t.stack vs mem0)
    (htp : transPure transFuel t ins = some t')
    (htransFuel : transFuel ≥ ins.length + 1)
    (hnvals : f.nVals ≥ t.nextVal + ins.length)
    (hev : evalPureM ins mem0 vs = some (vs', mem1))
    (hcur0 : t.cur.toList = [])
    (hbody : blk.body.toList = t'.cur.toList)
    (hterm : blk.term = .ret t'.stack.reverse) :
    execFunc funcs fid (fuel+2) args mem0
      = .ret (vs'.reverse.map toSmirVal) mem1 := by
  -- entry state: zero-filled env with the same memory (unfold entryEnv so the
  -- state literal matches hdisp's form)
  rw [execFunc_unfold funcs f fid (fuel+1) args mem0 hf, hentry]
  -- single block: blocks[0]? = some blk follows from hsingle
  have hblock0 : f.blocks[0]? = some blk := by
    rw [hsingle]
    rfl
  -- block-level preservation hands us the terminator dispatch
  have hsz : (⟨entryEnv f args, mem0⟩ : St).env.size ≥ t.nextVal + ins.length := by
    unfold entryEnv
    rw [Cfg.entryEnv_size f args]
    exact hnvals
  obtain ⟨st1, hdisp, hszz, hstack', hnv, hcorr'⟩ :=
    block_preserve ins transFuel t t' ⟨entryEnv f args, mem0⟩ vs vs' mem0 mem1
      f.blocks funcs 0 blk (fuel+1)
      htransFuel hsz hstack hcorr htp hev hblock0 hcur0 hbody
  -- ret agreement closes it (the goal's state is entryEnv-unfolded; hdisp's is the
  -- entryEnv form — definitionally equal, bridged by show)
  show execBlock f.blocks funcs (fuel+1+1) 0 (⟨entryEnv f args, mem0⟩ : St) = _
  rw [hdisp, hterm]
  rw [execTerm_ret_nil f.blocks funcs t'.stack.reverse st1 fuel]
  -- the ret list: t'.stack.reverse.map lookup = vs'.reverse.map toSmirVal via corr_map on
  -- the env-correspondence component of corrM
  have hmap := corr_map t'.stack vs' st1.env hcorr'.1
  simp [List.map_reverse, hmap, Memory.memEq_of_beq _ _ hcorr'.2]

