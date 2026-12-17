module

public import Revold.Theorems.AcyclicFuel

set_option autoImplicit false

namespace Revold.Theorems.ModuleFuel

open Smir

/-- A node in the combined graph of basic blocks and call entries. -/
public abbrev Node := FuncId × BlockId

public def entryNode (funcs : Array Func) (fid : FuncId) : Option Node :=
  funcs[fid]?.map fun f => (fid, f.entry)

/-- The graph overapproximates indirect dispatch: even entries with an
incompatible signature are considered dependencies. A missing callee does
not run any blocks. Caller continuations are always checked. -/
public def dependencies (funcs : Array Func) (fid : FuncId) : Terminator → List Node
  | .call callee _ _ cont _ => (fid, cont) :: (entryNode funcs callee).toList
  | .callIndirect _ table _ _ _ cont _ =>
    (fid, cont) :: table.toList.filterMap (fun slot => slot.bind (entryNode funcs))
  | term => ((AcyclicFuel.successors term).getD []).map fun bid => (fid, bid)

public def blockAt (funcs : Array Func) (node : Node) : Option Block :=
  funcs[node.1]?.bind fun f => f.blocks[node.2]?

public def rankAt (ranks : Array (Array Nat)) (node : Node) : Nat :=
  ((ranks[node.1]?.bind fun row => row[node.2]?).getD 0)

public def checkBlock (funcs : Array Func) (ranks : Array (Array Nat))
    (node : Node) (blk : Block) : Bool :=
  (dependencies funcs node.1 blk.term).all fun dst =>
    (blockAt funcs dst).isSome && decide (rankAt ranks dst < rankAt ranks node)

/-- Check a module-wide reverse topological rank. The return value bounds
SMIR recursion depth, not the total number of blocks executed across calls. -/
@[expose] public def check (funcs : Array Func) (ranks : Array (Array Nat))
    (fid : FuncId) : Option Nat := do
  let root ← entryNode funcs fid
  if (blockAt funcs root).isSome &&
      (List.range funcs.size).all (fun i =>
        match funcs[i]? with
        | none => false
        | some f => (List.range f.blocks.size).all fun j =>
          match f.blocks[j]? with
          | none => false
          | some blk => checkBlock funcs ranks (i, j) blk) then
    some (2 * (rankAt ranks root + 1))
  else none

/-- Propose ranks by propagating dependency depths. The checker, not this
heuristic, establishes the bound. -/
public def propose (funcs : Array Func) : Array (Array Nat) :=
  let count := funcs.foldl (fun total f => total + f.blocks.size) 0
  (List.range count).foldl (fun ranks _ =>
    funcs.mapIdx fun fid f => f.blocks.map fun blk =>
      (dependencies funcs fid blk.term).foldl (fun best dst => max best (rankAt ranks dst + 1)) 0)
    (funcs.map fun f => Array.replicate f.blocks.size 0)

@[expose] public def infer (funcs : Array Func) (fid : FuncId) : Option Nat :=
  check funcs (propose funcs) fid

private theorem resolve_slot {funcs : Array Func} {sig : FuncType} {table : Array (Option FuncId)}
    {slot callee : Nat} (resolved : resolveIndirect funcs sig table slot = .ok callee) :
    some callee ∈ table.toList := by
  unfold resolveIndirect at resolved
  cases h : table[slot]? with
  | none => simp [h] at resolved
  | some target =>
    cases target with
    | none => simp [h] at resolved
    | some fid =>
      rw [h] at resolved
      dsimp only at resolved
      cases hf : funcs[fid]? with
      | none => simp [hf] at resolved
      | some fn =>
        rw [hf] at resolved
        dsimp only at resolved
        split at resolved
        · cases resolved
          obtain ⟨inside, eq⟩ := Array.getElem_of_getElem? h
          exact eq ▸ Array.getElem_mem_toList (xs := table) (i := slot) (h := inside)
        · contradiction

private theorem call_noTimeout (blocks : Array Block) (funcs : Array Func) (caller : St)
    (fid : FuncId) (args dsts : List ValId) (cont : BlockId) (contArgs : List ValId)
    (run : Array Block → BlockId → St → Res)
    (body : ∀ callee, funcs[fid]? = some callee → ∀ st, run callee.blocks callee.entry st ≠ .timeout)
    (resume : ∀ st, run blocks cont st ≠ .timeout) :
    execCall blocks funcs caller fid args dsts cont contArgs run ≠ .timeout := by
  unfold execCall
  cases hf : funcs[fid]? with
  | none => simp
  | some callee =>
    cases ha : callArgs caller args with
    | none => simp
    | some vals =>
      dsimp only
      split
      · cases hr : run callee.blocks callee.entry (mkFrame callee vals caller.mem) with
        | timeout => exact (body callee hf _ hr).elim
        | ret results mem =>
          dsimp only
          split
          · cases bindDsts {caller with mem := mem} dsts results with
            | none => simp
            | some bound =>
              dsimp only
              cases bindParams blocks cont contArgs bound with
              | none => simp
              | some next => exact resume next
          · simp
        | trap | ok => simp
      · simp

private theorem switch_mem (targets : Array BlockId) (fallback : BlockId) (slot : Nat) :
    targets[slot]?.getD fallback ∈ fallback :: targets.toList := by
  cases h : targets[slot]? with
  | none => exact List.mem_cons_self
  | some dst =>
    obtain ⟨inside, eq⟩ := Array.getElem_of_getElem? h
    exact List.mem_cons_of_mem _ (eq ▸ Array.getElem_mem_toList (xs := targets) (i := slot) (h := inside))

private theorem term_noTimeout (funcs : Array Func) (fid : FuncId) (f : Func)
    (term : Terminator) (st : St) (fuel : Nat) (found : funcs[fid]? = some f)
    (next : ∀ id dst g, (id, dst) ∈ dependencies funcs fid term → funcs[id]? = some g →
      ∀ s, execBlock g.blocks funcs fuel dst s ≠ .timeout) :
    execTerm f.blocks funcs (fuel + 1) term st ≠ .timeout := by
  have jump (dst : BlockId) (args : List ValId) (edge : (fid, dst) ∈ dependencies funcs fid term) :
      (match bindParams f.blocks dst args st with
      | none => Res.trap .unreachable
      | some s => execBlock f.blocks funcs fuel dst s) ≠ .timeout := by
    cases bindParams f.blocks dst args st with
    | none => simp
    | some s => exact next fid dst f edge found s
  have call (callee : FuncId) (args dsts : List ValId) (cont : BlockId) (contArgs : List ValId)
      (retEdge : (fid, cont) ∈ dependencies funcs fid term)
      (callEdge : ∀ g, funcs[callee]? = some g → (callee, g.entry) ∈ dependencies funcs fid term) :
      execCall f.blocks funcs st callee args dsts cont contArgs
        (fun bs dst s => execBlock bs funcs fuel dst s) ≠ .timeout :=
    call_noTimeout _ _ _ _ _ _ _ _ _ (fun g h => next callee g.entry g (callEdge g h) h)
      (next fid cont f retEdge found)
  unfold execTerm
  cases term <;> dsimp only
  case jmp dst args => exact jump dst args (by simp [dependencies, AcyclicFuel.successors])
  case ret => simp
  case brIf cond yes ya no na =>
    cases st.env[cond]? with
    | none => simp
    | some v =>
      cases v with
      | i32 c =>
        dsimp only
        split
        · exact jump yes ya (by simp [dependencies, AcyclicFuel.successors])
        · exact jump no na (by simp [dependencies, AcyclicFuel.successors])
      | _ => simp
  case switch sel targets fallback args =>
    cases st.env[sel]? with
    | none => simp
    | some v =>
      cases v with
      | i32 c =>
        dsimp only
        exact jump (targets[c.toNat]?.getD fallback) args (by
          change (fid, targets[c.toNat]?.getD fallback) ∈ (fallback :: targets.toList).map (fun bid => (fid, bid))
          exact List.mem_map_of_mem (switch_mem targets fallback c.toNat))
      | _ => simp
  case call callee args dsts cont contArgs =>
    apply call callee args dsts cont contArgs List.mem_cons_self
    intro g hg
    simp [dependencies, entryNode, hg]
  case callIndirect sig table selector args dsts cont contArgs =>
    cases st.env[selector]? with
    | none => simp
    | some v =>
      cases v with
      | i32 slot =>
        dsimp only
        cases h : resolveIndirect funcs sig table slot.toNat with
        | error t => simp
        | ok callee =>
          apply call callee args dsts cont contArgs List.mem_cons_self
          intro g hg
          apply List.mem_cons_of_mem
          apply List.mem_filterMap.mpr
          exact ⟨some callee, resolve_slot h, by simp [entryNode, hg]⟩
      | _ => simp

private theorem graph_noTimeout (funcs : Array Func) (ranks : Array (Array Nat))
    (valid : ∀ i f j blk, funcs[i]? = some f → f.blocks[j]? = some blk →
      checkBlock funcs ranks (i, j) blk = true)
    (depth : Nat) (fid : FuncId) (f : Func) (bid : BlockId) (st : St)
    (found : funcs[fid]? = some f) (budget : rankAt ranks (fid, bid) < depth) :
    execBlock f.blocks funcs (2 * depth) bid st ≠ .timeout := by
  induction depth generalizing fid f bid st with
  | zero => omega
  | succ depth ih =>
    rw [Nat.mul_succ]
    cases h : f.blocks[bid]? with
    | none => unfold execBlock; rw [h]; simp
    | some blk =>
      rw [Cfg.execBlock_unfold _ _ _ _ _ h (2 * depth + 1)]
      cases StraightLine.execFrom st blk.body.toList with
      | error t => simp
      | ok s =>
        apply term_noTimeout funcs fid f blk.term s (2 * depth) found
        intro id dst g edge hg next
        have order := List.all_eq_true.mp (valid fid f bid blk found h) (id, dst) edge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at order
        have lt := order.2
        exact ih id g dst next hg (by omega)

/-- Successful validation supplies a uniform budget for the actual SMIR
executor, including both sorts of calls and their continuations. -/
public theorem check_sound {funcs : Array Func} {ranks : Array (Array Nat)} {fid fuel : Nat}
    (checked : check funcs ranks fid = some fuel) (args : List Value) (mem : ByteArray) :
    execFunc funcs fid fuel args mem ≠ .timeout := by
  unfold check entryNode at checked
  cases hf : funcs[fid]? with
  | none => simp [hf] at checked
  | some f =>
    rw [hf] at checked
    change (if _ then some (2 * (rankAt ranks (fid, f.entry) + 1)) else none) = some fuel at checked
    split at checked
    · next h =>
      cases checked
      rw [Func.execFunc_entry _ _ _ _ _ _ hf]
      apply graph_noTimeout funcs ranks _ _ fid f f.entry _ hf (Nat.lt_succ_self _)
      intro i g j blk hg hb
      have hi := List.mem_range.mpr (Array.getElem_of_getElem? hg).1
      have hj := List.mem_range.mpr (Array.getElem_of_getElem? hb).1
      simp only [Bool.and_eq_true] at h
      have rows := List.all_eq_true.mp h.2 i hi
      simp only [hg] at rows
      simpa only [hb] using List.all_eq_true.mp rows j hj
    · contradiction

public theorem infer_sound {funcs : Array Func} {fid fuel : Nat}
    (inferred : infer funcs fid = some fuel) (args : List Value) (mem : ByteArray) :
    execFunc funcs fid fuel args mem ≠ .timeout :=
  check_sound (show check funcs (propose funcs) fid = some fuel from inferred) args mem

end Revold.Theorems.ModuleFuel
