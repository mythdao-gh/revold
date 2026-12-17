module

public import Revold.Theorems.Func
public import Revold.Wasm.Exec

set_option autoImplicit false

namespace Revold.Theorems.Reachability

open Revold.Smir
open Revold.Theorems.StraightLine (execFrom toSmirVal)
open Revold.Theorems.Memory (corrM)
open Revold.Theorems.Cfg (execBlock_unfold execBlock_zero_timeout execTerm_zero_timeout
  execTerm_jmp_nil execTerm_brIf_nil execTerm_ret_nil corr_map)

/-- An L0 resumption point. `code` is the remaining structured computation,
including any enclosing context needed to resolve pending branches. -/
public structure SourcePoint where
  code : List Wasm.Instr
  state : Wasm.St

/-- Static correspondence at a block entry: which residual L0 code and
which top-first stack slots are represented at this program point. -/
public abbrev PointMap := BlockId → List Wasm.Instr → List ValId → Prop

/-- Dynamic correspondence at entry to a block. Explicit bounds prevent a
missing source operand from matching through the default-valued lookup. -/
public def Corresponds (points : PointMap) (bid : BlockId)
    (src : SourcePoint) (st : St) : Prop :=
  ∃ ids, points bid src.code ids ∧ (∀ id ∈ ids, id < st.env.size) ∧
    corrM st.env st.mem ids src.state.stack src.state.mem

/-- Observable L0 exits. A branch to an enclosing label and fuel exhaustion
are not function exits. A returned state includes the final memory. -/
public inductive Exit where
  | returned (state : Wasm.St)
  | trapped (trap : Wasm.Trap)

/-- L0 realizes an exit at the given fuel. Normal fallthrough and
explicit return both count as successful function exits. -/
@[expose] public def ReachesAt (mi : Wasm.ModuleInst) (src : SourcePoint) (out : Exit)
    (fuel : Nat) : Prop :=
  match out with
  | .returned ws => Wasm.evalSeq fuel src.code mi src.state = .ok ws ∨
                     Wasm.evalSeq fuel src.code mi src.state = .ret ws
  | .trapped t => Wasm.evalSeq fuel src.code mi src.state = .trap t

/-- An exit realized at some source fuel. -/
@[expose] public def Reaches (mi : Wasm.ModuleInst) (src : SourcePoint) (out : Exit) : Prop :=
  ∃ fuel, ReachesAt mi src out fuel

public theorem reaches_trap {mi : Wasm.ModuleInst} {src : SourcePoint} {t : Wasm.Trap}
    (fuel : Nat) (h : Wasm.evalSeq fuel src.code mi src.state = .trap t) :
    Reaches mi src (.trapped t) := ⟨fuel, h⟩

public theorem reaches_ok {mi : Wasm.ModuleInst} {src : SourcePoint} {ws : Wasm.St}
    (fuel : Nat) (h : Wasm.evalSeq fuel src.code mi src.state = .ok ws) :
    Reaches mi src (.returned ws) := ⟨fuel, Or.inl h⟩

public theorem reaches_ret {mi : Wasm.ModuleInst} {src : SourcePoint} {ws : Wasm.St}
    (fuel : Nat) (h : Wasm.evalSeq fuel src.code mi src.state = .ret ws) :
    Reaches mi src (.returned ws) := ⟨fuel, Or.inr h⟩

/-- Only identical trap kinds are related. -/
public inductive TrapMatches : Wasm.Trap → Trap → Prop where
  | divByZero : TrapMatches .divByZero .divByZero
  | intOverflow : TrapMatches .intOverflow .intOverflow
  | outOfBounds : TrapMatches .outOfBounds .outOfBounds
  | undefinedElem : TrapMatches .undefinedElem .undefinedElem
  | indirectCallTypeMismatch : TrapMatches .indirectCallTypeMismatch .indirectCallTypeMismatch
  | unreachable : TrapMatches .unreachable .unreachable

/-- SMIR return order is bottom-first; the Wasm operand stack is top-first. -/
public inductive ResultMatches : Exit → Res → Prop where
  | returned (ws : Wasm.St) : ResultMatches (.returned ws)
      (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | trapped {wt : Wasm.Trap} {mt : Trap} : TrapMatches wt mt →
      ResultMatches (.trapped wt) (.trap mt)

/-- A local continuation obligation: replay any eventual exit of the
successor at the current L0 resumption point. This mentions no SMIR
recursive execution or fuel bound. -/
public def Replays (mi : Wasm.ModuleInst) (before after : SourcePoint) : Prop :=
  ∀ out, Reaches mi after out → Reaches mi before out

/-- The simplest entry edge: an empty structured block replays its suffix
without changing the Wasm state. The source fuel can grow by one. -/
public theorem replays_empty_block (mi : Wasm.ModuleInst) (rest : List Wasm.Instr)
    (ws : Wasm.St) : Replays mi ⟨.block #[] :: rest, ws⟩ ⟨rest, ws⟩ := by
  intro out h
  obtain ⟨fuel, h⟩ := h
  refine ⟨fuel + 1, ?_⟩
  cases out <;> simpa only [ReachesAt, Wasm.evalSeq_empty_block] using h

/-- What the translation must establish after a successful block body.
The successor is related at entry on the selected edge only. Both branch
targets must have zero parameters, as required by the current evaluator
lemmas. No rule assumes calls, switches, or value-carrying edges. -/
public inductive Transfer (mi : Wasm.ModuleInst) (points : PointMap)
    (blocks : Array Block) (src : SourcePoint) (st : St) : Terminator → Prop where
  | jmp {dst : BlockId} (target : Block) (next : SourcePoint) :
      blocks[dst]? = some target → target.params = [] →
      Corresponds points dst next st → Replays mi src next →
      Transfer mi points blocks src st (.jmp dst [])
  | branch {cond : ValId} {yes no : BlockId} (c : UInt32)
      (yesBlock noBlock : Block) (next : SourcePoint) :
      blocks[yes]? = some yesBlock → blocks[no]? = some noBlock →
      yesBlock.params = [] → noBlock.params = [] → st.env[cond]? = some (.i32 c) →
      Corresponds points (if c != 0 then yes else no) next st → Replays mi src next →
      Transfer mi points blocks src st (.brIf cond yes [] no [])
  | ret (ids : List ValId) (ws : Wasm.St) :
      corrM st.env st.mem ids ws.stack ws.mem → Reaches mi src (.returned ws) →
      Transfer mi points blocks src st (.ret ids.reverse)

/-- Local proof obligations for this CFG. In the trap case the proof must
explain the actual trap in L0; malformed edges are not silently matched
with an arbitrary source trap. These duties still need to be discharged
for the output of `FromWasm.transFunc`. -/
public structure BackwardSimulation (mi : Wasm.ModuleInst) (points : PointMap)
    (blocks : Array Block) : Prop where
  blockExists : ∀ bid src st, Corresponds points bid src st →
    ∃ blk, blocks[bid]? = some blk
  bodyOk : ∀ bid src st blk st', Corresponds points bid src st →
    blocks[bid]? = some blk → execFrom st blk.body.toList = .ok st' →
    Transfer mi points blocks src st' blk.term
  bodyTrap : ∀ bid src st blk mt, Corresponds points bid src st →
    blocks[bid]? = some blk → execFrom st blk.body.toList = .error mt →
    ∃ wt, TrapMatches wt mt ∧ Reaches mi src (.trapped wt)

/-- Backward reachability for any CFG satisfying the local obligations.
Induction is on actual SMIR fuel, not block ids, so it also permits
repeated visits. Each successful visit spends one unit entering the
block and one dispatching its terminator. No static fuel bound is used. -/
public theorem execBlock_complete (mi : Wasm.ModuleInst) (points : PointMap)
    (blocks : Array Block) (funcs : Array Func)
    (sim : BackwardSimulation mi points blocks) (fuel : Nat)
    (bid : BlockId) (src : SourcePoint) (st : St) (res : Res)
    (related : Corresponds points bid src st)
    (ran : execBlock blocks funcs fuel bid st = res) (finished : res ≠ .timeout) :
    ∃ out, Reaches mi src out ∧ ResultMatches out res := by
  induction fuel using Nat.strongRecOn generalizing bid src st with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      rw [execBlock_zero_timeout] at ran
      exact (finished ran.symm).elim
    | succ fuel =>
      obtain ⟨blk, hblk⟩ := sim.blockExists bid src st related
      rw [execBlock_unfold blocks funcs bid st blk hblk fuel] at ran
      cases body : execFrom st blk.body.toList with
      | error mt =>
        obtain ⟨wt, hmatch, reaches⟩ := sim.bodyTrap bid src st blk mt related hblk body
        rw [body] at ran
        change Res.trap mt = res at ran
        exact ⟨.trapped wt, reaches, ran ▸ ResultMatches.trapped hmatch⟩
      | ok st' =>
        rw [body] at ran
        change execTerm blocks funcs fuel blk.term st' = res at ran
        cases fuel with
        | zero =>
          rw [execTerm_zero_timeout] at ran
          exact (finished ran.symm).elim
        | succ fuel =>
          have transfer := sim.bodyOk bid src st blk st' related hblk body
          generalize hterm : blk.term = term at ran transfer
          cases transfer with
          | jmp target next ht hp hnext replay =>
            rw [execTerm_jmp_nil blocks funcs _ st' target ht hp fuel] at ran
            obtain ⟨out, reaches, hmatch⟩ := ih fuel (by omega) _ next st' hnext ran
            exact ⟨out, replay out reaches, hmatch⟩
          | branch c yesBlock noBlock next hy hn hpy hpn hc hnext replay =>
            rw [execTerm_brIf_nil blocks funcs _ _ _ st' c yesBlock noBlock
              hy hn hpy hpn hc fuel] at ran
            obtain ⟨out, reaches, hmatch⟩ := ih fuel (by omega) _ next st' hnext ran
            exact ⟨out, replay out reaches, hmatch⟩
          | ret ids ws hcorr reaches =>
            rw [execTerm_ret_nil blocks funcs ids.reverse st' fuel, List.map_reverse,
              corr_map ids ws.stack st'.env hcorr.1, ← List.map_reverse,
              Memory.memEq_of_beq _ _ hcorr.2] at ran
            exact ⟨.returned ws, reaches, ran ▸ ResultMatches.returned ws⟩

/-- Function-entry form of backward reachability. The caller supplies the
entry correspondence (including argument/stack layout). -/
public theorem execFunc_complete (mi : Wasm.ModuleInst) (points : PointMap)
    (funcs : Array Func) (fid : FuncId) (f : Func) (fuel : Nat)
    (args : List Value) (mem : ByteArray) (src : SourcePoint) (res : Res)
    (hf : funcs[fid]? = some f) (sim : BackwardSimulation mi points f.blocks)
    (related : Corresponds points f.entry src ⟨Func.entryEnv f args, mem⟩)
    (ran : execFunc funcs fid fuel args mem = res) (finished : res ≠ .timeout) :
    ∃ out, Reaches mi src out ∧ ResultMatches out res := by
  rw [Func.execFunc_entry funcs fid f fuel args mem hf] at ran
  exact execBlock_complete mi points f.blocks funcs sim fuel f.entry src _ res
    related ran finished

section EmptyBlock

private def emptyBlockPoints : PointMap := fun bid code ids =>
  ids = [] ∧ ((bid = 0 ∧ code = [.block #[]]) ∨ (bid = 1 ∧ code = []))

private def emptyBlockCfg : Array Block :=
  #[⟨[], #[], .jmp 1 []⟩, ⟨[], #[], .ret []⟩]

private theorem emptyBlockSimulation (mi : Wasm.ModuleInst) :
    BackwardSimulation mi emptyBlockPoints emptyBlockCfg := by
  have hentry : emptyBlockCfg[0]? = some ⟨[], #[], .jmp 1 []⟩ := rfl
  have hjoin : emptyBlockCfg[1]? = some ⟨[], #[], .ret []⟩ := rfl
  constructor
  · intro bid src st h
    obtain ⟨ids, ⟨_, h0 | h1⟩, _, _⟩ := h
    · obtain ⟨rfl, _⟩ := h0
      exact ⟨_, hentry⟩
    · obtain ⟨rfl, _⟩ := h1
      exact ⟨_, hjoin⟩
  · intro bid src st blk st' h hblk hbody
    obtain ⟨ids, ⟨rfl, h0 | h1⟩, _, hstate⟩ := h
    · obtain ⟨rfl, hcode⟩ := h0
      rw [hentry] at hblk
      cases hblk
      simp only [execFrom, Except.ok.injEq] at hbody
      subst st'
      refine .jmp _ ⟨[], src.state⟩ hjoin rfl ?_ ?_
      · exact ⟨[], ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, by simp, hstate⟩
      · cases src with
        | mk code ws =>
          change code = _ at hcode
          subst code
          exact replays_empty_block mi [] ws
    · obtain ⟨rfl, hcode⟩ := h1
      rw [hjoin] at hblk
      cases hblk
      simp only [execFrom, Except.ok.injEq] at hbody
      subst st'
      exact .ret [] src.state hstate ⟨0, Or.inl (hcode ▸ Wasm.evalSeq_nil 0 mi src.state)⟩
  · intro bid src st blk mt h hblk hbody
    obtain ⟨ids, ⟨_, h0 | h1⟩, _, _⟩ := h
    · obtain ⟨rfl, _⟩ := h0
      rw [hentry] at hblk
      cases hblk
      simp [execFrom] at hbody
    · obtain ⟨rfl, _⟩ := h1
      rw [hjoin] at hblk
      cases hblk
      simp [execFrom] at hbody

/-- Concrete compiler case: a parameterless function containing just an
empty Wasm block satisfies backward completeness without an assumed
simulation. Its translated run crosses the forward join before returning. -/
public theorem transFunc_empty_block_complete (mi : Wasm.ModuleInst)
    (bounds : List Nat) (typeIdx fuel : Nat) (ws : Wasm.St)
    (f : Func) (res : Res) (hstack : ws.stack = [])
    (translated : Smir.FromWasm.transFunc bounds ⟨[], []⟩ ⟨typeIdx, #[.block #[]]⟩ = some f)
    (ran : execFunc #[f] 0 fuel [] ws.mem = res) (finished : res ≠ .timeout) :
    ∃ out, Reaches mi ⟨[.block #[]], ws⟩ out ∧ ResultMatches out res := by
  rw [Smir.FromWasm.transFunc_empty_block] at translated
  cases translated
  refine execFunc_complete mi emptyBlockPoints _ 0 _ fuel [] ws.mem _ res rfl
    (emptyBlockSimulation mi) ?_ ran finished
  refine ⟨[], ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, by simp, ?_⟩
  rw [hstack]
  constructor
  · exact ⟨rfl, by simp⟩
  · change (ws.mem.data == ws.mem.data) = true
    exact beq_self_eq_true _

/-- The concrete compiler case actually returns at fuel 4: two block
entries and two terminator dispatches. Thus the completeness example
does not rely on a non-timeout hypothesis that never holds. -/
public theorem transFunc_empty_block_runs (bounds : List Nat) (typeIdx : Nat)
    (f : Func) (mem : ByteArray)
    (translated : Smir.FromWasm.transFunc bounds ⟨[], []⟩ ⟨typeIdx, #[.block #[]]⟩ = some f) :
    execFunc #[f] 0 4 [] mem = .ret [] mem := by
  rw [Smir.FromWasm.transFunc_empty_block] at translated
  cases translated
  rw [Func.execFunc_entry _ 0 _ 4 [] mem rfl]
  exact Cfg.chain_two emptyBlockCfg _ 0 1 _ _ _ 0 _ _ [] rfl rfl rfl rfl rfl rfl rfl

end EmptyBlock

end Revold.Theorems.Reachability
