module

public import Revold.Theorems.Linear
public import Revold.Theorems.WasmRank

set_option autoImplicit false

namespace Revold.Theorems.ControlCfg

open Revold.Smir (Block BlockId Func Instr Res St Terminator ValId)
open Revold.Smir.FromWasm (T goInstr)
open Revold.Theorems.Linear (StackAt StepMatches goInstr_agrees)
open Revold.Theorems.Reachability (Exit Reaches ResultMatches TrapMatches)
open Revold.Theorems.StraightLine (execFrom toSmirVal)

/-- The lexical context and live IDs at a source point, independent of its
runtime Wasm state. A loop's restart code is stored in its enclosing frame. -/
public structure Site where
  code : List Wasm.Instr
  frames : List Wasm.Frame
  ids : List ValId

public abbrev Sites := BlockId → Option Site

@[expose] public def Related (cap : Nat) (p : Site) (ws : Wasm.St) (st : St) : Prop :=
  st.env.size = cap ∧ st.mem = ws.mem ∧ StackAt st.env p.ids ws.stack

@[expose] public def Replay (mi : Wasm.ModuleInst) (p q : Site)
    (ws next : Wasm.St) : Prop :=
  ∀ out, Wasm.Resumes mi q.code q.frames next out → Wasm.Resumes mi p.code p.frames ws out

/-- A straight-line block body can cross an opening `block` label without
emitting a runtime instruction; any other progress consumes one emitted op. -/
public inductive Body (cap : Nat) : Site → List Instr → Site → Prop where
  | done (p : Site) : Body cap p [] p
  | enterBlock {body : Array Wasm.Instr} {rest : List Wasm.Instr}
      {frames : List Wasm.Frame} {ids : List ValId} {emitted : List Instr} {last : Site} :
      Body cap ⟨body.toList, ⟨rest, rest⟩ :: frames, ids⟩ emitted last →
      Body cap ⟨.block body :: rest, frames, ids⟩ emitted last
  | emit {i : Wasm.Instr} {rest : List Wasm.Instr} {frames : List Wasm.Frame}
      {ids : List ValId} {dst : Nat} {t : T} {op : Instr} {tail : List Instr} {last : Site} :
      i.linear = true → dst < cap → (∀ id ∈ ids, id < dst) →
      goInstr { stack := ids, nextVal := dst } i = some t → t.cur = #[op] →
      Body cap ⟨rest, frames, t.stack⟩ tail last →
      Body cap ⟨i :: rest, frames, ids⟩ (op :: tail) last

/-- Extend a partially emitted block when the compiler consumes more
source instructions in the same target block. -/
public theorem Body.append {cap : Nat} {p q r : Site} {xs ys : List Instr}
    (prefixBody : Body cap p xs q) (suffixBody : Body cap q ys r) :
    Body cap p (xs ++ ys) r := by
  induction prefixBody with
  | done => exact suffixBody
  | enterBlock _ ih => exact .enterBlock (ih suffixBody)
  | emit lin room fresh emitted hop _ ih => exact .emit lin room fresh emitted hop (ih suffixBody)

/-- A body certified at an intermediate allocation counter also fits in
the final function's environment. -/
public theorem Body.moreRoom {cap total : Nat} {p q : Site} {xs : List Instr}
    (body : Body cap p xs q) (room : cap ≤ total) : Body total p xs q := by
  induction body with
  | done => exact .done _
  | enterBlock _ ih => exact .enterBlock ih
  | emit lin space fresh emitted hop _ ih =>
    exact .emit lin (Nat.lt_of_lt_of_le space room) fresh emitted hop ih

private inductive BodyResult (mi : Wasm.ModuleInst) (cap : Nat) (p q : Site)
    (ws : Wasm.St) : Except Smir.Trap St → Prop where
  | ok {st : St} (next : Wasm.St) : Related cap q next st → Replay mi p q ws next →
      BodyResult mi cap p q ws (.ok st)
  | error {mt : Smir.Trap} (wt : Wasm.Trap) : TrapMatches wt mt →
      Wasm.Resumes mi p.code p.frames ws (.trap wt) → BodyResult mi cap p q ws (.error mt)

private theorem Body.run {cap : Nat} {p q : Site} {ops : List Instr}
    (b : Body cap p ops q) (mi : Wasm.ModuleInst) (ws : Wasm.St) (st : St)
    (related : Related cap p ws st) : BodyResult mi cap p q ws (execFrom st ops) := by
  induction b generalizing ws st with
  | done p => exact .ok ws related (fun _ h => h)
  | enterBlock _ ih =>
    have step := ih ws st related
    generalize execFrom st _ = ran at step ⊢
    cases step with
    | ok next h r => exact .ok next h (fun out h => (r out h).enterBlock)
    | error wt h r => exact .error wt h r.enterBlock
  | @emit i rest frames ids dst t op tail last linear room fresh emitted hop _ ih =>
    obtain ⟨size, mem, stack⟩ := related
    obtain ⟨j, hj, _, _, agree⟩ := goInstr_agrees i _ t ws st emitted stack mem (size ▸ room) fresh
    have eqOp : j = op := Array.push_inj_right.mp (hj.symm.trans hop)
    subst j
    generalize hw : Wasm.stepLinear ws i = w at agree
    generalize hm : Smir.stepInstr st op = m at agree
    rw [execFrom, hm]
    cases agree with
    | error trap => exact .error _ trap (Wasm.Resumes.linearTrap linear hw)
    | @ok next st' hsize hmem hstack =>
      have step := ih next st' ⟨hsize.trans size, hmem, hstack⟩
      change BodyResult mi cap ⟨i :: rest, frames, ids⟩ last ws (execFrom st' tail)
      generalize execFrom st' tail = ran at step ⊢
      cases step with
      | ok final r replay =>
        exact .ok final r (fun out h => Wasm.Resumes.linearStep linear hw (replay out h))
      | error wt trap replay => exact .error wt trap (Wasm.Resumes.linearStep linear hw replay)

/-- A table edge either exits a label or restarts its enclosing loop. -/
public inductive TableDest (frames : List Wasm.Frame) (n : Nat) (ids : List ValId) : Site → Prop where
  | direct {code : List Wasm.Instr} {ks : List Wasm.Frame} :
      Wasm.branchFrame n frames = some (code, ks) → TableDest frames n ids ⟨code, ks, ids⟩
  | restart {body : Array Wasm.Instr} {after : List Wasm.Instr} {ks : List Wasm.Frame} :
      Wasm.branchFrame n frames = some (.loop body :: after, ks) →
      TableDest frames n ids ⟨body.toList, ⟨after, .loop body :: after⟩ :: ks, ids⟩

private theorem TableDest.replay {mi : Wasm.ModuleInst} {targets : Array Nat} {fallback : Nat}
    {frames : List Wasm.Frame} {ids : List ValId} {q : Site} {c : UInt32}
    {tl : List Wasm.Value} {ws : Wasm.St} {rest : List Wasm.Instr} {out : Wasm.Res}
    (edge : TableDest frames (targets[c.toNat]?.getD fallback) ids q)
    (stack : ws.stack = .i32 c :: tl)
    (h : Wasm.Resumes mi q.code q.frames { ws with stack := tl } out) :
    Wasm.Resumes mi (.brTable targets fallback :: rest) frames ws out := by
  cases edge with
  | direct target => exact Wasm.Resumes.tableBranch stack target h
  | restart target => exact Wasm.Resumes.tableBranch stack target h.enterLoop

private theorem TableDest.forward {mi : Wasm.ModuleInst} {targets : Array Nat} {fallback : Nat}
    {frames : List Wasm.Frame} {ids : List ValId} {q : Site} {c : UInt32}
    {tl : List Wasm.Value} {ws : Wasm.St} {rest : List Wasm.Instr} {out : Wasm.Res} {rank : Nat}
    (edge : TableDest frames (targets[c.toNat]?.getD fallback) ids q)
    (stack : ws.stack = .i32 c :: tl)
    (h : Wasm.ResumesAt mi (.brTable targets fallback :: rest) frames ws out rank) :
    ∃ r < rank, Wasm.ResumesAt mi q.code q.frames { ws with stack := tl } out r := by
  cases edge with
  | direct target => exact h.tableBranch stack target
  | restart target =>
    obtain ⟨r, lt, loop⟩ := h.tableBranch stack target
    obtain ⟨r', lt', run⟩ := loop.enterLoop
    exact ⟨r', Nat.lt_trans lt' lt, run⟩

/-- Static certificate for the end of a block. Jumps are justified by
lexical label resolution, not by a runtime simulation hypothesis. -/
public inductive Ending (sites : Sites) : Site → Terminator → Prop where
  | returnDone (ids : List ValId) : Ending sites ⟨[], [], ids⟩ (.ret ids.reverse)
  | returnExplicit (rest : List Wasm.Instr) (frames : List Wasm.Frame) (ids : List ValId) :
      Ending sites ⟨.return_ :: rest, frames, ids⟩ (.ret ids.reverse)
  | fallthrough {dst : BlockId} {frame : Wasm.Frame} {frames : List Wasm.Frame} {ids : List ValId} :
      sites dst = some ⟨frame.after, frames, ids⟩ →
      Ending sites ⟨[], frame :: frames, ids⟩ (.jmp dst [])
  | branch {dst : BlockId} {n : Nat} {rest code : List Wasm.Instr}
      {frames targetFrames : List Wasm.Frame} {ids : List ValId} :
      Wasm.branchFrame n frames = some (code, targetFrames) →
      sites dst = some ⟨code, targetFrames, ids⟩ →
      Ending sites ⟨.br n :: rest, frames, ids⟩ (.jmp dst [])
  | loop {dst : BlockId} {body : Array Wasm.Instr} {rest : List Wasm.Instr}
      {frames : List Wasm.Frame} {ids : List ValId} :
      sites dst = some ⟨body.toList, ⟨rest, .loop body :: rest⟩ :: frames, ids⟩ →
      Ending sites ⟨.loop body :: rest, frames, ids⟩ (.jmp dst [])
  | loopRestart {dst : BlockId} {n : Nat} {body : Array Wasm.Instr} {rest after : List Wasm.Instr}
      {frames targetFrames : List Wasm.Frame} {ids : List ValId} :
      Wasm.branchFrame n frames = some (.loop body :: after, targetFrames) →
      sites dst = some ⟨body.toList, ⟨after, .loop body :: after⟩ :: targetFrames, ids⟩ →
      Ending sites ⟨.br n :: rest, frames, ids⟩ (.jmp dst [])
  | table {targets : Array Nat} {fallback : Nat} {targs : Array BlockId} {tdefault : BlockId}
      {rest : List Wasm.Instr} {frames : List Wasm.Frame} {cond : ValId} {ids : List ValId} :
      (∀ (i : Nat), ∃ q, sites (targs[i]?.getD tdefault) = some q ∧
        TableDest frames (targets[i]?.getD fallback) ids q ∧ q.ids = ids) →
      Ending sites ⟨.brTable targets fallback :: rest, frames, cond :: ids⟩ (.switch cond targs tdefault [])
  | if_ {yes no : BlockId} {yesBody noBody : Array Wasm.Instr} {rest : List Wasm.Instr}
      {frames : List Wasm.Frame} {cond : ValId} {ids : List ValId} :
      sites yes = some ⟨yesBody.toList, ⟨rest, rest⟩ :: frames, ids⟩ →
      sites no = some ⟨noBody.toList, ⟨rest, rest⟩ :: frames, ids⟩ →
      Ending sites ⟨.if_ yesBody noBody :: rest, frames, cond :: ids⟩ (.brIf cond yes [] no [])

/-- For each annotated entry, the assembled block must exist with no
parameters, a certified straight-line body, and a certified terminator. -/
@[expose] public def Certified (cap : Nat) (blocks : Array Block) (sites : Sites) : Prop :=
  ∀ bid p, sites bid = some p → ∃ blk q,
    blocks[bid]? = some blk ∧ blk.params = [] ∧ Body cap p blk.body.toList q ∧
    Ending sites q blk.term

private inductive SourceMatches : Wasm.Res → Res → Prop where
  | ok (ws : Wasm.St) : SourceMatches (.ok ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | ret (ws : Wasm.St) : SourceMatches (.ret ws) (.ret (ws.stack.reverse.map toSmirVal) ws.mem)
  | trap {wt : Wasm.Trap} {mt : Smir.Trap} : TrapMatches wt mt → SourceMatches (.trap wt) (.trap mt)

private def Completes (mi : Wasm.ModuleInst) (p : Site) (ws : Wasm.St) (res : Res) : Prop :=
  ∃ out, Wasm.Resumes mi p.code p.frames ws out ∧ SourceMatches out res

private theorem Completes.replay {mi : Wasm.ModuleInst} {p q : Site} {ws next : Wasm.St}
    {res : Res} (edge : Replay mi p q ws next) (h : Completes mi q next res) :
    Completes mi p ws res := by
  obtain ⟨out, ran, agrees⟩ := h
  exact ⟨out, edge out ran, agrees⟩

private theorem ret_eq (blocks : Array Block) (funcs : Array Func) (fuel : Nat)
    (st : St) (ws : Wasm.St) (ids : List ValId) (stack : StackAt st.env ids ws.stack)
    (mem : st.mem = ws.mem) :
    Smir.execTerm blocks funcs (fuel + 1) (.ret ids.reverse) st =
      .ret (ws.stack.reverse.map toSmirVal) ws.mem := by
  rw [Cfg.execTerm_ret_nil, List.map_reverse, Cfg.corr_map _ _ _ stack.toCorr, ← List.map_reverse, mem]

private theorem Ending.run {mi : Wasm.ModuleInst} {cap : Nat} {blocks : Array Block}
    {sites : Sites} {p : Site} {term : Terminator} (ending : Ending sites p term)
    (cert : Certified cap blocks sites) (funcs : Array Func) (fuel : Nat)
    (ws : Wasm.St) (st : St) (res : Res) (related : Related cap p ws st)
    (ran : Smir.execTerm blocks funcs (fuel + 1) term st = res)
    (next : ∀ bid q nextWs, sites bid = some q → Related cap q nextWs st →
      Smir.execBlock blocks funcs fuel bid st = res → Completes mi q nextWs res) :
    Completes mi p ws res := by
  have jump : ∀ bid q, sites bid = some q → Related cap q ws st →
      Smir.execTerm blocks funcs (fuel + 1) (.jmp bid []) st = res → Completes mi q ws res := by
    intro bid q hsite hrel hrun
    obtain ⟨blk, _, hb, hp, _, _⟩ := cert bid q hsite
    rw [Cfg.execTerm_jmp_nil _ _ _ _ _ hb hp] at hrun
    exact next bid q ws hsite hrel hrun
  cases ending with
  | returnDone ids =>
    rw [ret_eq blocks funcs fuel st ws ids related.2.2 related.2.1] at ran
    exact ⟨.ok ws, ⟨0, by rw [Wasm.evalSeq_nil]; exact ⟨rfl, by intro h; cases h⟩⟩,
      ran ▸ SourceMatches.ok ws⟩
  | returnExplicit rest frames ids =>
    rw [ret_eq blocks funcs fuel st ws ids related.2.2 related.2.1] at ran
    exact ⟨.ret ws, Wasm.Resumes.explicitReturn mi frames rest ws, ran ▸ SourceMatches.ret ws⟩
  | fallthrough site =>
    exact (jump _ _ site related ran).replay (fun _ h => h.fallthrough)
  | branch target site =>
    exact (jump _ _ site related ran).replay (fun _ h => Wasm.Resumes.branch target h)
  | loop site =>
    exact (jump _ _ site related ran).replay (fun _ h => h.enterLoop)
  | loopRestart target site =>
    exact (jump _ _ site related ran).replay (fun _ h => Wasm.Resumes.branch target h.enterLoop)
  | @table targets fallback targs tdefault rest frames cond ids edges =>
    obtain ⟨capEq, mem, stack⟩ := related
    cases ws with
    | mk locals vs wm =>
      cases vs with
      | nil => cases stack
      | cons v tl =>
        cases stack with
        | cons hc ht =>
          cases v with
          | i32 c =>
            obtain ⟨q, site, edge, hids⟩ := edges c.toNat
            obtain ⟨blk, _, hb, hp, _, _⟩ := cert _ q site
            rw [Cfg.execTerm_switch_nil _ _ _ _ _ _ _ _ _ hc hb hp] at ran
            exact (next _ q ⟨locals, tl, wm⟩ site ⟨capEq, mem, hids.symm ▸ ht⟩ ran).replay
              (fun _ h => TableDest.replay edge rfl h)
          | _ =>
            simp only [Smir.execTerm, hc, toSmirVal] at ran
            refine ⟨.trap .unreachable, ⟨1, ?_⟩, ran ▸ SourceMatches.trap .unreachable⟩
            rw [Wasm.evalSeq.eq_def 1]
            exact Wasm.Finishes.trap _ _ _
  | @if_ yes no yesBody noBody rest frames cond ids hy hn =>
    obtain ⟨capacity, mem, stack⟩ := related
    cases ws with
    | mk locals vs wm =>
      cases vs with
      | nil => cases stack
      | cons v tl =>
        cases stack with
        | cons hc ht =>
          cases v with
          | i32 c =>
            have good : st.env[cond]? = some (.i32 c) := hc
            obtain ⟨yb, _, hby, hpy, _, _⟩ := cert yes _ hy
            obtain ⟨nb, _, hbn, hpn, _, _⟩ := cert no _ hn
            rw [Cfg.execTerm_brIf_nil _ _ _ _ _ _ c yb nb hby hbn hpy hpn good] at ran
            by_cases zero : c = 0
            · subst c
              have more := next no _ ⟨locals, tl, wm⟩ hn ⟨capacity, mem, ht⟩ ran
              apply Completes.replay _ more
              intro out h
              apply Wasm.Resumes.enterIf (c := 0) (tl := tl) rfl
              exact h
            · have nonzero : (c != 0) = true := bne_iff_ne.mpr zero
              rw [ite_eq_left nonzero] at ran
              have more := next yes _ ⟨locals, tl, wm⟩ hy ⟨capacity, mem, ht⟩ ran
              apply Completes.replay _ more
              intro out h
              apply Wasm.Resumes.enterIf (c := c) (tl := tl) rfl
              have hz : (c == 0) = false := beq_eq_false_iff_ne.mpr zero
              simpa only [hz, Bool.false_eq_true, ite_false] using h
          | _ =>
            simp only [Smir.execTerm, hc, toSmirVal] at ran
            refine ⟨.trap .unreachable, ⟨1, ?_⟩, ran ▸ SourceMatches.trap .unreachable⟩
            rw [Wasm.evalSeq.eq_def 1]
            exact Wasm.Finishes.trap _ _ _

private theorem exec_complete (mi : Wasm.ModuleInst) (cap : Nat) (sites : Sites)
    (blocks : Array Block) (funcs : Array Func) (cert : Certified cap blocks sites)
    (fuel : Nat) (bid : BlockId) (p : Site) (ws : Wasm.St) (st : St) (res : Res)
    (site : sites bid = some p) (related : Related cap p ws st)
    (ran : Smir.execBlock blocks funcs fuel bid st = res) (finished : res ≠ .timeout) :
    Completes mi p ws res := by
  induction fuel using Nat.strongRecOn generalizing bid p ws st with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      rw [Cfg.execBlock_zero_timeout] at ran
      exact (finished ran.symm).elim
    | succ fuel =>
      obtain ⟨blk, q, hblk, _, body, ending⟩ := cert bid p site
      have step := body.run mi ws st related
      rw [Cfg.execBlock_unfold _ _ _ _ _ hblk] at ran
      generalize execFrom st blk.body.toList = r at step ran
      cases step with
      | error wt trap replay =>
        exact ⟨.trap wt, replay, ran ▸ SourceMatches.trap trap⟩
      | @ok st' next related' replay =>
        change Smir.execTerm blocks funcs fuel blk.term st' = res at ran
        cases fuel with
        | zero =>
          rw [Cfg.execTerm_zero_timeout] at ran
          exact (finished ran.symm).elim
        | succ fuel =>
          apply Completes.replay replay
          exact ending.run cert funcs fuel next st' res related' ran
            (fun bid q nextWs hq hrel hr => ih fuel (by omega) bid q nextWs st' hq hrel hr)

/-- A static certificate implies backward completeness for the actual
SMIR executor. Supplying the certificate for `transFunc` is a separate
compiler proof; this theorem imposes no dynamic simulation hypothesis. -/
public theorem certified_execFunc_complete (mi : Wasm.ModuleInst) (sites : Sites)
    (funcs : Array Func) (fid : Nat) (f : Func) (fuel : Nat) (args : List Smir.Value)
    (code : List Wasm.Instr) (ws : Wasm.St) (res : Res)
    (hfun : funcs[fid]? = some f) (cert : Certified f.nVals f.blocks sites)
    (entry : sites f.entry = some ⟨code, [], []⟩) (empty : ws.stack = [])
    (ran : Smir.execFunc funcs fid fuel args ws.mem = res) (finished : res ≠ .timeout) :
    ∃ out, Reaches mi ⟨code, ws⟩ out ∧ ResultMatches out res := by
  rw [Func.execFunc_entry _ _ _ _ _ _ hfun] at ran
  have related : Related f.nVals ⟨code, [], []⟩ ws ⟨Func.entryEnv f args, ws.mem⟩ :=
    ⟨Func.entryEnv_length f args, rfl, by rw [empty]; exact .nil⟩
  obtain ⟨out, source, agrees⟩ := exec_complete mi f.nVals sites f.blocks funcs cert
    fuel f.entry _ ws _ res entry related ran finished
  obtain ⟨sf, eq, _⟩ := source
  cases agrees with
  | ok ws' => exact ⟨.returned ws', Reachability.reaches_ok sf eq, .returned ws'⟩
  | ret ws' => exact ⟨.returned ws', Reachability.reaches_ret sf eq, .returned ws'⟩
  | trap h => exact ⟨.trapped _, Reachability.reaches_trap sf eq, .trapped h⟩

private inductive BodyForward (mi : Wasm.ModuleInst) (cap : Nat) (q : Site)
    (out : Wasm.Res) (rank : Nat) : Except Smir.Trap St → Prop where
  | ok {st : St} (ws : Wasm.St) (r : Nat) : r ≤ rank → Related cap q ws st →
      Wasm.ResumesAt mi q.code q.frames ws out r → BodyForward mi cap q out rank (.ok st)
  | error {mt : Smir.Trap} (wt : Wasm.Trap) : out = .trap wt → TrapMatches wt mt →
      BodyForward mi cap q out rank (.error mt)

private theorem Body.forward {cap : Nat} {p q : Site} {ops : List Instr}
    (b : Body cap p ops q) (mi : Wasm.ModuleInst) (ws : Wasm.St) (st : St)
    (out : Wasm.Res) (rank : Nat) (related : Related cap p ws st)
    (run : Wasm.ResumesAt mi p.code p.frames ws out rank) :
    BodyForward mi cap q out rank (execFrom st ops) := by
  induction b generalizing ws st rank with
  | done => exact .ok ws rank (Nat.le_refl _) related run
  | enterBlock _ ih =>
    obtain ⟨r, lt, hr⟩ := run.enterBlock
    have step := ih ws st r related hr
    generalize execFrom st _ = result at step ⊢
    cases step with
    | ok ws' r' le rel src => exact .ok ws' r' (Nat.le_trans le (Nat.le_of_lt lt)) rel src
    | error wt eq trap => exact .error wt eq trap
  | @emit i rest frames ids dst t op tail last linear room fresh emitted hop _ ih =>
    obtain ⟨size, mem, stack⟩ := related
    obtain ⟨j, hj, _, _, agree⟩ := goInstr_agrees i _ t ws st emitted stack mem (size ▸ room) fresh
    have eqOp : j = op := Array.push_inj_right.mp (hj.symm.trans hop)
    subst j
    generalize hw : Wasm.stepLinear ws i = w at agree
    generalize hm : Smir.stepInstr st op = m at agree
    rw [execFrom, hm]
    cases agree with
    | error trap => exact .error _ (run.linearError linear hw) trap
    | @ok next st' hsize hmem hstack =>
      obtain ⟨r, lt, hr⟩ := run.linearOk linear hw
      have step := ih next st' r ⟨hsize.trans size, hmem, hstack⟩ hr
      change BodyForward mi cap last out rank (execFrom st' tail)
      generalize execFrom st' tail = result at step ⊢
      cases step with
      | ok ws' r' le rel src => exact .ok ws' r' (Nat.le_trans le (Nat.le_of_lt lt)) rel src
      | error wt eq trap => exact .error wt eq trap

private theorem Ending.forward {mi : Wasm.ModuleInst} {cap : Nat} {blocks : Array Block}
    {sites : Sites} {p : Site} {term : Terminator} (ending : Ending sites p term)
    (cert : Certified cap blocks sites) (funcs : Array Func) (fuel : Nat)
    (ws : Wasm.St) (st : St) (out : Wasm.Res) (rank : Nat)
    (related : Related cap p ws st) (src : Wasm.ResumesAt mi p.code p.frames ws out rank)
    (next : ∀ bid q nextWs r, r < rank → sites bid = some q → Related cap q nextWs st →
      Wasm.ResumesAt mi q.code q.frames nextWs out r →
      SourceMatches out (Smir.execBlock blocks funcs fuel bid st)) :
    SourceMatches out (Smir.execTerm blocks funcs (fuel + 1) term st) := by
  have jump : ∀ bid q r, r < rank → sites bid = some q → Related cap q ws st →
      Wasm.ResumesAt mi q.code q.frames ws out r →
      SourceMatches out (Smir.execTerm blocks funcs (fuel + 1) (.jmp bid []) st) := by
    intro bid q r lt hsite hrel hsrc
    obtain ⟨blk, _, hb, hp, _, _⟩ := cert bid q hsite
    rw [Cfg.execTerm_jmp_nil _ _ _ _ _ hb hp]
    exact next bid q ws r lt hsite hrel hsrc
  cases ending with
  | returnDone ids =>
    rw [ret_eq blocks funcs fuel st ws ids related.2.2 related.2.1, src.empty]
    exact .ok ws
  | returnExplicit rest frames ids =>
    rw [ret_eq blocks funcs fuel st ws ids related.2.2 related.2.1, src.explicitReturn]
    exact .ret ws
  | fallthrough site =>
    obtain ⟨r, lt, hr⟩ := src.fallthrough
    exact jump _ _ r lt site related hr
  | branch target site =>
    obtain ⟨r, lt, hr⟩ := src.branch target
    exact jump _ _ r lt site related hr
  | loop site =>
    obtain ⟨r, lt, hr⟩ := src.enterLoop
    exact jump _ _ r lt site related hr
  | loopRestart target site =>
    obtain ⟨r, lt, hr⟩ := src.branch target
    obtain ⟨r', lt', hr'⟩ := hr.enterLoop
    exact jump _ _ r' (Nat.lt_trans lt' lt) site related hr'
  | @table targets fallback targs tdefault rest frames cond ids edges =>
    obtain ⟨capEq, mem, stack⟩ := related
    cases ws with
    | mk locals vs wm =>
      cases vs with
      | nil => cases stack
      | cons v tl =>
        cases stack with
        | cons hc ht =>
          cases v with
          | i32 c =>
            obtain ⟨q, site, edge, hids⟩ := edges c.toNat
            obtain ⟨blk, _, hb, hp, _, _⟩ := cert _ q site
            rw [Cfg.execTerm_switch_nil _ _ _ _ _ _ _ _ _ hc hb hp]
            obtain ⟨r, lt, hr⟩ := TableDest.forward edge rfl src
            exact next _ q ⟨locals, tl, wm⟩ r lt site ⟨capEq, mem, hids.symm ▸ ht⟩ hr
          | _ =>
            rw [Wasm.ResumesAt.badTable rfl (by intro _ h; cases h) src]
            simp only [Smir.execTerm, hc, toSmirVal]
            exact .trap .unreachable
  | @if_ yes no yesBody noBody rest frames cond ids hy hn =>
    obtain ⟨capacity, mem, stack⟩ := related
    cases ws with
    | mk locals vs wm =>
      cases vs with
      | nil => cases stack
      | cons v tl =>
        cases stack with
        | cons hc ht =>
          cases v with
          | i32 c =>
            have good : st.env[cond]? = some (.i32 c) := hc
            obtain ⟨yb, _, hby, hpy, _, _⟩ := cert yes _ hy
            obtain ⟨nb, _, hbn, hpn, _, _⟩ := cert no _ hn
            rw [Cfg.execTerm_brIf_nil _ _ _ _ _ _ c yb nb hby hbn hpy hpn good]
            obtain ⟨r, lt, hr⟩ := Wasm.ResumesAt.enterIf (c := c) (tl := tl) rfl src
            by_cases zero : c = 0
            · subst c
              exact next no _ ⟨locals, tl, wm⟩ r lt hn ⟨capacity, mem, ht⟩ hr
            · have nonzero : (c != 0) = true := bne_iff_ne.mpr zero
              have hz : (c == 0) = false := beq_eq_false_iff_ne.mpr zero
              rw [ite_eq_left nonzero]
              exact next yes _ ⟨locals, tl, wm⟩ r lt hy ⟨capacity, mem, ht⟩
                (by simpa only [hz, Bool.false_eq_true, ite_false] using hr)
          | _ =>
            have eq := Wasm.ResumesAt.badIf rfl (by intro _ h; cases h) src
            rw [eq]
            simp only [Smir.execTerm, hc, toSmirVal]
            exact .trap .unreachable

private theorem exec_forward (mi : Wasm.ModuleInst) (cap : Nat) (sites : Sites)
    (blocks : Array Block) (funcs : Array Func) (cert : Certified cap blocks sites)
    (rank fuel : Nat) (bid : BlockId) (p : Site) (ws : Wasm.St) (st : St) (out : Wasm.Res)
    (site : sites bid = some p) (related : Related cap p ws st)
    (src : Wasm.ResumesAt mi p.code p.frames ws out rank) (budget : 2 * rank ≤ fuel) :
    SourceMatches out (Smir.execBlock blocks funcs fuel bid st) := by
  induction rank using Nat.strongRecOn generalizing fuel bid p ws st with
  | ind rank ih =>
    have pos := src.rank_pos
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
    obtain ⟨blk, q, hblk, _, body, ending⟩ := cert bid p site
    have step := body.forward mi ws st out rank related src
    rw [Cfg.execBlock_unfold _ _ _ _ _ hblk (g + 1)]
    generalize execFrom st blk.body.toList = r at step ⊢
    cases step with
    | error wt eq trap => rw [eq]; exact .trap trap
    | @ok st' next rank' le rel src' =>
      change SourceMatches out (Smir.execTerm blocks funcs (g + 1) blk.term st')
      exact ending.forward cert funcs g next st' out rank' rel src'
        (fun b q ws' r lt hs hr hs' => ih r (Nat.lt_of_lt_of_le lt le) g b q ws' st' hs hr hs' (by omega))

/-- Construct the SMIR run from an actual Wasm return or trap. The bound is
conservative: two target fuel units for each unit of source rank. -/
public theorem certified_execFunc_preserves (mi : Wasm.ModuleInst) (sites : Sites)
    (funcs : Array Func) (fid : Nat) (f : Func) (fuel : Nat) (args : List Smir.Value)
    (code : List Wasm.Instr) (ws : Wasm.St) (out : Exit)
    (hfun : funcs[fid]? = some f) (cert : Certified f.nVals f.blocks sites)
    (entry : sites f.entry = some ⟨code, [], []⟩) (empty : ws.stack = [])
    (sf : Nat) (source : Reachability.ReachesAt mi ⟨code, ws⟩ out sf)
    (budget : 2 * Wasm.fuelWeight sf ≤ fuel) :
    ResultMatches out (Smir.execFunc funcs fid fuel args ws.mem) := by
  rw [Func.execFunc_entry _ _ _ _ _ _ hfun]
  have related : Related f.nVals ⟨code, [], []⟩ ws ⟨Func.entryEnv f args, ws.mem⟩ :=
    ⟨Func.entryEnv_length f args, rfl, by rw [empty]; exact .nil⟩
  have go (r : Wasm.Res) (eq : Wasm.evalSeq sf code mi ws = r) (done : r ≠ .timeout) :=
    exec_forward mi f.nVals sites f.blocks funcs cert _ fuel f.entry _ ws _ r entry related
      (Wasm.ResumesAt.of_evalSeq sf eq done) budget
  cases out with
  | returned w =>
    rcases source with h | h
    · have agrees := go (.ok w) h (by intro he; cases he)
      generalize Smir.execBlock f.blocks funcs fuel f.entry ⟨Func.entryEnv f args, ws.mem⟩ = r at agrees ⊢
      cases agrees
      exact .returned w
    · have agrees := go (.ret w) h (by intro he; cases he)
      generalize Smir.execBlock f.blocks funcs fuel f.entry ⟨Func.entryEnv f args, ws.mem⟩ = r at agrees ⊢
      cases agrees
      exact .returned w
  | trapped t =>
    have agrees := go (.trap t) source (by intro he; cases he)
    generalize Smir.execBlock f.blocks funcs fuel f.entry ⟨Func.entryEnv f args, ws.mem⟩ = r at agrees ⊢
    cases agrees with
    | trap h => exact .trapped h

end Revold.Theorems.ControlCfg
