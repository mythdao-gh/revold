module

public import Revold.Theorems.Reachability

set_option autoImplicit false

namespace Revold.Theorems.Linear

open Revold.Smir.FromWasm (T goInstr pop pop2 transBinOp)
open Revold.Theorems.StraightLine (toSmirVal execFrom)
open Revold.Theorems.Reachability (TrapMatches)

/-- Unlike default-valued reads, this relation requires every live operand
slot to exist, and supports popping by inversion. -/
public inductive StackAt (env : Array Smir.Value) : List Smir.ValId → List Wasm.Value → Prop where
  | nil : StackAt env [] []
  | cons {id : Smir.ValId} {ids : List Smir.ValId} {v : Wasm.Value} {vs : List Wasm.Value} :
      env[id]? = some (toSmirVal v) → StackAt env ids vs → StackAt env (id :: ids) (v :: vs)

public theorem StackAt.toCorr {env : Array Smir.Value} {ids : List Smir.ValId}
    {vs : List Wasm.Value} (h : StackAt env ids vs) : StraightLine.corr env ids vs := by
  induction h with
  | nil => exact ⟨rfl, by simp⟩
  | @cons id ids v vs hget _ ih =>
    constructor
    · simp only [List.length_cons, ih.1]
    · intro p hp
      cases p with
      | zero =>
        simp only [List.getD_cons_zero, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hget]
        rfl
      | succ p =>
        simp only [List.getD_cons_succ]
        exact ih.2 p (by simpa using hp)

private theorem StackAt.write {env : Array Smir.Value} {ids : List Smir.ValId}
    {vs : List Wasm.Value} (h : StackAt env ids vs) (dst : Smir.ValId) (v : Smir.Value)
    (fresh : ∀ id ∈ ids, id ≠ dst) : StackAt (env.set! dst v) ids vs := by
  induction h with
  | nil => exact .nil
  | @cons id ids w ws hget _ ih =>
    apply StackAt.cons
    · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm (fresh id (by simp))), hget]
    · exact ih (fun i hi => fresh i (List.mem_cons_of_mem _ hi))

/-- The numeric semantics agree on successful results and on the exact trap. -/
public theorem evalBin_agrees (op : Wasm.BinOp) (a b : Wasm.Value) :
    match Wasm.evalBin op a b with
    | .ok v => Smir.evalBin (transBinOp op) (toSmirVal a) (toSmirVal b) = .val (toSmirVal v)
    | .error wt => ∃ mt, TrapMatches wt mt ∧
        Smir.evalBin (transBinOp op) (toSmirVal a) (toSmirVal b) = .trap mt := by
  cases a <;> cases b <;> cases op <;>
    simp only [Wasm.evalBin, Smir.evalBin, transBinOp, toSmirVal, Wasm.i64ShrS, Smir.shrS64] <;>
    (try first | rfl | exact ⟨_, .unreachable, rfl⟩)
  all_goals
    rename_i a b
    by_cases hz : (b == 0) = true
    · simp only [hz, ite_true]
      exact ⟨_, .divByZero, rfl⟩
    · simp only [hz]
      first
      | rfl
      | by_cases ho : (a == 0x80000000 && b == 0xFFFFFFFF) = true <;>
          simp only [ho, ite_true] <;> first | rfl | exact ⟨_, .intOverflow, rfl⟩
      | by_cases ho : (a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF) = true <;>
          simp only [ho, ite_true] <;> first | rfl | exact ⟨_, .intOverflow, rfl⟩

/-- Compare both outcomes of one compiled instruction. A successful step
preserves memory equality, environment capacity, and the live stack. -/
public inductive StepMatches (capacity : Nat) (ids : List Smir.ValId) :
    Except Wasm.Trap Wasm.St → Except Smir.Trap Smir.St → Prop where
  | ok {ws : Wasm.St} {st : Smir.St} : st.env.size = capacity → st.mem = ws.mem →
      StackAt st.env ids ws.stack → StepMatches capacity ids (.ok ws) (.ok st)
  | error {wt : Wasm.Trap} {mt : Smir.Trap} : TrapMatches wt mt →
      StepMatches capacity ids (.error wt) (.error mt)

private theorem pushMatches (ws : Wasm.St) (st : Smir.St) (ids : List Smir.ValId)
    (dst : Smir.ValId) (v : Wasm.Value) (h : StackAt st.env ids ws.stack)
    (mem : st.mem = ws.mem) (room : dst < st.env.size) (fresh : ∀ id ∈ ids, id < dst) :
    StepMatches st.env.size (dst :: ids) (.ok { ws with stack := v :: ws.stack })
      (.ok { st with env := st.env.set! dst (toSmirVal v) }) := by
  refine .ok (Array.size_set! _ _ _) mem (.cons ?_ ?_)
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, room, ite_true]
  · exact h.write dst (toSmirVal v) fun id hi => Nat.ne_of_lt (fresh id hi)

/-- One emitter step either produces the same trap as Wasm, or extends the
stack correspondence using only a fresh destination in the environment. -/
public theorem goInstr_agrees (i : Wasm.Instr) (t t' : T) (ws : Wasm.St) (st : Smir.St)
    (ht : goInstr t i = some t') (stack : StackAt st.env t.stack ws.stack)
    (mem : st.mem = ws.mem) (room : t.nextVal < st.env.size)
    (fresh : ∀ id ∈ t.stack, id < t.nextVal) :
    ∃ emitted, t'.cur = t.cur.push emitted ∧ t'.nextVal = t.nextVal + 1 ∧
      (∀ id ∈ t'.stack, id < t'.nextVal) ∧
      StepMatches st.env.size t'.stack (Wasm.stepLinear ws i) (Smir.stepInstr st emitted) := by
  have bump {ids : List Smir.ValId} (hsub : ∀ id ∈ ids, id ∈ t.stack) :
      ∀ id ∈ t.nextVal :: ids, id < t.nextVal + 1 := by
    intro id hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (fresh id (hsub id hi))
  cases i with
  | i32Const v =>
    simp only [goInstr, Option.some.injEq] at ht
    subst t'
    exact ⟨_, rfl, rfl, bump (fun _ h => h), pushMatches ws st _ _ (.i32 v) stack mem room fresh⟩
  | i64Const v =>
    simp only [goInstr, Option.some.injEq] at ht
    subst t'
    exact ⟨_, rfl, rfl, bump (fun _ h => h), pushMatches ws st _ _ (.i64 v) stack mem room fresh⟩
  | i32Eqz | i64Eqz | i32Load offset =>
    cases hs : t.stack with
    | nil => simp [goInstr, hs, pop] at ht
    | cons x ids =>
      simp only [goInstr, hs, pop, Option.some.injEq] at ht
      subst t'
      have sub : ∀ id ∈ ids, id ∈ t.stack := fun _ hm => hs ▸ List.mem_cons_of_mem _ hm
      obtain ⟨locals, vs, wm⟩ := ws
      rw [hs] at stack
      cases stack with
      | cons hx stack =>
        refine ⟨_, rfl, rfl, bump sub, ?_⟩
        rename_i v vs
        cases v <;>
          simp only [Wasm.stepLinear, Smir.stepInstr, hx, toSmirVal] <;>
          first
          | exact .error .unreachable
          | exact pushMatches ⟨locals, vs, wm⟩ st ids _ _ stack mem room (fun i h => fresh i (sub i h))
          | change st.mem = wm at mem
            rw [mem]
            split
            · rename_i a _
              have h := pushMatches ⟨locals, vs, wm⟩ st ids t.nextVal
                (.i32 (Wasm.readU32Le wm (a.toNat + offset))) stack mem room
                (fun i h => fresh i (sub i h))
              simpa only [mem, toSmirVal, Wasm.readU32Le, Smir.readU32Le] using h
            · exact .error .outOfBounds
  | i32Bin op | i64Bin op | i32Store op =>
    cases hs : t.stack with
    | nil => simp [goInstr, hs, pop2, pop] at ht
    | cons y ys =>
      cases ys with
      | nil => simp [goInstr, hs, pop2, pop] at ht
      | cons x ids =>
        simp only [goInstr, hs, pop2, pop, Option.some.injEq] at ht
        subst t'
        have sub : ∀ id ∈ ids, id ∈ t.stack := fun _ hm =>
          hs ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
        obtain ⟨locals, vs, wm⟩ := ws
        rw [hs] at stack
        cases stack with
        | cons hy htail =>
          cases htail with
          | cons hx stack =>
            refine ⟨_, rfl, rfl, ?_, ?_⟩
            · first | exact bump sub | exact fun id hi => Nat.lt_succ_of_lt (fresh id (sub id hi))
            · rename_i b a vs
              cases a <;> cases b <;>
                simp only [Wasm.stepLinear, Smir.stepInstr, hx, hy, toSmirVal] <;>
                try exact .error .unreachable
              all_goals
                change st.mem = wm at mem
                rename_i a b
                first
                | have agree := evalBin_agrees op (.i32 a) (.i32 b)
                  cases hw : Wasm.evalBin op (.i32 a) (.i32 b) with
                  | ok v =>
                    rw [hw] at agree
                    change _ = Smir.Res1.val (toSmirVal v) at agree
                    simp only [toSmirVal] at agree
                    rw [agree]
                    exact pushMatches ⟨locals, vs, wm⟩ st ids _ v stack mem room
                      (fun i h => fresh i (sub i h))
                  | error wt =>
                    rw [hw] at agree
                    obtain ⟨mt, hm, he⟩ := agree
                    simp only [toSmirVal] at he
                    rw [he]
                    exact .error hm
                | have agree := evalBin_agrees op (.i64 a) (.i64 b)
                  cases hw : Wasm.evalBin op (.i64 a) (.i64 b) with
                  | ok v =>
                    rw [hw] at agree
                    change _ = Smir.Res1.val (toSmirVal v) at agree
                    simp only [toSmirVal] at agree
                    rw [agree]
                    exact pushMatches ⟨locals, vs, wm⟩ st ids _ v stack mem room
                      (fun i h => fresh i (sub i h))
                  | error wt =>
                    rw [hw] at agree
                    obtain ⟨mt, hm, he⟩ := agree
                    simp only [toSmirVal] at he
                    rw [he]
                    exact .error hm
                | rw [mem]; split
                  · simp_all only
                    exact .ok rfl rfl stack
                  · simp_all only
                    exact .error .outOfBounds
  | _ => simp [goInstr] at ht

/-- Straight-line execution using the same instruction semantics as `evalSeq`. -/
private def execLinear (ws : Wasm.St) : List Wasm.Instr → Except Wasm.Trap Wasm.St
  | [] => .ok ws
  | i :: rest =>
    match Wasm.stepLinear ws i with
    | .ok ws' => execLinear ws' rest
    | .error t => .error t

open Revold.Theorems.StraightLine (transPure)

private theorem goInstr_linear {t t' : T} {i : Wasm.Instr}
    (h : goInstr t i = some t') : i.linear = true := by
  cases i <;> first | rfl | simp [goInstr] at h

private theorem transPure_suffix (ins : List Wasm.Instr) (fuel : Nat) (t t' : T)
    (ht : transPure fuel t ins = some t') : ∃ emitted, t'.cur.toList = t.cur.toList ++ emitted := by
  induction ins generalizing fuel t with
  | nil =>
    cases fuel with
    | zero => simp [transPure] at ht
    | succ f => simp [transPure] at ht; subst t'; exact ⟨[], by simp⟩
  | cons i rest ih =>
    cases fuel with
    | zero => simp [transPure] at ht
    | succ f =>
      cases hg : goInstr t i with
      | none => simp [transPure, hg] at ht
      | some t1 =>
        simp only [transPure, hg] at ht
        have hpush : ∃ j, t1.cur = t.cur.push j := by
          cases i <;> simp only [goInstr] at hg <;>
            first | contradiction | (injection hg with h; subst t1; exact ⟨_, rfl⟩) |
              (split at hg <;> first | contradiction | (injection hg with h; subst t1; exact ⟨_, rfl⟩))
        obtain ⟨j, hp⟩ := hpush
        obtain ⟨tail, htail⟩ := ih f t1 ht
        exact ⟨j :: tail, by simp [htail, hp, List.append_assoc]⟩

private theorem transPure_agrees (ins : List Wasm.Instr) (fuel : Nat) (t t' : T)
    (ws : Wasm.St) (st : Smir.St)
    (ht : transPure fuel t ins = some t') (stack : StackAt st.env t.stack ws.stack)
    (mem : st.mem = ws.mem) (room : t.nextVal + ins.length ≤ st.env.size)
    (fresh : ∀ id ∈ t.stack, id < t.nextVal) :
    ∃ emitted, t'.cur.toList = t.cur.toList ++ emitted ∧
      StepMatches st.env.size t'.stack (execLinear ws ins) (execFrom st emitted) := by
  induction ins generalizing fuel t ws st with
  | nil =>
    cases fuel with
    | zero => simp [transPure] at ht
    | succ f =>
      simp [transPure] at ht
      subst t'
      exact ⟨[], by simp, .ok rfl mem stack⟩
  | cons i rest ih =>
    cases fuel with
    | zero => simp [transPure] at ht
    | succ f =>
      cases hg : goInstr t i with
      | none => simp [transPure, hg] at ht
      | some t1 =>
        simp only [transPure, hg] at ht
        obtain ⟨op, hcur, hval, hfresh, hstep⟩ := goInstr_agrees i t t1 ws st hg stack mem
          (by simp only [List.length_cons] at room; omega) fresh
        generalize hw : Wasm.stepLinear ws i = w at hstep
        generalize hm : Smir.stepInstr st op = m at hstep
        cases hstep with
        | error htrap =>
          -- Compute the emitted suffix from the translation alone, since
          -- execution stops before that suffix is reached.
          obtain ⟨emitted, hout⟩ := transPure_suffix rest f t1 t' ht
          refine ⟨op :: emitted, by simp [hout, hcur, List.append_assoc], ?_⟩
          simpa only [execLinear, execFrom, hw, hm] using (StepMatches.error htrap)
        | @ok ws' st' hsize hmem hstack =>
          obtain ⟨emitted, hout, hrun⟩ := ih f t1 ws' st' ht hstack hmem
            (by rw [hval, hsize]; simp only [List.length_cons] at room; omega) hfresh
          refine ⟨op :: emitted, by simp [hout, hcur, List.append_assoc], ?_⟩
          simpa only [execLinear, execFrom, hw, hm, hsize] using hrun

open Revold.Smir.FromWasm (Label goSeq goSeq_zero goSeq_nil goSeq_linear wasmFuelBudget
  transFunc transFunc_one_block)
open Revold.Theorems.Reachability (Reaches ResultMatches)

private theorem goSeq_eq_transPure (ins : List Wasm.Instr) (fuel : Nat) (t : T)
    (labels : List Label) (linear : ∀ i ∈ ins, i.linear = true) :
    goSeq fuel t labels ins = transPure fuel t ins := by
  induction ins generalizing fuel t with
  | nil =>
    cases fuel with
    | zero => exact goSeq_zero _ _ _
    | succ f => exact goSeq_nil _ _ _
  | cons i rest ih =>
    cases fuel with
    | zero => exact goSeq_zero _ _ _
    | succ f =>
      rw [goSeq_linear f t labels i rest (linear i (by simp))]
      simp only [transPure]
      cases hg : goInstr t i with
      | none => rfl
      | some t1 => exact ih f t1 (fun j hj => linear j (List.mem_cons_of_mem _ hj))

private theorem goInstr_metadata {i : Wasm.Instr} {t t' : T} (h : goInstr t i = some t') :
    t'.curId = t.curId ∧ t'.closed = t.closed ∧ t'.done = t.done ∧
      t'.loopBoundsRev = t.loopBoundsRev := by
  cases i <;> simp only [goInstr] at h <;>
    first | contradiction | (injection h with e; subst t'; exact ⟨rfl, rfl, rfl, rfl⟩) |
      (split at h <;> first | contradiction | (injection h with e; subst t'; exact ⟨rfl, rfl, rfl, rfl⟩))

private theorem transPure_metadata (ins : List Wasm.Instr) (fuel : Nat) (t t' : T)
    (h : transPure fuel t ins = some t') :
    t'.curId = t.curId ∧ t'.closed = t.closed ∧ t'.done = t.done ∧
      t'.loopBoundsRev = t.loopBoundsRev := by
  induction ins generalizing fuel t with
  | nil => cases fuel <;> simp [transPure] at h; subst t'; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    cases fuel with
    | zero => simp [transPure] at h
    | succ f =>
      cases hg : goInstr t i with
      | none => simp [transPure, hg] at h
      | some t1 =>
        simp only [transPure, hg] at h
        obtain ⟨a, b, c, d⟩ := ih f t1 h
        obtain ⟨a', b', c', d'⟩ := goInstr_metadata hg
        exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

private theorem evalSeq_execLinear (ins : List Wasm.Instr) (mi : Wasm.ModuleInst)
    (ws : Wasm.St) (linear : ∀ i ∈ ins, i.linear = true) :
    Wasm.evalSeq ins.length ins mi ws = match execLinear ws ins with
      | .ok ws' => .ok ws'
      | .error wt => .trap wt := by
  induction ins generalizing ws with
  | nil => exact Wasm.evalSeq_nil _ _ _
  | cons i rest ih =>
    simp only [List.length_cons]
    rw [Wasm.evalSeq_linear i rest mi ws rest.length (linear i (by simp))]
    simp only [execLinear]
    cases h : Wasm.stepLinear ws i with
    | error t => rfl
    | ok ws' => exact ih ws' (fun j hj => linear j (List.mem_cons_of_mem _ hj))

/-- Completeness of `transFunc` on arbitrary straight-line bodies, for
actual interpreter returns and traps. No local simulation hypotheses or
source execution witnesses are required. -/
public theorem transFunc_linear_complete (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Smir.Func) (funcs : Array Smir.Func) (fid fuel : Nat)
    (args : List Smir.Value) (mi : Wasm.ModuleInst) (ws : Wasm.St) (res : Smir.Res)
    (linear : ∀ i ∈ wf.body.toList, i.linear = true)
    (translated : transFunc bounds ft wf = some f) (hf : funcs[fid]? = some f)
    (empty : ws.stack = []) (ran : Smir.execFunc funcs fid fuel args ws.mem = res)
    (finished : res ≠ .timeout) :
    ∃ out, Reaches mi ⟨wf.body.toList, ws⟩ out ∧ ResultMatches out res := by
  let init : T := { boundsSupply := bounds }
  cases hg : goSeq wasmFuelBudget init [] wf.body.toList with
  | none =>
    rw [Revold.Smir.FromWasm.transFunc_refused bounds ft wf hg] at translated
    contradiction
  | some t =>
    have ht : transPure wasmFuelBudget init wf.body.toList = some t :=
      (goSeq_eq_transPure _ _ _ _ linear).symm.trans hg
    obtain ⟨hid, hclosed, hdone, hloops⟩ := transPure_metadata _ _ _ _ ht
    have hcompiled := transFunc_one_block bounds ft wf t hg hclosed hid hdone hloops
    injection translated.symm.trans hcompiled with hfun
    subst f
    rw [Func.execFunc_entry _ _ _ _ _ _ hf] at ran
    let compiled : Smir.Func :=
      { signature := Smir.FromWasm.transFuncTy ft, nVals := t.nextVal, entry := 0,
        blocks := #[⟨[], t.cur, .ret t.stack.reverse⟩], loopBounds := [] }
    let st : Smir.St := ⟨Func.entryEnv compiled args, ws.mem⟩
    have hcap : st.env.size = t.nextVal := Func.entryEnv_length compiled args
    have hroom : init.nextVal + wf.body.toList.length ≤ st.env.size := by
      rw [hcap]
      exact StraightLine.transPure_nextVal _ _ _ _ ht
    have hstack : StackAt st.env init.stack ws.stack := by rw [empty]; exact .nil
    obtain ⟨emitted, hbody, hsteps⟩ := transPure_agrees _ _ init t ws st ht hstack rfl hroom (by simp [init])
    have hbody' : t.cur.toList = emitted := by simpa [init] using hbody
    cases fuel with
    | zero =>
      rw [Cfg.execBlock_zero_timeout] at ran
      exact (finished ran.symm).elim
    | succ fuel =>
      have hblk : (#[⟨[], t.cur, .ret t.stack.reverse⟩] : Array Smir.Block)[0]? =
          some ⟨[], t.cur, .ret t.stack.reverse⟩ := rfl
      change Smir.execBlock _ funcs (fuel + 1) 0 st = res at ran
      rw [Cfg.execBlock_unfold _ funcs 0 st _ hblk fuel, hbody'] at ran
      have source := evalSeq_execLinear _ mi ws linear
      generalize hw : execLinear ws wf.body.toList = w at hsteps source
      generalize hm : execFrom st emitted = m at hsteps ran
      cases hsteps with
      | error htrap =>
        change Smir.Res.trap _ = res at ran
        exact ⟨.trapped _, Reachability.reaches_trap wf.body.toList.length source,
          ran ▸ ResultMatches.trapped htrap⟩
      | @ok ws' st' _ hmem hfinal =>
        change Smir.execTerm _ funcs fuel (.ret t.stack.reverse) st' = res at ran
        cases fuel with
        | zero =>
          rw [Cfg.execTerm_zero_timeout] at ran
          exact (finished ran.symm).elim
        | succ fuel =>
          rw [Cfg.execTerm_ret_nil _ funcs _ st' fuel, List.map_reverse,
            Cfg.corr_map _ _ _ hfinal.toCorr, ← List.map_reverse, hmem] at ran
          exact ⟨.returned ws', Reachability.reaches_ok wf.body.toList.length source,
            ran ▸ ResultMatches.returned ws'⟩

end Revold.Theorems.Linear
