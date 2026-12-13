/-
Revold Theorems: preservation for the straight-line pure-integer fragment.

`evalPure` is the L0-level stack-machine semantics of the pure i32
fragment (const, non-trapping binops, eqz — no memory, calls, or control);
`transPure` translates it through `FromWasm.goInstr`; `execFrom` runs the
resulting SMIR instructions through the SMIR evaluator's `stepInstr`.

`transPure_sound` is the core preservation statement: whenever the L0 pure
semantics produces a value stack `vs'`, the SMIR execution of the
translated instructions produces an environment in which the translated
stack ids hold exactly the SMIR-encoded values of `vs'`. The fragment has
no traps, so the soundness direction is the whole story here.

Scope (honest): this proves the heart of `Spec_wasm ⇒ Spec_smir` for
straight-line pure code. The full preservation theorem (memory, calls,
traps, CFG) composes this core with per-construct lemmas — see
docs/proof-status.md.

Proof-engineering notes (for the next proof author):
- `omega` treats `Smir.ValId` as an opaque atom: instantiate universally
  quantified bounds into `have hlt : id < t.nextVal := ...` first, then
  `simp only [Smir.ValId] at hlt` before `omega`.
- `(a :: l).length` is an atom for `omega`: `simp only [List.length_cons]`
  on the hypothesis (not the goal) before `omega`.
- `hsz`-style size hypotheses always need the length reduction.
- `t.nextVal = id` antisymmetry: `Nat.lt_irrefl _ (hc ▸ hlt)`.
- The IH's env-size argument needs `rw [Array.size_set!]` to transport
  across `env.set!`.
- The IH's nextVal argument needs `rw [hnv]` to unfold `t1.nextVal`.
- Structure-literal projections (`t1.nextVal`) are atoms for `omega`;
  `rw [hnv]` first.
- `let t1 : T := {...}` + `have hgo : ... := rfl` beats `obtain ⟨...⟩` with
  inline literals (the latter breaks tactic-block parsing).
-/
module

public import Revold.Wasm.Instr
public import Revold.Wasm.Values
public import Revold.Smir.Exec
public import Revold.Smir.FromWasm

set_option autoImplicit false

namespace Revold.Theorems.StraightLine

open Revold.Smir.FromWasm

/-! ## The pure fragment -/

/-- Map a Wasm runtime value to an SMIR runtime value. -/
@[expose] public def toSmirVal : Wasm.Value → Smir.Value
  | .i32 v => .i32 v
  | .i64 v => .i64 v
  | .funcref f => .funcref f
  | .externref e => .externref e

/-- Non-trapping i32 binary ops. -/
public def pureBin (op : Wasm.BinOp) (a b : UInt32) : Option UInt32 :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => some (a <<< (b % 32))
  | .shrU => some (a >>> (b % 32))
  | _ => none

/-- Stack-machine semantics of the pure fragment (stack is top-first). -/
public def evalPure : List Wasm.Instr → List Wasm.Value → Option (List Wasm.Value)
  | [], vs => some vs
  | .i32Const v :: rest, vs => evalPure rest (.i32 v :: vs)
  | .i32Bin op :: rest, vs =>
    match vs with
    | .i32 b :: .i32 a :: tl =>
      match pureBin op a b with
      | some r => evalPure rest (.i32 r :: tl)
      | none => none
    | _ => none
  | .i32Eqz :: rest, vs =>
    match vs with
    | .i32 v :: tl => evalPure rest (.i32 (if v == 0 then 1 else 0) :: tl)
    | _ => none
  | _ :: _, _ => none

/-- Translation of the pure fragment through `goInstr`. -/
@[expose] public def transPure : Nat → T → List Wasm.Instr → Option T
  | 0, _, _ => none
  | _+1, t, [] => some t
  | fuel+1, t, i :: rest =>
    match goInstr t i with
    | none => none
    | some t1 => transPure fuel t1 rest

/-- Correspondence: SMIR env slots named by `ids` hold the SMIR encodings
of the Wasm value stack `vs` (both lists top-first). -/
@[expose] public def corr (env : Array Smir.Value) (ids : List Smir.ValId) (vs : List Wasm.Value) : Prop :=
  ids.length = vs.length ∧
  ∀ p, p < vs.length → env[ids.getD p 0]! = toSmirVal (vs.getD p default)

/-- Straight-line SMIR execution over a list of instructions, threading
the full machine state. The pure fragment never touches memory, so `mem`
rides along unchanged there; parameterizing over the full state lets the
memory-fragment theorem (Theorems/Memory) reuse this executor. -/
@[expose] public def execFrom (st : Smir.St) (ins : List Smir.Instr) :
    Except Smir.Trap Smir.St :=
  match ins with
  | [] => .ok st
  | i :: rest =>
    match Smir.stepInstr st i with
    | .ok st' => execFrom st' rest
    | .error t => .error t

/-! ## Auxiliary lemmas -/

public theorem pure_evalBin (op : Wasm.BinOp) (a b : UInt32) :
    match pureBin op a b with
    | none => True
    | some r => Smir.evalBin (transBinOp op) (Smir.Value.i32 a) (Smir.Value.i32 b)
        = .val (.i32 r) := by
  cases op <;> simp [pureBin, transBinOp, Smir.evalBin]

public theorem transPure_nextVal (fuel : Nat) (t : T) (ins : List Wasm.Instr) :
    ∀ t', transPure fuel t ins = some t' → t'.nextVal ≥ t.nextVal + ins.length := by
  induction fuel generalizing t ins with
  | zero => intro t' h; simp [transPure] at h
  | succ f ih =>
    intro t' h
    cases ins with
    | nil => simp [transPure] at h; subst h; simp
    | cons i rest =>
      simp only [transPure] at h
      split at h
      · exact absurd h (by simp)
      · next t1 hgo =>
        have h1 : t1.nextVal = t.nextVal + 1 := by
          cases i with
          | i32Const _ =>
            simp only [goInstr] at hgo
            injection hgo with he; subst he; rfl
          | i64Const _ =>
            simp only [goInstr] at hgo
            injection hgo with he; subst he; rfl
          | i32Bin _ | i64Bin _ =>
            simp only [goInstr] at hgo
            split at hgo
            · exact absurd hgo (by simp)
            · injection hgo with he; subst he; rfl
          | i32Eqz | i64Eqz =>
            simp only [goInstr] at hgo
            split at hgo
            · simp at hgo
            · injection hgo with he; subst he; rfl
          | i32Load _ =>
            simp only [goInstr] at hgo
            split at hgo
            · simp at hgo
            · injection hgo with he; subst he; rfl
          | i32Store _ =>
            simp only [goInstr] at hgo
            split at hgo
            · simp at hgo
            · injection hgo with he; subst he; rfl
          | _ => simp [goInstr] at hgo
        have ih' := ih t1 rest t' h
        simp only [List.length_cons] at ih' ⊢
        omega

/-- Correspondence update: one pure step binds a fresh env slot. -/
public theorem corr_update (env : Array Smir.Value) (d : Smir.ValId) (v : Wasm.Value)
    (u : Smir.Value) (heq : toSmirVal v = u)
    (hd : d < env.size)
    {ids : List Smir.ValId} {vs : List Wasm.Value}
    (hfresh : ∀ id ∈ ids, id ≠ d)
    (hcorr : corr env ids vs) :
    corr (env.set! d u) (d :: ids) (v :: vs) := by
  constructor
  · have h1 := hcorr.1
    simp only [List.length_cons]
    omega
  · intro p hp
    cases p with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [Array.getElem!_set!_self env d u hd]
      exact heq.symm
    | succ k =>
      have hlen := hcorr.1
      simp only [List.length_cons] at hp
      -- the k-th id of `ids` is a real member
      have hmem : ids.getD k 0 ∈ ids := by
        cases ids with
        | nil => exact absurd hlen (by simp only [List.length_nil]; omega)
        | cons h tl =>
          have hk : k < tl.length + 1 := by
            simp only [List.length_cons] at hlen
            omega
          simp [hk]
      simp only [List.getD_cons_succ]
      rw [Array.getElem!_set!_ne env d (ids.getD k 0) u
        (fun hc => hfresh _ hmem hc.symm)]
      have hlast := hcorr.2 k (by simpa using hp)
      exact hlast

/-! ## The preservation theorem -/

public theorem transPure_sound :
    ∀ (ins : List Wasm.Instr) (fuel : Nat) (t : T)
        (st : Smir.St) (vs : List Wasm.Value) (vs' : List Wasm.Value)
        (t' : T),
    fuel ≥ ins.length + 1 →
    st.env.size ≥ t.nextVal + ins.length →
    (∀ id ∈ t.stack, id < t.nextVal) →
    corr st.env t.stack vs →
    transPure fuel t ins = some t' →
    evalPure ins vs = some vs' →
    ∃ st'' emitted,
      t'.cur.toList = t.cur.toList ++ emitted ∧
      execFrom st emitted = .ok st'' ∧
      st''.env.size = st.env.size ∧
      st''.mem = st.mem ∧
      (∀ id ∈ t'.stack, id < t'.nextVal) ∧
      t'.nextVal ≥ t.nextVal + ins.length ∧
      corr st''.env t'.stack vs' := by
  intro ins
  induction ins with
  | nil =>
    intro fuel t st vs vs' t' _fuel _hsz _hstack hcorr htp hev
    cases fuel with
    | zero => simp [transPure] at htp
    | succ f =>
      simp only [transPure] at htp
      injection htp with htp'
      subst htp'
      rw [evalPure] at hev
      injection hev with hev'
      subst hev'
      refine ⟨st, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · rfl
      · rfl
      · rfl
      · exact _hstack
      · simp
      · exact hcorr
  | cons i rest ih =>
    intro fuel t st vs vs' t' hfuel hsz hstack hcorr htp hev
    cases fuel with
    | zero => simp [transPure] at htp
    | succ f =>
      have hf' : f ≥ rest.length + 1 := by
        have h2 := hfuel
        simp only [List.length_cons] at h2
        omega
      cases i with
      | i32Const v =>
        -- goInstr's behavior as explicit rfl equations
        let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack, cur := t.cur.push (Smir.Instr.const32 v t.nextVal) }
        have hgo : goInstr t (.i32Const v) = some t1 := rfl
        have hnv : t1.nextVal = t.nextVal + 1 := rfl
        have hstk : t1.stack = t.nextVal :: t.stack := rfl
        have hcur' : t1.cur = t.cur.push (Smir.Instr.const32 v t.nextVal) := rfl
        simp only [transPure, hgo] at htp
        have hev' : evalPure (.i32Const v :: rest) vs
            = evalPure rest (.i32 v :: vs) := rfl
        rw [hev'] at hev
        have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
          rw [hnv]
          have h2 := hsz
          simp only [List.length_cons] at h2
          omega
        have hd : t.nextVal < st.env.size := by
          have h2 := hsz
          simp only [List.length_cons] at h2
          omega
        have hneAll : ∀ id ∈ t.stack, id ≠ t.nextVal := by
          intro id hm hc
          have hlt : id < t.nextVal := hstack id hm
          simp only [Smir.ValId] at hlt hc
          exact Nat.lt_irrefl _ (hc ▸ hlt)
        have hcorr1 : corr (st.env.set! t.nextVal (.i32 v)) (t.nextVal :: t.stack)
            (.i32 v :: vs) :=
          corr_update st.env t.nextVal (.i32 v) (.i32 v) rfl hd hneAll hcorr
        obtain ⟨st', emitted, hcur, hex, hszz, hmemkeep, hmem, hnv', hcorr'⟩ :=
          ih f t1 ⟨st.env.set! t.nextVal (.i32 v), st.mem⟩ (.i32 v :: vs) vs' t' hf'
            (by simp only [Array.size_set!]; exact hsz')
            (by intro id hid
                rw [hstk] at hid
                simp only [List.mem_cons] at hid
                rcases hid with hc | hm
                · have hg : (id : Nat) < (t1.nextVal : Nat) := by
                    simp only [Smir.ValId] at id hc hnv ⊢
                    omega
                  exact hg
                · have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id hm
                  have hg : (id : Nat) < (t1.nextVal : Nat) := by
                    simp only [Smir.ValId] at hlt hnv ⊢
                    omega
                  exact hg)
            hcorr1 htp hev
        refine ⟨st', Smir.Instr.const32 v t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcur, hcur']
          simp [Array.toList_push, List.cons_append, List.append_assoc]
        · simp only [execFrom, Smir.stepInstr]
          exact hex
        · simp only [Array.size_set!] at hszz; exact hszz
        · exact hmemkeep
        · exact hmem
        · have hnv2 := transPure_nextVal f t1 rest t' htp
          rw [hnv] at hnv2
          simp only [List.length_cons]
          omega
        · exact hcorr'
      | i32Bin op =>
        -- evalPure's vs-shape match forces vs = .i32 b :: .i32 a :: tl
        cases vs with
        | nil => simp [evalPure] at hev
        | cons b' vs'' =>
          cases b' with
          | i64 _ => simp [evalPure] at hev
          | funcref _ => simp [evalPure] at hev
          | externref _ => simp [evalPure] at hev
          | i32 b =>
            cases vs'' with
            | nil => simp [evalPure] at hev
            | cons a' tl =>
              cases a' with
              | i64 _ => simp [evalPure] at hev
              | funcref _ => simp [evalPure] at hev
              | externref _ => simp [evalPure] at hev
              | i32 a =>
                have hlen := hcorr.1
                simp only [List.length_cons] at hlen
                -- the stack has ≥ 2 ids: t.stack = y :: x :: tl2
                cases hs : t.stack with
                | nil => rw [hs] at hlen; simp at hlen
                | cons y tl' =>
                  cases tl' with
                  | nil => rw [hs] at hlen; simp at hlen
                  | cons x tl2 =>
                    cases hp : pureBin op a b with
                    | none => rw [evalPure, hp] at hev; simp at hev
                    | some r =>
                      -- goInstr pops two, pushes one
                      let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: tl2, cur := t.cur.push (Smir.Instr.bin (transBinOp op) x y t.nextVal) }
                      have hgo : goInstr t (.i32Bin op) = some t1 := by
                        simp only [goInstr, hs]
                        rfl
                      have hnv : t1.nextVal = t.nextVal + 1 := rfl
                      have hstk : t1.stack = t.nextVal :: tl2 := rfl
                      have hcur' : t1.cur = t.cur.push (Smir.Instr.bin (transBinOp op) x y t.nextVal) := rfl
                      simp only [transPure, hgo] at htp
                      rw [evalPure] at hev
                      rw [hp] at hev
                      -- members of tl2 are members of t.stack
                      have hts : ∀ id ∈ tl2, id ∈ t.stack := by
                        intro id hm
                        rw [hs]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                      have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
                        rw [hnv]
                        have h2 := hsz
                        simp only [List.length_cons] at h2
                        omega
                      -- the two popped values are in env, in bounds
                      have hy : st.env[y]! = Smir.Value.i32 b := by
                        have h0 := hcorr.2 0 (by simp)
                        rw [hs] at h0
                        simp only [List.getD_cons_zero, toSmirVal] at h0
                        exact h0
                      have hx : st.env[x]! = Smir.Value.i32 a := by
                        have h1 := hcorr.2 1 (by simp)
                        rw [hs] at h1
                        simp only [List.getD_cons_succ, List.getD_cons_zero, toSmirVal] at h1
                        exact h1
                      have hyb : (y : Nat) < st.env.size := by
                        have hst : (y : Nat) < (t.nextVal : Nat) := hstack y (by rw [hs]; simp)
                        have h2 := hsz
                        simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                        omega
                      have hxb : (x : Nat) < st.env.size := by
                        have hst : (x : Nat) < (t.nextVal : Nat) := hstack x (by rw [hs]; simp)
                        have h2 := hsz
                        simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                        omega
                      have hagree := pure_evalBin op a b
                      rw [hp] at hagree
                      have hd : t.nextVal < st.env.size := by
                        have h2 := hsz
                        simp only [List.length_cons] at h2
                        omega
                      -- tail correspondence after the two pops
                      have hcorrTail : corr st.env tl2 tl := by
                        constructor
                        · have h1 := hcorr.1
                          rw [hs] at h1
                          simp only [List.length_cons] at h1 ⊢
                          omega
                        · intro p hp
                          have hidx : p + 2 < (Wasm.Value.i32 b :: Wasm.Value.i32 a :: tl).length := by
                            simp only [List.length_cons]
                            omega
                          have h := hcorr.2 (p + 2) hidx
                          rw [hs] at h
                          simpa only [List.getD_cons_succ] using h
                      have hneAll : ∀ id ∈ tl2, id ≠ t.nextVal := by
                        intro id hm hc
                        have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                        simp only [Smir.ValId] at hlt hc
                        exact Nat.lt_irrefl _ (hc ▸ hlt)
                      have hcorr1 : corr (st.env.set! t.nextVal (.i32 r)) (t.nextVal :: tl2)
                          (.i32 r :: tl) :=
                        corr_update st.env t.nextVal (.i32 r) (.i32 r) rfl hd hneAll hcorrTail
                      obtain ⟨st', emitted, hcur, hex, hszz, hmemkeep, hmem, hnv', hcorr'⟩ :=
                        ih f t1 ⟨st.env.set! t.nextVal (.i32 r), st.mem⟩ (.i32 r :: tl) vs' t' hf'
                          (by simp only [Array.size_set!]; exact hsz')
                          (by intro id hid
                              rw [hstk] at hid
                              simp only [List.mem_cons] at hid
                              rcases hid with hc | hm
                              · have hg : (id : Nat) < (t1.nextVal : Nat) := by
                                  simp only [Smir.ValId] at id hc hnv ⊢
                                  omega
                                exact hg
                              · have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                                have hg : (id : Nat) < (t1.nextVal : Nat) := by
                                  simp only [Smir.ValId] at hlt hnv ⊢
                                  omega
                                exact hg)
                          hcorr1 htp hev
                      refine ⟨st',
                        Smir.Instr.bin (transBinOp op) x y t.nextVal :: emitted,
                        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [hcur, hcur']
                        simp [Array.toList_push, List.cons_append, List.append_assoc]
                      · show execFrom st
                          (Smir.Instr.bin (transBinOp op) x y t.nextVal :: emitted)
                          = .ok st'
                        simp only [execFrom]
                        have hstep : Smir.stepInstr st
                              (Smir.Instr.bin (transBinOp op) x y t.nextVal)
                            = .ok ⟨st.env.set! t.nextVal (.i32 r), st.mem⟩ := by
                          have hxg : st.env[x]! = st.env[x] := by
                            rw [Array.getElem!_eq_getD]
                            have hg := Array.getElem_eq_getD
                              (α := Smir.Value) (default : Smir.Value) (h := hxb)
                            rw [hg]
                          have hvg : st.env[y]! = st.env[y] := by
                            rw [Array.getElem!_eq_getD]
                            have hg := Array.getElem_eq_getD
                              (α := Smir.Value) (default : Smir.Value) (h := hyb)
                            rw [hg]
                          have hvx : st.env[x]? = some (Smir.Value.i32 a) := by
                            rw [Array.getElem?_eq_getElem hxb, ← hxg, hx]
                          have hvy : st.env[y]? = some (Smir.Value.i32 b) := by
                            rw [Array.getElem?_eq_getElem hyb, ← hvg, hy]
                          simp only [Smir.stepInstr, hvx, hvy]
                          rw [hagree]
                        rw [hstep]
                        exact hex
                      · simp only [Array.size_set!] at hszz; exact hszz
                      · exact hmemkeep
                      · exact hmem
                      · have hnv2 := transPure_nextVal f t1 rest t' htp
                        rw [hnv] at hnv2
                        simp only [List.length_cons]
                        omega
                      · exact hcorr'
      | i32Eqz =>
        -- evalPure's vs-shape match forces vs = .i32 w :: tl
        cases vs with
        | nil => simp [evalPure] at hev
        | cons v tl =>
          cases v with
          | i64 _ => simp [evalPure] at hev
          | funcref _ => simp [evalPure] at hev
          | externref _ => simp [evalPure] at hev
          | i32 w =>
            have hlen := hcorr.1
            simp only [List.length_cons] at hlen
            cases hs : t.stack with
            | nil => rw [hs] at hlen; simp at hlen
            | cons x tl2 =>
              -- goInstr pops one, pushes one
              let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: tl2, cur := t.cur.push (Smir.Instr.eqz x t.nextVal) }
              have hgo : goInstr t .i32Eqz = some t1 := by
                simp only [goInstr, hs]
                rfl
              have hnv : t1.nextVal = t.nextVal + 1 := rfl
              have hstk : t1.stack = t.nextVal :: tl2 := rfl
              have hcur' : t1.cur = t.cur.push (Smir.Instr.eqz x t.nextVal) := rfl
              simp only [transPure, hgo] at htp
              rw [evalPure] at hev
              have hts : ∀ id ∈ tl2, id ∈ t.stack := by
                intro id hm
                rw [hs]
                exact List.mem_cons_of_mem _ hm
              have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
                rw [hnv]
                have h2 := hsz
                simp only [List.length_cons] at h2
                omega
              have hx : st.env[x]! = Smir.Value.i32 w := by
                have h0 := hcorr.2 0 (by simp)
                rw [hs] at h0
                simp only [List.getD_cons_zero, toSmirVal] at h0
                exact h0
              have hxb : (x : Nat) < st.env.size := by
                have hst : (x : Nat) < (t.nextVal : Nat) := hstack x (by rw [hs]; simp)
                have h2 := hsz
                simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                omega
              have hd : t.nextVal < st.env.size := by
                have h2 := hsz
                simp only [List.length_cons] at h2
                omega
              have hcorrTail : corr st.env tl2 tl := by
                constructor
                · have h1 := hcorr.1
                  rw [hs] at h1
                  simp only [List.length_cons] at h1 ⊢
                  omega
                · intro p hp
                  have hidx : p + 1 < (Wasm.Value.i32 w :: tl).length := by
                    simp only [List.length_cons]
                    omega
                  have h := hcorr.2 (p + 1) hidx
                  rw [hs] at h
                  simpa only [List.getD_cons_succ] using h
              have hneAll : ∀ id ∈ tl2, id ≠ t.nextVal := by
                intro id hm hc
                have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                simp only [Smir.ValId] at hlt hc
                exact Nat.lt_irrefl _ (hc ▸ hlt)
              have hcorr1 : corr (st.env.set! t.nextVal (.i32 (if w == 0 then 1 else 0)))
                  (t.nextVal :: tl2) (.i32 (if w == 0 then 1 else 0) :: tl) :=
                corr_update st.env t.nextVal (.i32 (if w == 0 then 1 else 0))
                  (.i32 (if w == 0 then 1 else 0)) rfl hd hneAll hcorrTail
              obtain ⟨st', emitted, hcur, hex, hszz, hmemkeep, hmem, hnv', hcorr'⟩ :=
                ih f t1 ⟨st.env.set! t.nextVal (.i32 (if w == 0 then 1 else 0)), st.mem⟩
                  (.i32 (if w == 0 then 1 else 0) :: tl) vs' t' hf'
                  (by simp only [Array.size_set!]; exact hsz')
                  (by intro id hid
                      rw [hstk] at hid
                      simp only [List.mem_cons] at hid
                      rcases hid with hc | hm
                      · have hg : (id : Nat) < (t1.nextVal : Nat) := by
                          simp only [Smir.ValId] at id hc hnv ⊢
                          omega
                        exact hg
                      · have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                        have hg : (id : Nat) < (t1.nextVal : Nat) := by
                          simp only [Smir.ValId] at hlt hnv ⊢
                          omega
                        exact hg)
                  hcorr1 htp hev
              refine ⟨st', Smir.Instr.eqz x t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hcur, hcur']
                simp [Array.toList_push, List.cons_append, List.append_assoc]
              · show execFrom st (Smir.Instr.eqz x t.nextVal :: emitted) = .ok st'
                simp only [execFrom]
                have hstep : Smir.stepInstr st (Smir.Instr.eqz x t.nextVal)
                    = .ok ⟨st.env.set! t.nextVal (.i32 (if w == 0 then 1 else 0)), st.mem⟩ := by
                  have hxg : st.env[x]! = st.env[x] := by
                    rw [Array.getElem!_eq_getD]
                    have hg := Array.getElem_eq_getD
                      (α := Smir.Value) (default : Smir.Value) (h := hxb)
                    rw [hg]
                  have hvx : st.env[x]? = some (Smir.Value.i32 w) := by
                    rw [Array.getElem?_eq_getElem hxb, ← hxg, hx]
                  simp only [Smir.stepInstr, hvx]
                rw [hstep]
                exact hex
              · simp only [Array.size_set!] at hszz; exact hszz
              · exact hmemkeep
              · exact hmem
              · have hnv2 := transPure_nextVal f t1 rest t' htp
                rw [hnv] at hnv2
                simp only [List.length_cons]
                omega
              · exact hcorr'
      | _ => simp [evalPure] at hev

end Revold.Theorems.StraightLine
