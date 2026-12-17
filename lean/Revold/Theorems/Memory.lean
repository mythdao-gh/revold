/-
Revold Theorems: preservation for the memory fragment.

Extends the straight-line pure core (Theorems/StraightLine) with memory
operations (`i32.load`/`i32.store`). `evalPureM` is the L0-level
stack+memory semantics; translation goes through the same `FromWasm.goInstr`
(the straight-line `transPure` of Theorems/StraightLine, which already
handles load/store); execution uses `StraightLine.execFrom` directly (it
threads the full `Smir.St` including memory). The correspondence `corrM`
is `corr` plus *memory equality* — the SMIR memory is identical to the L0
memory after every step.

Scope (honest, v1): i32 values on the stack, i32 loads/stores, no trapping
binops inside the memory fragment (trapping ops compose via the L0 trap
convention in a later extension). Loads/stores trap `outOfBounds`
identically on both sides, so the theorem's L0-side hypothesis rules out
traps: we state preservation for the non-trapping runs.
-/
module

public import Revold.Wasm.Exec
public import Revold.Smir.Exec
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine

set_option autoImplicit false

namespace Revold.Theorems.Memory

open Revold.Smir.FromWasm
open Revold.Theorems.StraightLine (toSmirVal corr execFrom pureBin corr_update pure_evalBin)

/-! ## The memory fragment's L0 semantics -/

/-- Stack+memory semantics of the straight-line fragment including loads
and stores. Mirrors L0 `evalSeq`'s load/store arms exactly (i32 stack
values; the same out-of-bounds check `ea + 4 ≤ mem.size`; store coerces
the popped value the same way L0 does). Returns `none` on a trap-shaped
state (underflow, OOB, or a non-memory refusal), so the theorem's L0 side
is "the fragment ran to completion without trapping". -/
@[expose] public def evalPureM :
    List Wasm.Instr → ByteArray → List Wasm.Value → Option (List Wasm.Value × ByteArray)
  | [], mem, vs => some (vs, mem)
  | .i32Const v :: rest, mem, vs => evalPureM rest mem (.i32 v :: vs)
  | .i32Bin op :: rest, mem, vs =>
    match vs with
    | .i32 b :: .i32 a :: tl =>
      match pureBin op a b with
      | some r => evalPureM rest mem (.i32 r :: tl)
      | none => none
    | _ => none
  | .i32Eqz :: rest, mem, vs =>
    match vs with
    | .i32 v :: tl => evalPureM rest mem (.i32 (if v == 0 then 1 else 0) :: tl)
    | _ => none
  | .i32Load offset :: rest, mem, vs =>
    match vs with
    | .i32 a :: tl =>
      let ea := a.toNat + offset
      if ea + 4 ≤ mem.size then
        evalPureM rest mem (.i32 (Revold.Wasm.readU32Le mem ea) :: tl)
      else none
    | _ => none
  | .i32Store offset :: rest, mem, vs =>
    match vs with
    | .i32 v :: .i32 a :: tl =>
      let ea := a.toNat + offset
      if ea + 4 ≤ mem.size then
        evalPureM rest (Revold.Wasm.writeU32Le mem ea v) tl
      else none
    | _ => none
  | _ :: _, _, _ => none

/-! ## Correspondence -/

/-- Full correspondence for the memory fragment: env slots ↔ stack ids
(the `corr` invariant) AND SMIR memory identical to the L0 memory. -/
public abbrev corrM (env : Array Smir.Value) (smir : ByteArray)
    (ids : List Smir.ValId) (vs : List Wasm.Value) (m0 : ByteArray) :=
  corr env ids vs ∧ smir == m0

/-- ByteArray BEq reflects equality (via the underlying Array). -/
public theorem memEq_of_beq (a b : ByteArray) (h : (a == b) = true) : a = b := by
  have hd : (a.data == b.data) = true := h
  simp only [beq_iff_eq] at hd
  exact ByteArray.ext hd

/-- ByteArray BEq is reflexive. -/
theorem memBeq_self (a : ByteArray) : (a == a) = true := by
  show ByteArray.beq a a = true
  simp only [ByteArray.beq]
  exact beq_self_eq_true a.data

/-! ## Per-construct lemmas -/

/-- The load step: SMIR's `load` with the address operand pre-bound to
`a` computes exactly the L0 load semantics. -/
theorem load_step_agree (mem : ByteArray) (env : Array Smir.Value)
    (offset : Nat) (addr dst : Smir.ValId) (a : UInt32)
    (haddr : addr < env.size)
    (hval : env[addr]! = Smir.Value.i32 a)
    (hoob : a.toNat + offset + 4 ≤ mem.size) :
    Smir.stepInstr ⟨env, mem⟩ (Smir.Instr.load offset addr dst)
      = .ok ⟨env.set! dst (.i32 (Revold.Wasm.readU32Le mem (a.toNat + offset))), mem⟩ := by
  have hxg : env[addr]! = env[addr] := by
    rw [Array.getElem!_eq_getD]
    have hg := Array.getElem_eq_getD
      (α := Smir.Value) (default : Smir.Value) (h := haddr)
    rw [hg]
  have hvx : env[addr]? = some (.i32 a) := by
    rw [Array.getElem?_eq_getElem haddr, ← hxg, hval]
  simp only [Smir.stepInstr, hvx]
  simp only [hoob, ite_true]
  rfl

/-- The store step: SMIR's `store` with both operands pre-bound computes
exactly the L0 store semantics (i32 value stored directly). -/
theorem store_step_agree (mem : ByteArray) (env : Array Smir.Value)
    (offset : Nat) (addr src : Smir.ValId) (a v : UInt32)
    (haddr : addr < env.size) (hsrc : src < env.size)
    (hvala : env[addr]! = Smir.Value.i32 a)
    (hvalv : env[src]! = Smir.Value.i32 v)
    (hoob : a.toNat + offset + 4 ≤ mem.size) :
    Smir.stepInstr ⟨env, mem⟩ (Smir.Instr.store offset addr src)
      = .ok ⟨env, Revold.Wasm.writeU32Le mem (a.toNat + offset) v⟩ := by
  have hxg1 : env[addr]! = env[addr] := by
    rw [Array.getElem!_eq_getD]
    have hg := Array.getElem_eq_getD
      (α := Smir.Value) (default : Smir.Value) (h := haddr)
    rw [hg]
  have hxg2 : env[src]! = env[src] := by
    rw [Array.getElem!_eq_getD]
    have hg := Array.getElem_eq_getD
      (α := Smir.Value) (default : Smir.Value) (h := hsrc)
    rw [hg]
  have hva : env[addr]? = some (.i32 a) := by
    rw [Array.getElem?_eq_getElem haddr, ← hxg1, hvala]
  have hvs : env[src]? = some (.i32 v) := by
    rw [Array.getElem?_eq_getElem hsrc, ← hxg2, hvalv]
  simp only [Smir.stepInstr, hva, hvs]
  simp only [hoob, ite_true]
  rfl

/-! ## The memory-fragment preservation theorem -/

/-- Preservation for the straight-line fragment with memory operations:
whenever the L0 stack+memory semantics (`evalPureM`) completes without
trapping, the SMIR execution of the translated instructions reaches an
environment in which the translated stack ids hold the same values AND
the SMIR memory equals the L0 memory. -/
public theorem transPureM_sound :
    ∀ (ins : List Wasm.Instr) (fuel : Nat) (t : T)
        (st : Smir.St) (vs : List Wasm.Value) (vs' : List Wasm.Value)
        (mem' mem'' : ByteArray) (t' : T),
    fuel ≥ ins.length + 1 →
    st.env.size ≥ t.nextVal + ins.length →
    (∀ id ∈ t.stack, id < t.nextVal) →
    corrM st.env st.mem t.stack vs mem' →
    StraightLine.transPure fuel t ins = some t' →
    evalPureM ins mem' vs = some (vs', mem'') →
    ∃ st'' emitted,
      t'.cur.toList = t.cur.toList ++ emitted ∧
      execFrom st emitted = .ok st'' ∧
      st''.env.size = st.env.size ∧
      (∀ id ∈ t'.stack, id < t'.nextVal) ∧
      t'.nextVal ≥ t.nextVal + ins.length ∧
      corrM st''.env st''.mem t'.stack vs' mem'' := by
  intro ins
  induction ins with
  | nil =>
    intro fuel t st vs vs' mem' mem'' t' _fuel _hsz _hstack hcorrM htp hev
    cases fuel with
    | zero => simp [StraightLine.transPure] at htp
    | succ f =>
      simp only [StraightLine.transPure] at htp
      injection htp with htp'
      subst htp'
      rw [evalPureM] at hev
      simp at hev
      obtain ⟨rfl, rfl⟩ := hev
      refine ⟨st, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp only [execFrom]
      · rfl
      · exact _hstack
      · simp
      · -- corrM: same env corr, and st.mem == mem' (both sides of the
        -- memory-equality conjunct are this state's own memory)
        exact hcorrM
  | cons i rest ih =>
    intro fuel t st vs vs' mem' mem'' t' hfuel hsz hstack hcorrM htp hev
    cases fuel with
    | zero => simp [StraightLine.transPure] at htp
    | succ f =>
      have hf' : f ≥ rest.length + 1 := by
        have h2 := hfuel
        simp only [List.length_cons] at h2
        omega
      cases i with
      | i32Const v =>
        let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack, cur := t.cur.push (Smir.Instr.const32 v t.nextVal) }
        have hgo : goInstr t (.i32Const v) = some t1 := rfl
        have hnv : t1.nextVal = t.nextVal + 1 := rfl
        have hstk : t1.stack = t.nextVal :: t.stack := rfl
        have hcur' : t1.cur = t.cur.push (Smir.Instr.const32 v t.nextVal) := rfl
        simp only [StraightLine.transPure, hgo] at htp
        rw [evalPureM] at hev
        have hdstLt : t.nextVal < st.env.size := by
          have h2 := hsz
          simp only [List.length_cons] at h2
          omega
        have hneAll : ∀ id ∈ t.stack, id ≠ t.nextVal := by
          intro id hm hc
          have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id hm
          simp only [Smir.ValId] at hlt hc
          exact Nat.lt_irrefl _ (hc ▸ hlt)
        have hcorr1 : corrM (st.env.set! t.nextVal (Smir.Value.i32 v)) st.mem
            (t.nextVal :: t.stack) (Wasm.Value.i32 v :: vs) mem' :=
          ⟨corr_update st.env t.nextVal (Wasm.Value.i32 v) (Smir.Value.i32 v)
            (by simp [toSmirVal]) hdstLt hneAll hcorrM.1, hcorrM.2⟩
        have hstep : Smir.stepInstr st (Smir.Instr.const32 v t.nextVal)
            = .ok ⟨st.env.set! t.nextVal (Smir.Value.i32 v), st.mem⟩ := by
          simp only [Smir.stepInstr]
        have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
          rw [hnv]
          have h2 := hsz
          simp only [List.length_cons] at h2
          omega
        obtain ⟨st2, emitted, hcur, hex, hszz, hmem, hnv', hcorr'⟩ :=
          ih f t1 ⟨st.env.set! t.nextVal (Smir.Value.i32 v), st.mem⟩
            (Wasm.Value.i32 v :: vs) vs' mem' mem'' t' hf'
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
        refine ⟨st2, Smir.Instr.const32 v t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcur, hcur']
          simp [Array.toList_push, List.cons_append, List.append_assoc]
        · simp only [execFrom, hstep]
          exact hex
        · simp only [Array.size_set!] at hszz; exact hszz
        · exact hmem
        · have hnv2 := StraightLine.transPure_nextVal f t1 rest t' htp
          rw [hnv] at hnv2
          simp only [List.length_cons]
          omega
        · exact hcorr'
      | i32Bin op =>
        -- evalPureM's vs-shape match forces vs = .i32 b :: .i32 a :: tl
        cases vs with
        | nil => simp [evalPureM] at hev
        | cons b' vs'' =>
          cases b' with
          | i64 _ => simp [evalPureM] at hev
          | funcref _ => simp [evalPureM] at hev
          | externref _ => simp [evalPureM] at hev
          | i32 b =>
            cases vs'' with
            | nil => simp [evalPureM] at hev
            | cons a' tl =>
              cases a' with
              | i64 _ => simp [evalPureM] at hev
              | funcref _ => simp [evalPureM] at hev
              | externref _ => simp [evalPureM] at hev
              | i32 a =>
                cases hp : pureBin op a b with
                | none => rw [evalPureM, hp] at hev; simp at hev
                | some r =>
                  cases hs : t.stack with
                  | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
                  | cons y tl' =>
                    cases tl' with
                    | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
                    | cons x tl2 =>
                      let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: tl2, cur := t.cur.push (Smir.Instr.bin (transBinOp op) x y t.nextVal) }
                      have hgo : goInstr t (.i32Bin op) = some t1 := by
                        simp only [goInstr, hs]
                        rfl
                      have hnv : t1.nextVal = t.nextVal + 1 := rfl
                      have hstk : t1.stack = t.nextVal :: tl2 := rfl
                      have hcur' : t1.cur = t.cur.push (Smir.Instr.bin (transBinOp op) x y t.nextVal) := rfl
                      simp only [StraightLine.transPure, hgo] at htp
                      rw [evalPureM] at hev
                      rw [hp] at hev
                      have hts : ∀ id ∈ tl2, id ∈ t.stack := by
                        intro id hm
                        rw [hs]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
                      have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
                        rw [hnv]
                        have h2 := hsz
                        simp only [List.length_cons] at h2
                        omega
                      -- popped operands hold the right values (corr + stack shape)
                      have hy : st.env[y]! = Smir.Value.i32 b := by
                        have h0 := hcorrM.1.2 0 (by simp)
                        rw [hs] at h0
                        simpa only [List.getD_cons_zero, toSmirVal] using h0
                      have hx : st.env[x]! = Smir.Value.i32 a := by
                        have h1 := hcorrM.1.2 1 (by simp)
                        rw [hs] at h1
                        simpa only [List.getD_cons_succ, List.getD_cons_zero, toSmirVal] using h1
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
                      have hcorrTail : corr st.env tl2 tl := by
                        constructor
                        · have h1 := hcorrM.1.1
                          rw [hs] at h1
                          simp only [List.length_cons] at h1 ⊢
                          omega
                        · intro p hp'
                          have hidx : p + 2 < (Wasm.Value.i32 b :: Wasm.Value.i32 a :: tl).length := by
                            simp only [List.length_cons]
                            omega
                          have h := hcorrM.1.2 (p + 2) hidx
                          rw [hs] at h
                          simpa only [List.getD_cons_succ] using h
                      have hneAll : ∀ id ∈ tl2, id ≠ t.nextVal := by
                        intro id hm hc
                        have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                        simp only [Smir.ValId] at hlt hc
                        exact Nat.lt_irrefl _ (hc ▸ hlt)
                      have hcorr1 : corrM (st.env.set! t.nextVal (Smir.Value.i32 r)) st.mem
                          (t.nextVal :: tl2) (Wasm.Value.i32 r :: tl) mem' :=
                        ⟨corr_update st.env t.nextVal (Wasm.Value.i32 r) (Smir.Value.i32 r)
                          (by simp [toSmirVal]) hd hneAll hcorrTail, hcorrM.2⟩
                      have hstep : Smir.stepInstr st
                            (Smir.Instr.bin (transBinOp op) x y t.nextVal)
                          = .ok ⟨st.env.set! t.nextVal (Smir.Value.i32 r), st.mem⟩ := by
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
                      obtain ⟨st2, emitted, hcur, hex, hszz, hmem, hnv', hcorr'⟩ :=
                        ih f t1 ⟨st.env.set! t.nextVal (Smir.Value.i32 r), st.mem⟩
                          (Wasm.Value.i32 r :: tl) vs' mem' mem'' t' hf'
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
                      refine ⟨st2, Smir.Instr.bin (transBinOp op) x y t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [hcur, hcur']
                        simp [Array.toList_push, List.cons_append, List.append_assoc]
                      · show execFrom st (Smir.Instr.bin (transBinOp op) x y t.nextVal :: emitted) = .ok st2
                        simp only [execFrom]
                        rw [hstep]
                        exact hex
                      · simp only [Array.size_set!] at hszz; exact hszz
                      · exact hmem
                      · have hnv2 := StraightLine.transPure_nextVal f t1 rest t' htp
                        rw [hnv] at hnv2
                        simp only [List.length_cons]
                        omega
                      · exact hcorr'
      | i32Eqz =>
        cases vs with
        | nil => simp [evalPureM] at hev
        | cons v tl =>
          cases v with
          | i64 _ => simp [evalPureM] at hev
          | funcref _ => simp [evalPureM] at hev
          | externref _ => simp [evalPureM] at hev
          | i32 w =>
            cases hs : t.stack with
            | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
            | cons x tl2 =>
              let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: tl2, cur := t.cur.push (Smir.Instr.eqz x t.nextVal) }
              have hgo : goInstr t .i32Eqz = some t1 := by
                simp only [goInstr, hs]
                rfl
              have hnv : t1.nextVal = t.nextVal + 1 := rfl
              have hstk : t1.stack = t.nextVal :: tl2 := rfl
              have hcur' : t1.cur = t.cur.push (Smir.Instr.eqz x t.nextVal) := rfl
              simp only [StraightLine.transPure, hgo] at htp
              rw [evalPureM] at hev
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
                have h0 := hcorrM.1.2 0 (by simp)
                rw [hs] at h0
                simpa only [List.getD_cons_zero, toSmirVal] using h0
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
                · have h1 := hcorrM.1.1
                  rw [hs] at h1
                  simp only [List.length_cons] at h1 ⊢
                  omega
                · intro p hp'
                  have hidx : p + 1 < (Wasm.Value.i32 w :: tl).length := by
                    simp only [List.length_cons]
                    omega
                  have h := hcorrM.1.2 (p + 1) hidx
                  rw [hs] at h
                  simpa only [List.getD_cons_succ] using h
              have hneAll : ∀ id ∈ tl2, id ≠ t.nextVal := by
                intro id hm hc
                have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                simp only [Smir.ValId] at hlt hc
                exact Nat.lt_irrefl _ (hc ▸ hlt)
              have hcorr1 : corrM (st.env.set! t.nextVal (Smir.Value.i32 (if w == 0 then 1 else 0))) st.mem
                  (t.nextVal :: tl2) (Wasm.Value.i32 (if w == 0 then 1 else 0) :: tl) mem' :=
                ⟨corr_update st.env t.nextVal (Wasm.Value.i32 (if w == 0 then 1 else 0))
                  (Smir.Value.i32 (if w == 0 then 1 else 0)) (by simp [toSmirVal]) hd hneAll hcorrTail,
                  hcorrM.2⟩
              have hstep : Smir.stepInstr st (Smir.Instr.eqz x t.nextVal)
                  = .ok ⟨st.env.set! t.nextVal (Smir.Value.i32 (if w == 0 then 1 else 0)), st.mem⟩ := by
                have hxg : st.env[x]! = st.env[x] := by
                  rw [Array.getElem!_eq_getD]
                  have hg := Array.getElem_eq_getD
                    (α := Smir.Value) (default : Smir.Value) (h := hxb)
                  rw [hg]
                have hvx : st.env[x]? = some (Smir.Value.i32 w) := by
                  rw [Array.getElem?_eq_getElem hxb, ← hxg, hx]
                simp only [Smir.stepInstr, hvx]
              obtain ⟨st2, emitted, hcur, hex, hszz, hmem, hnv', hcorr'⟩ :=
                ih f t1 ⟨st.env.set! t.nextVal (Smir.Value.i32 (if w == 0 then 1 else 0)), st.mem⟩
                  (Wasm.Value.i32 (if w == 0 then 1 else 0) :: tl) vs' mem' mem'' t' hf'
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
              refine ⟨st2, Smir.Instr.eqz x t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hcur, hcur']
                simp [Array.toList_push, List.cons_append, List.append_assoc]
              · show execFrom st (Smir.Instr.eqz x t.nextVal :: emitted) = .ok st2
                simp only [execFrom]
                rw [hstep]
                exact hex
              · simp only [Array.size_set!] at hszz; exact hszz
              · exact hmem
              · have hnv2 := StraightLine.transPure_nextVal f t1 rest t' htp
                rw [hnv] at hnv2
                simp only [List.length_cons]
                omega
              · exact hcorr'
      | i32Load offset =>
        -- evalPureM forces vs = .i32 a :: tl with the OOB check passing
        cases vs with
        | nil => simp [evalPureM] at hev
        | cons v tl =>
          cases v with
          | i64 _ => simp [evalPureM] at hev
          | funcref _ => simp [evalPureM] at hev
          | externref _ => simp [evalPureM] at hev
          | i32 a =>
            simp only [evalPureM] at hev
            split at hev
            · next hoob =>
                -- SMIR memory equals the L0 memory (corrM.2): transport the
                -- L0-side facts (OOB bound, loaded value) onto st.mem
                have hmemEq : st.mem = mem' := memEq_of_beq st.mem mem' hcorrM.2
                rw [← hmemEq] at hoob hev
                cases hs : t.stack with
                | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
                | cons addr tl2 =>
                  let t1 : T := { t with nextVal := t.nextVal + 1, stack := t.nextVal :: tl2, cur := t.cur.push (Smir.Instr.load offset addr t.nextVal) }
                  have hgo : goInstr t (.i32Load offset) = some t1 := by
                    simp only [goInstr, hs]
                    rfl
                  have hnv : t1.nextVal = t.nextVal + 1 := rfl
                  have hstk : t1.stack = t.nextVal :: tl2 := rfl
                  have hcur' : t1.cur = t.cur.push (Smir.Instr.load offset addr t.nextVal) := rfl
                  simp only [StraightLine.transPure, hgo] at htp
                  have hts : ∀ id ∈ tl2, id ∈ t.stack := by
                    intro id hm
                    rw [hs]
                    exact List.mem_cons_of_mem _ hm
                  have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
                    rw [hnv]
                    have h2 := hsz
                    simp only [List.length_cons] at h2
                    omega
                  have haddrVal : st.env[addr]! = Smir.Value.i32 a := by
                    have h0 := hcorrM.1.2 0 (by simp)
                    rw [hs] at h0
                    simpa only [List.getD_cons_zero, toSmirVal] using h0
                  have haddrB : (addr : Nat) < st.env.size := by
                    have hst : (addr : Nat) < (t.nextVal : Nat) := hstack addr (by rw [hs]; simp)
                    have h2 := hsz
                    simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                    omega
                  have hd : t.nextVal < st.env.size := by
                    have h2 := hsz
                    simp only [List.length_cons] at h2
                    omega
                  have hcorrTail : corr st.env tl2 tl := by
                    constructor
                    · have h1 := hcorrM.1.1
                      rw [hs] at h1
                      simp only [List.length_cons] at h1 ⊢
                      omega
                    · intro p hp'
                      have hidx : p + 1 < (Wasm.Value.i32 a :: tl).length := by
                        simp only [List.length_cons]
                        omega
                      have h := hcorrM.1.2 (p + 1) hidx
                      rw [hs] at h
                      simpa only [List.getD_cons_succ] using h
                  have hneAll : ∀ id ∈ tl2, id ≠ t.nextVal := by
                    intro id hm hc
                    have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (hts id hm)
                    simp only [Smir.ValId] at hlt hc
                    exact Nat.lt_irrefl _ (hc ▸ hlt)
                  have hcorr1 : corrM (st.env.set! t.nextVal (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset))))
                      st.mem (t.nextVal :: tl2)
                      (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset)) :: tl) st.mem :=
                    ⟨corr_update st.env t.nextVal
                      (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset)))
                      (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset))) rfl hd hneAll hcorrTail,
                      memBeq_self st.mem⟩
                  have hstep := load_step_agree st.mem st.env offset addr t.nextVal a
                    haddrB haddrVal hoob
                  obtain ⟨st2, emitted, hcur, hex, hszz, hmem, hnv', hcorr'⟩ :=
                    ih f t1 ⟨st.env.set! t.nextVal (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset))), st.mem⟩
                      (.i32 (Revold.Wasm.readU32Le st.mem (a.toNat + offset)) :: tl) vs' st.mem mem'' t' hf'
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
                  refine ⟨st2, Smir.Instr.load offset addr t.nextVal :: emitted, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [hcur, hcur']
                    simp [Array.toList_push, List.cons_append, List.append_assoc]
                  · show execFrom st (Smir.Instr.load offset addr t.nextVal :: emitted) = .ok st2
                    simp only [execFrom]
                    rw [hstep]
                    exact hex
                  · simp only [Array.size_set!] at hszz; exact hszz
                  · exact hmem
                  · have hnv2 := StraightLine.transPure_nextVal f t1 rest t' htp
                    rw [hnv] at hnv2
                    simp only [List.length_cons]
                    omega
                  · exact hcorr'
            · simp at hev
      | i32Store offset =>
        -- evalPureM forces vs = .i32 v :: .i32 a :: tl with the OOB check passing
        cases vs with
        | nil => simp [evalPureM] at hev
        | cons v1 tl =>
          cases v1 with
          | i64 _ => simp [evalPureM] at hev
          | funcref _ => simp [evalPureM] at hev
          | externref _ => simp [evalPureM] at hev
          | i32 v =>
            cases tl with
            | nil => simp [evalPureM] at hev
            | cons a' tl2 =>
              cases a' with
              | i64 _ => simp [evalPureM] at hev
              | funcref _ => simp [evalPureM] at hev
              | externref _ => simp [evalPureM] at hev
              | i32 a =>
                simp only [evalPureM] at hev
                split at hev
                · next hoob =>
                    have hmemEq : st.mem = mem' := memEq_of_beq st.mem mem' hcorrM.2
                    rw [← hmemEq] at hoob hev
                    -- t.stack must be addr :: rest2 (two operands consumed)
                    cases hs : t.stack with
                    | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
                    | cons sv tl3 =>
                      cases tl3 with
                      | nil => rw [hs] at hcorrM; simp only [corrM, corr] at hcorrM; simp at hcorrM
                      | cons addr rest2 =>
                        -- stack shape: addr (value first-pushed = addr? no: WASM pushes
                        -- addr then value; stack top-first = v :: a :: tl matches
                        -- stack = valId :: addrId :: rest2) — here sv = value id, addr = addr id
                        let t1 : T := { t with nextVal := t.nextVal + 1, stack := rest2, cur := t.cur.push (Smir.Instr.store offset addr sv) }
                        have hgo : goInstr t (.i32Store offset) = some t1 := by
                          simp only [goInstr, hs]
                          rfl
                        have hnv : t1.nextVal = t.nextVal + 1 := rfl
                        have hstk : t1.stack = rest2 := rfl
                        have hcur' : t1.cur = t.cur.push (Smir.Instr.store offset addr sv) := rfl
                        simp only [StraightLine.transPure, hgo] at htp
                        have hsz' : st.env.size ≥ t1.nextVal + rest.length := by
                          rw [hnv]
                          have h2 := hsz
                          simp only [List.length_cons] at h2
                          omega
                        have haddrVal : st.env[addr]! = Smir.Value.i32 a := by
                          have h1 := hcorrM.1.2 1 (by simp)
                          rw [hs] at h1
                          simpa only [List.getD_cons_succ, List.getD_cons_zero, toSmirVal] using h1
                        have hsrcVal : st.env[sv]! = Smir.Value.i32 v := by
                          have h0 := hcorrM.1.2 0 (by simp)
                          rw [hs] at h0
                          simpa only [List.getD_cons_zero, toSmirVal] using h0
                        have haddrB : (addr : Nat) < st.env.size := by
                          have hst : (addr : Nat) < (t.nextVal : Nat) := hstack addr (by rw [hs]; simp)
                          have h2 := hsz
                          simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                          omega
                        have hsrcB : (sv : Nat) < st.env.size := by
                          have hst : (sv : Nat) < (t.nextVal : Nat) := hstack sv (by rw [hs]; simp)
                          have h2 := hsz
                          simp only [List.length_cons, Smir.ValId] at hst h2 ⊢
                          omega
                        -- tail correspondence: rest2 ↔ tl2
                        have hcorrTail : corr st.env rest2 tl2 := by
                          constructor
                          · have h1 := hcorrM.1.1
                            rw [hs] at h1
                            simp only [List.length_cons] at h1 ⊢
                            omega
                          · intro p hp'
                            have hidx : p + 2 < (Wasm.Value.i32 v :: Wasm.Value.i32 a :: tl2).length := by
                              simp only [List.length_cons]
                              omega
                            have h := hcorrM.1.2 (p + 2) hidx
                            rw [hs] at h
                            simpa only [List.getD_cons_succ] using h
                        have hcorr1 : corrM st.env
                            (Revold.Wasm.writeU32Le st.mem (a.toNat + offset) v)
                            rest2 tl2 (Revold.Wasm.writeU32Le st.mem (a.toNat + offset) v) := by
                          refine ⟨hcorrTail, ?_⟩
                          -- store wrote: SMIR mem = writeU32Le st.mem ea v; L0 mem = same
                          exact memBeq_self _
                        have hstep := store_step_agree st.mem st.env offset addr sv a v
                          haddrB hsrcB haddrVal hsrcVal hoob
                        obtain ⟨st2, emitted, hcur, hex, hszz, hmem, hnv', hcorr'⟩ :=
                          ih f t1 ⟨st.env, Revold.Wasm.writeU32Le st.mem (a.toNat + offset) v⟩
                            tl2 vs' (Revold.Wasm.writeU32Le st.mem (a.toNat + offset) v) mem'' t' hf'
                            hsz'
                            (by intro id hid
                                rw [hstk] at hid
                                have hlt : (id : Nat) < (t.nextVal : Nat) := hstack id (by rw [hs]; cases Nat.decEq id addr <;> cases Nat.decEq id sv <;> simp_all)
                                have hg : (id : Nat) < (t1.nextVal : Nat) := by
                                  simp only [Smir.ValId] at hlt hnv ⊢
                                  omega
                                exact hg)
                            hcorr1 htp hev
                        refine ⟨st2, Smir.Instr.store offset addr sv :: emitted, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · rw [hcur, hcur']
                          simp [Array.toList_push, List.cons_append, List.append_assoc]
                        · show execFrom st (Smir.Instr.store offset addr sv :: emitted) = .ok st2
                          simp only [execFrom]
                          rw [hstep]
                          exact hex
                        · exact hszz
                        · exact hmem
                        · have hnv2 := StraightLine.transPure_nextVal f t1 rest t' htp
                          rw [hnv] at hnv2
                          simp only [List.length_cons]
                          omega
                        · exact hcorr'
                · simp at hev
      | _ => simp [evalPureM] at hev

end Revold.Theorems.Memory
