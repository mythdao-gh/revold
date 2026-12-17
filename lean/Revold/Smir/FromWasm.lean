/-
Revold L1: the L0 (WebAssembly) → SMIR translation.

Translates stack-machine instruction sequences into SSA blocks. Structured
control (`block`/`loop`/`if_`) lowers to block boundaries and jumps; `br k`
targets are resolved through a label stack (innermost first): a `block`
label points at the after-block, a `loop` label at the loop header (the
back edge). Every translation function is `Option`-valued: `none` means a
translation *refusal*, never a miscompilation.

Termination: `goSeq` is fuel-bounded. Exceeding the fixed translation
budget is a refusal.

Refusals (documented, by design):
- `br`/`return_` must end their sequence (no dead code after).
- Block parameters stay empty. An explicit branch must reach its label
  with the label's original stack IDs. Multiple incoming edges must agree
  on the stack IDs; joins requiring distinct IDs are refused.
- `call`, `callIndirect`: currently refused by this translator.
- `loop` requires a static trip bound from `boundsSupply` (validation
  rejects unbounded back edges; the bound is an upper bound on iterations).
-/
module

public import Revold.Wasm.Module
public import Revold.Smir.Types

namespace Revold.Smir.FromWasm

set_option autoImplicit false

/-! ## Translation state -/

/-- Translation accumulator. Blocks are keyed by pre-allocated ids. -/
public structure T where
  /-- next fresh SSA value id -/
  nextVal : Nat := 0
  /-- next fresh block id (the initial block already owns id 0) -/
  nextBlock : Nat := 1
  /-- id of the block being built -/
  curId : Nat := 0
  /-- SSA values currently on the translation stack -/
  stack : List ValId := []
  /-- the block currently being built -/
  cur : Array Instr := #[]
  /-- whether the current block has been terminated already -/
  closed : Bool := false
  /-- finished blocks (id, block) — in close order -/
  done : List (Nat × Block) := []
  /-- Targets of explicit `br` instructions emitted so far -/
  branchTargets : List BlockId := []
  /-- static trip bounds, popped one per `loop` encountered -/
  boundsSupply : List Nat := []
  /-- loop bounds collected so far (reversed) -/
  loopBoundsRev : List (BlockId × Nat) := []

instance : Inhabited T := ⟨{}⟩

/-- Close the current block with a terminator. -/
@[expose] public def T.close (t : T) (term : Terminator) : T :=
  { t with
    cur := #[]
    closed := true
    done := (t.curId, { params := [], body := t.cur, term }) :: t.done }

/-- Start building the block with the given id. -/
@[expose] public def T.start (t : T) (id : Nat) : T :=
  { t with curId := id, cur := #[], closed := false }

/-- Pop the top operand. -/
@[expose] public def pop (stack : List ValId) : Option (ValId × List ValId) :=
  match stack with
  | v :: rest => some (v, rest)
  | [] => none

/-- Pop two operands; result is in push order `(first, second)`. -/
@[expose] public def pop2 (stack : List ValId) : Option (ValId × ValId × List ValId) :=
  match pop stack with
  | none => none
  | some (y, rest) =>
    match pop rest with
    | none => none
    | some (x, rest') => some (x, y, rest')

/-! ## Straight-line emission -/

/-- Map a Wasm `BinOp` to an SMIR `BinOp`. -/
@[expose] public def transBinOp (op : Wasm.BinOp) : BinOp :=
  match op with
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .divS => .divS true
  | .divU => .divU true
  | .remS => .remS true
  | .remU => .remU true
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .shl => .shl
  | .shrS => .shrS
  | .shrU => .shrU

/-- Translate one straight-line instruction; `none` = outside the subset. -/
@[expose] public def goInstr (t : T) (i : Wasm.Instr) : Option T :=
  match i with
  | .i32Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const32 v t.nextVal) }
  | .i64Const v =>
    some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: t.stack,
                  cur := t.cur.push (.const64 v t.nextVal) }
  | .i32Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.bin (transBinOp op) x y t.nextVal) }
  | .i64Bin op =>
    match pop2 t.stack with
    | none => none
    | some (x, y, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.bin64 (transBinOp op) x y t.nextVal) }
  | .i32Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.eqz x t.nextVal) }
  | .i64Eqz =>
    match pop t.stack with
    | none => none
    | some (x, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.eqz64 x t.nextVal) }
  | .i32Load offset =>
    match pop t.stack with
    | none => none
    | some (addr, rest) =>
      some { t with nextVal := t.nextVal + 1, stack := t.nextVal :: rest,
                    cur := t.cur.push (.load offset addr t.nextVal) }
  | .i32Store offset =>
    match pop2 t.stack with
    | none => none
    | some (addr, v, rest) =>
      -- stores bind no value but still allocate the slot id for
      -- uniformity: every translated instruction bumps the counter by
      -- exactly one, keeping the fuel/size bookkeeping uniform. The
      -- operands are consumed: the stack continues from `rest`.
      some { t with nextVal := t.nextVal + 1, stack := rest,
                    cur := t.cur.push (.store offset addr v) }
  | _ => none

/-! ## Control flow -/

/-- Fuel budget for `goSeq`: the maximum number of instruction-tree nodes
visited per function. Exceeding it is a translation *refusal*, not a
miscompilation (real compilers have resource limits too). -/
public def wasmFuelBudget : Nat := 1048576

/-- Explicit `br` edges must preserve these stack IDs. -/
public structure Label where
  target : BlockId
  stack : List ValId

/-- Pick the continuation stack. With empty block parameters, two live
predecessors must have identical stack IDs. A closed arm contributes no
fallthrough edge. -/
@[expose] public def mergeStacks (left right : Option (List ValId)) (fallback : List ValId) :
    Option (List ValId) :=
  match left, right with
  | some xs, some ys => if xs == ys then some xs else none
  | some xs, none | none, some xs => some xs
  | none, none => some fallback

@[expose] public def fallthroughStack (t : T) : Option (List ValId) :=
  if t.closed then none else some t.stack

/-- Every live predecessor of a successful empty-parameter join supplies
exactly the chosen stack. A closed predecessor has no such obligation. -/
public theorem mergeStacks_agree {left right : Option (List ValId)}
    {fallback joined : List ValId} (h : mergeStacks left right fallback = some joined) :
    (∀ xs, left = some xs → xs = joined) ∧ (∀ ys, right = some ys → ys = joined) := by
  cases left <;> cases right <;> simp only [mergeStacks] at h <;>
    first
    | cases h; simp
    | split at h
      · rename_i equal
        have eq := beq_iff_eq.mp equal
        cases h
        subst eq
        simp
      · contradiction

/-- The chosen join stack is one of the incoming stacks, or the fallback
if neither predecessor falls through. -/
public theorem mergeStacks_member {left right : Option (List ValId)}
    {fallback joined : List ValId} (h : mergeStacks left right fallback = some joined) :
    left = some joined ∨ right = some joined ∨ joined = fallback := by
  cases left <;> cases right <;> simp only [mergeStacks] at h <;>
    first | (cases h; simp) | (split at h <;> first | contradiction | (cases h; simp))

/-- Resolve an empty-parameter edge only if it preserves the operand IDs. -/
@[expose] public def tableTarget (labels : List Label) (stack : List ValId) (n : Nat) : Option BlockId := do
  let label ← labels[n]?
  if stack = label.stack then some label.target else none

public theorem tableTarget_spec {labels : List Label} {stack : List ValId} {n dst : Nat}
    (h : tableTarget labels stack n = some dst) :
    ∃ label, labels[n]? = some label ∧ label.stack = stack ∧ label.target = dst := by
  unfold tableTarget at h
  cases hl : labels[n]? with
  | none => simp [hl] at h
  | some label =>
    by_cases he : stack = label.stack
    · simp [hl, he] at h
      exact ⟨label, rfl, he.symm, h⟩
    · simp [hl, he] at h

/-- The table branch uses explicit default and indexed edges. -/
public structure TableEdges where
  targets : Array BlockId
  fallback : BlockId

@[expose] public def lowerTable (labels : List Label) (stack : List ValId)
    (targets : Array Nat) (fallback : Nat) : Option TableEdges := do
  let dst ← tableTarget labels stack fallback
  let lowered ← targets.toList.mapM (tableTarget labels stack)
  return ⟨lowered.toArray, dst⟩

private theorem indexed_mapM {f : Nat → Option BlockId} {xs : List Nat} {ys : List BlockId}
    (h : xs.mapM f = some ys) : ys.length = xs.length ∧ ∀ (i : Nat), ys[i]? = (xs[i]?).bind f := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨rfl, fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht] at h
      | some tail =>
        simp [hx, ht] at h
        subst ys
        obtain ⟨len, lookup⟩ := ih ht
        refine ⟨by simp [len], ?_⟩
        intro i
        cases i with
        | zero => exact hx.symm
        | succ i => exact lookup i

/-- Every selector chooses the lowering of its source label, including default. -/
public theorem lowerTable_select {labels : List Label} {stack : List ValId}
    {targets : Array Nat} {fallback : Nat} {edges : TableEdges}
    (h : lowerTable labels stack targets fallback = some edges) (i : Nat) :
    tableTarget labels stack (targets[i]?.getD fallback) = some (edges.targets[i]?.getD edges.fallback) ∧
      edges.targets[i]?.getD edges.fallback ∈ edges.fallback :: edges.targets.toList := by
  unfold lowerTable at h
  cases hd : tableTarget labels stack fallback with
  | none => simp [hd] at h
  | some dst =>
    cases hm : targets.toList.mapM (tableTarget labels stack) with
    | none => simp [hd, hm] at h
    | some lowered =>
      simp [hd, hm] at h
      subst edges
      obtain ⟨len, lookup⟩ := indexed_mapM hm
      have hs := lookup i
      have srcLook : targets.toList[i]? = targets[i]? := by simp
      have dstLook : lowered.toArray[i]? = lowered[i]? := by simp
      rw [srcLook] at hs
      dsimp only
      rw [dstLook]
      cases hi : targets[i]? with
      | none =>
        have empty : lowered[i]? = none := by simpa only [hi, Option.bind_none] using hs
        simpa only [hi, empty, Option.getD_none, List.mem_cons, true_or, and_true] using hd
      | some n =>
        have inside : i < targets.size := (Array.getElem_of_getElem? hi).1
        have room : i < lowered.length := by simpa [len] using inside
        have someLower := List.getElem?_eq_getElem room
        rw [someLower, hi] at hs
        change some lowered[i] = tableTarget labels stack n at hs
        refine ⟨?_, ?_⟩
        · simpa only [someLower, Option.getD_some] using hs.symm
        · rw [someLower]
          exact List.mem_cons_of_mem _ (List.mem_of_getElem? someLower)


@[expose] public def tableTerm (selector : ValId) (edges : TableEdges) : Terminator :=
  .switch selector edges.targets edges.fallback []

@[expose] public def closeTable (t : T) (selector : ValId) (stack : List ValId)
    (edges : TableEdges) : T :=
  ({t with stack := stack, branchTargets := (edges.fallback :: edges.targets.toList) ++ t.branchTargets}).close
    (tableTerm selector edges)

/-- Translate an instruction sequence.

`labels` is the label stack, innermost first. A `block` label targets its
exit, and a `loop` label targets its header. Each records the stack IDs
an explicit branch must supply, since branches do not bind parameters.

On normal completion (no `br`/`return_` at the end), the current block is
left open for the caller's fallthrough. If the sequence ended in a branch,
`closed` is set and the caller must start a fresh block. -/
@[expose] public def goSeq (fuel : Nat) (t : T) (labels : List Label)
    (ins : List Wasm.Instr) : Option T :=
  match fuel with
  | 0 => none
  | fuel'+1 =>
    match ins with
    | [] => some t
    | .block body :: rest =>
      let afterId := t.nextBlock
      match goSeq fuel' { t with nextBlock := afterId + 1 }
          (⟨afterId, t.stack⟩ :: labels) body.toList with
      | none => none
      | some t2 =>
        let branchStack := if t2.branchTargets.contains afterId then some t.stack else none
        match mergeStacks (fallthroughStack t2) branchStack t.stack with
        | none => none
        | some stack =>
          let t3 := if t2.closed then t2.start afterId
                    else (t2.close (.jmp afterId [])).start afterId
          goSeq fuel' { t3 with stack := stack } labels rest
    | .loop body :: rest =>
      match t.boundsSupply with
      | [] => none
      | bound :: supply =>
        let headerId := t.nextBlock
        let afterId := t.nextBlock + 1
        let t0 : T := { t with nextBlock := afterId + 1, boundsSupply := supply,
                               loopBoundsRev := (headerId, bound) :: t.loopBoundsRev }
        let t1 := (t0.close (.jmp headerId [])).start headerId
        match goSeq fuel' t1 (⟨headerId, t.stack⟩ :: labels) body.toList with
        | none => none
        | some t2 =>
          let t3 : T := if t2.closed then t2.start afterId
                        else (t2.close (.jmp afterId [])).start afterId
          goSeq fuel' t3 labels rest
    | .if_ tbody ebody :: rest =>
      match pop t.stack with
      | none => none
      | some (cond, stackRest) =>
        let thenId := t.nextBlock
        let elseId := t.nextBlock + 1
        let afterId := t.nextBlock + 2
        let t0 : T := { t with nextBlock := afterId + 1, stack := stackRest }
        let t1 := (t0.close (.brIf cond thenId [] elseId [])).start thenId
        let armLabels := ⟨afterId, stackRest⟩ :: labels
        match goSeq fuel' t1 armLabels tbody.toList with
        | none => none
        | some t2 =>
          let t3 : T := if t2.closed then t2.start elseId
                        else (t2.close (.jmp afterId [])).start elseId
          -- Compile the else arm from the incoming stack. Keep the SSA and
          -- block counters from the then arm so allocated IDs are distinct.
          match goSeq fuel' { t3 with stack := stackRest } armLabels ebody.toList with
          | none => none
          | some t4 =>
            match mergeStacks (fallthroughStack t2) (fallthroughStack t4) stackRest with
            | none => none
            | some stack =>
              if t4.branchTargets.contains afterId && stack != stackRest then none
              else
                let t5 := if t4.closed then t4.start afterId
                          else (t4.close (.jmp afterId [])).start afterId
                goSeq fuel' { t5 with stack := stack } labels rest
    | .br k :: rest =>
      match rest, labels[k]? with
      | [], some label =>
        if t.stack == label.stack then
          some ({ t with branchTargets := label.target :: t.branchTargets }.close (.jmp label.target []))
        else none
      | _, _ => none
    | .return_ :: rest =>
      match rest with
      | [] => some (t.close (.ret t.stack.reverse))
      | _ => none
    | .brTable targets fallback :: rest =>
      match rest, pop t.stack with
      | [], some (selector, stack) => (lowerTable labels stack targets fallback).map (closeTable t selector stack)
      | _, _ => none
    | .call _ :: _ => none
    | .callIndirect _ _ :: _ => none
    | instr :: rest =>
      match goInstr t instr with
      | none => none
      | some t1 => goSeq fuel' t1 labels rest

/-- On a linear head, the CFG emitter just appends one instruction. -/
public theorem goSeq_linear (fuel : Nat) (t : T) (labels : List Label)
    (i : Wasm.Instr) (rest : List Wasm.Instr) (hi : i.linear = true) :
    goSeq (fuel + 1) t labels (i :: rest) =
      match goInstr t i with
      | none => none
      | some t' => goSeq fuel t' labels rest := by
  cases i <;> simp only [Wasm.Instr.linear, Bool.false_eq_true] at hi <;> rw [goSeq] <;> first | rfl | simp

public theorem goSeq_nil (fuel : Nat) (t : T) (labels : List Label) :
    goSeq (fuel + 1) t labels [] = some t := by
  rw [goSeq]

public theorem goSeq_zero (t : T) (labels : List Label) (code : List Wasm.Instr) :
    goSeq 0 t labels code = none := by
  rw [goSeq]

public theorem goSeq_brTable_cases {f : Nat} {t u : T} {labels : List Label}
    {targets : Array Nat} {fallback : Nat} {rest : List Wasm.Instr}
    (h : goSeq (f+1) t labels (.brTable targets fallback :: rest) = some u) :
    ∃ selector stack edges, rest = [] ∧ t.stack = selector :: stack ∧
      lowerTable labels stack targets fallback = some edges ∧ u = closeTable t selector stack edges := by
  cases rest with
  | cons => simp [goSeq] at h
  | nil =>
    cases hs : t.stack with
    | nil => simp [goSeq, hs, pop] at h
    | cons selector stack =>
      cases hl : lowerTable labels stack targets fallback with
      | none => simp [goSeq, hs, pop, hl] at h
      | some edges =>
        simp [goSeq, hs, pop, hl] at h
        exact ⟨selector, stack, edges, rfl, rfl, hl, h.symm⟩

/-! ## Allocation invariants -/

/-- Linear emission advances the value counter without changing the CFG. -/
public theorem goInstr_allocation {t u : T} {i : Wasm.Instr} (h : goInstr t i = some u) :
    u.nextVal = t.nextVal + 1 ∧ u.nextBlock = t.nextBlock ∧ u.curId = t.curId ∧
    u.closed = t.closed ∧ u.done = t.done := by
  cases i <;> simp only [goInstr] at h <;>
    first | contradiction | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) |
      (split at h <;> first | contradiction | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))

/-- Linear emission only depends on the live stack and the destination
counter. Replay it in a fresh accumulator to recover the single emitted
instruction independently of the already emitted block prefix. -/
public theorem goInstr_isolate {t u : T} {i : Wasm.Instr} (h : goInstr t i = some u) :
    ∃ isolated op, goInstr { stack := t.stack, nextVal := t.nextVal } i = some isolated ∧
      isolated.cur = #[op] ∧ isolated.stack = u.stack ∧ u.cur = t.cur.push op ∧
      ((∀ id ∈ t.stack, id < t.nextVal) → ∀ id ∈ u.stack, id < u.nextVal) := by
  have pushLt {ids : List ValId} (sub : ∀ id ∈ ids, id ∈ t.stack)
      (fresh : ∀ id ∈ t.stack, id < t.nextVal) :
      ∀ id ∈ t.nextVal :: ids, id < t.nextVal + 1 := by
    intro id hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (fresh id (sub id hm))
  cases i with
  | i32Const | i64Const =>
    cases h
    exact ⟨_, _, rfl, rfl, rfl, rfl, pushLt (fun _ m => m)⟩
  | i32Eqz | i64Eqz | i32Load =>
    cases hs : t.stack with
    | nil => simp [goInstr, hs, pop] at h
    | cons a tl =>
      simp only [goInstr, hs, pop, Option.some.injEq] at h
      subst u
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      rotate_left 2
      · simp only [goInstr, pop]; rfl
      · rfl
      · rfl
      · rfl
      · intro fresh
        exact pushLt (fun _ hm => hs ▸ List.mem_cons_of_mem a hm) (fun id hm => fresh id (hs ▸ hm))
  | i32Bin | i64Bin | i32Store =>
    cases hs : t.stack with
    | nil => simp [goInstr, hs, pop2, pop] at h
    | cons b tl =>
      cases tl with
      | nil => simp [goInstr, hs, pop2, pop] at h
      | cons a tail =>
        simp only [goInstr, hs, pop2, pop, Option.some.injEq] at h
        subst u
        have sub : ∀ id ∈ tail, id ∈ t.stack := fun id hm =>
          hs ▸ List.mem_cons_of_mem b (List.mem_cons_of_mem a hm)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        rotate_left 2
        · simp only [goInstr, pop2, pop]; rfl
        · rfl
        · rfl
        · rfl
        · intro fresh
          have hf : ∀ id ∈ t.stack, id < t.nextVal := fun id hm => fresh id (hs ▸ hm)
          first | exact pushLt sub hf | exact fun id hm => Nat.lt_succ_of_lt (hf id (sub id hm))
  | _ => simp [goInstr] at h

/-- IDs already reserved when starting a sequence never get reallocated.
This relation includes both value IDs and block IDs. -/
@[expose] public def AllocationLe (t u : T) : Prop :=
  t.nextVal ≤ u.nextVal ∧ t.nextBlock ≤ u.nextBlock

private theorem AllocationLe.refl (t : T) : AllocationLe t t := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem AllocationLe.trans {t u v : T}
    (a : AllocationLe t u) (b : AllocationLe u v) : AllocationLe t v :=
  ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩

private theorem AllocationLe.start_join (t : T) (dst : Nat) :
    AllocationLe t (if t.closed then t.start dst else (t.close (.jmp dst [])).start dst) := by
  split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- A successful emission can only advance the supply of fresh IDs. -/
public theorem goSeq_allocation (fuel : Nat) (t u : T) (labels : List Label)
    (code : List Wasm.Instr) (h : goSeq fuel t labels code = some u) : AllocationLe t u := by
  induction fuel generalizing t u labels code with
  | zero => rw [goSeq_zero] at h; contradiction
  | succ f ih =>
    cases code with
    | nil =>
      rw [goSeq_nil] at h
      cases h
      exact AllocationLe.refl _
    | cons i rest =>
      by_cases linear : i.linear = true
      · rw [goSeq_linear _ _ _ _ _ linear] at h
        split at h
        · contradiction
        · next t1 h1 =>
          obtain ⟨hv, hb, _, _, _⟩ := goInstr_allocation h1
          have ht : AllocationLe t t1 := ⟨hv ▸ Nat.le_succ _, hb ▸ Nat.le_refl _⟩
          exact ht.trans (ih _ _ _ _ h)
      · cases i <;> try simp [Wasm.Instr.linear] at linear
        case block body =>
          rw [goSeq] at h
          dsimp only at h
          split at h
          · contradiction
          · next t2 h2 =>
            split at h
            · contradiction
            · next stack hs =>
              let t3 := if t2.closed then t2.start t.nextBlock
                        else (t2.close (.jmp t.nextBlock [])).start t.nextBlock
              have ha : AllocationLe t {t with nextBlock := t.nextBlock + 1} :=
                ⟨Nat.le_refl _, Nat.le_succ _⟩
              have hb := ih _ _ _ _ h2
              have hc : AllocationLe t2 {t3 with stack := stack} := AllocationLe.start_join _ _
              exact (ha.trans hb).trans (hc.trans (ih _ _ _ _ h))
        case loop body =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next bound supply hs =>
            dsimp only at h
            split at h
            · contradiction
            · next t2 h2 =>
              have hb := ih _ _ _ _ h2
              apply AllocationLe.trans _ (AllocationLe.trans hb
                (AllocationLe.trans (AllocationLe.start_join t2 (t.nextBlock + 1)) (ih _ _ _ _ h)))
              exact ⟨Nat.le_refl _, Nat.le_add_right t.nextBlock 2⟩
        case if_ yes no =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next cond incoming hc =>
            dsimp only at h
            split at h
            · contradiction
            · next t2 h2 =>
              split at h
              · contradiction
              · next t4 h4 =>
                split at h
                · contradiction
                · next stack hm =>
                  split at h
                  · contradiction
                  · have hb := ih _ _ _ _ h2
                    have hd := ih _ _ _ _ h4
                    have hf := ih _ _ _ _ h
                    refine AllocationLe.trans ?_ (AllocationLe.trans hb
                      (AllocationLe.trans ?_ (AllocationLe.trans hd (AllocationLe.trans ?_ hf))))
                    · exact ⟨Nat.le_refl _, Nat.le_add_right t.nextBlock 3⟩
                    · unfold AllocationLe
                      split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                    · exact AllocationLe.start_join t4 (t.nextBlock + 2)
        case br k =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            cases hl : labels[k]? with
            | none => simp [goSeq, hl] at h
            | some label =>
              by_cases he : (t.stack == label.stack) = true
              · simp only [goSeq, hl, he, ite_true, Option.some.injEq] at h
                subst u
                exact AllocationLe.refl _
              · simp [goSeq, hl, he] at h
        case return_ =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil => rw [goSeq] at h; cases h; exact AllocationLe.refl _
        case call => rw [goSeq] at h; contradiction
        case callIndirect => rw [goSeq] at h; contradiction
        case brTable =>
          obtain ⟨_, _, _, _, _, _, rfl⟩ := goSeq_brTable_cases h
          exact AllocationLe.refl _

private def DoneAt (t : T) (id : BlockId) : Prop := id ∈ t.done.map Prod.fst

/-- The finished blocks occupy distinct allocated IDs. An open block owns
an allocated ID distinct from every finished block. -/
public structure BlockAllocation (t : T) : Prop where
  unique : (t.done.map Prod.fst).Nodup
  allocated : ∀ id ∈ t.done.map Prod.fst, id < t.nextBlock
  current : t.curId < t.nextBlock
  fresh : t.closed = false → t.curId ∉ t.done.map Prod.fst

/-- A sequence may finish its incoming block and newly allocated blocks,
but must leave all other reserved IDs available for its caller. -/
private def Reserved (t : T) (id : BlockId) : Prop :=
  id < t.nextBlock ∧ id ≠ t.curId ∧ ¬ DoneAt t id

private def LeavesReserved (t u : T) : Prop := ∀ id, Reserved t id → Reserved u id

private theorem LeavesReserved.trans {t u v : T} (h : LeavesReserved t u)
    (h' : LeavesReserved u v) : LeavesReserved t v := fun id free => h' id (h id free)

private theorem BlockAllocation.newSlot {t : T} (h : BlockAllocation t) (extra off : Nat)
    (lt : off < extra) : Reserved { t with nextBlock := t.nextBlock + extra } (t.nextBlock + off) :=
  ⟨Nat.add_lt_add_left lt _,
    fun eq => Nat.not_le_of_lt h.current (eq ▸ Nat.le_add_right _ _),
    fun mem => Nat.not_le_of_lt (h.allocated _ mem) (Nat.le_add_right _ _)⟩

private theorem reserve_keeps (t : T) (extra : Nat) :
    LeavesReserved t { t with nextBlock := t.nextBlock + extra } :=
  fun _ h => ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _), h.2⟩

private theorem BlockAllocation.close {t : T} (h : BlockAllocation t)
    (openBlock : t.closed = false) (term : Terminator) : BlockAllocation (t.close term) where
  unique := List.nodup_cons.mpr ⟨h.fresh openBlock, h.unique⟩
  allocated := by
    intro id hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.current
    · exact h.allocated id hm
  current := h.current
  fresh := by intro e; contradiction

private theorem BlockAllocation.start {t : T} {id : BlockId} (h : BlockAllocation t)
    (room : id < t.nextBlock) (absent : ¬ DoneAt t id) : BlockAllocation (t.start id) :=
  ⟨h.unique, h.allocated, room, fun _ => absent⟩

private theorem BlockAllocation.reserve {t : T} (h : BlockAllocation t) (extra : Nat) :
    BlockAllocation { t with nextBlock := t.nextBlock + extra } :=
  ⟨h.unique, fun id hm => Nat.lt_of_lt_of_le (h.allocated id hm) (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le h.current (Nat.le_add_right _ _), h.fresh⟩

private def T.closeIfOpen (t : T) (term : Terminator) : T :=
  if t.closed then t else t.close term

private theorem BlockAllocation.closeIfOpen {t : T} (h : BlockAllocation t)
    (term : Terminator) : BlockAllocation (t.closeIfOpen term) := by
  unfold T.closeIfOpen
  split
  · exact h
  · rename_i notClosed
    have openBlock : t.closed = false := by
      cases hc : t.closed with
      | false => rfl
      | true => exact (notClosed hc).elim
    exact h.close openBlock term

private theorem closeIfOpen_absent {t : T} {id : BlockId} (different : id ≠ t.curId)
    (absent : ¬ DoneAt t id) (term : Terminator) : ¬ DoneAt (t.closeIfOpen term) id := by
  unfold T.closeIfOpen
  split
  · exact absent
  · exact fun h => (List.mem_cons.mp h).elim different absent

private theorem close_keeps (t : T) (term : Terminator) : LeavesReserved t (t.close term) := by
  intro id h
  exact ⟨h.1, h.2.1, fun hm => (List.mem_cons.mp hm).elim h.2.1 h.2.2⟩

private theorem closed_alloc {t : T} (h : BlockAllocation t) (term : Terminator) :
    BlockAllocation (t.closeIfOpen term) ∧ LeavesReserved t (t.closeIfOpen term) := by
  refine ⟨h.closeIfOpen term, ?_⟩
  unfold T.closeIfOpen
  split
  · exact fun _ h => h
  · exact close_keeps t term

private theorem join_alloc {t : T} (h : BlockAllocation t) (dst : BlockId)
    (term : Terminator) (stack : List ValId) (free : Reserved t dst) :
    let u := if t.closed then t.start dst else (t.close term).start dst
    BlockAllocation { u with stack := stack } ∧
      ∀ id, id ≠ dst → Reserved t id → Reserved { u with stack := stack } id := by
  have hc := closed_alloc h term
  have alloc := hc.1.start (hc.2 dst free).1 (hc.2 dst free).2.2
  have keep (id : Nat) (ne : id ≠ dst) (hi : Reserved t id) :
      Reserved ((t.closeIfOpen term).start dst) id :=
    ⟨(hc.2 id hi).1, ne, (hc.2 id hi).2.2⟩
  have alloc' : BlockAllocation { ((t.closeIfOpen term).start dst) with stack := stack } :=
    ⟨alloc.unique, alloc.allocated, alloc.current, alloc.fresh⟩
  have keep' (id : BlockId) (ne : id ≠ dst) (hi : Reserved t id) :
      Reserved { ((t.closeIfOpen term).start dst) with stack := stack } id := keep id ne hi
  cases ch : t.closed <;> simpa [T.closeIfOpen, ch] using And.intro alloc' keep'

private theorem goSeq_blockAllocation_aux (fuel : Nat) (t u : T) (labels : List Label)
    (code : List Wasm.Instr) (h : goSeq fuel t labels code = some u)
    (alloc : BlockAllocation t) (openBlock : t.closed = false) :
    BlockAllocation u ∧ LeavesReserved t u := by
  induction fuel generalizing t u labels code with
  | zero => rw [goSeq_zero] at h; contradiction
  | succ f ih =>
    cases code with
    | nil => rw [goSeq_nil] at h; cases h; exact ⟨alloc, fun _ r => r⟩
    | cons i rest =>
      by_cases linear : i.linear = true
      · rw [goSeq_linear _ _ _ _ _ linear] at h
        split at h
        · contradiction
        · next v hv =>
          obtain ⟨_, hb, hc, ho, hd⟩ := goInstr_allocation hv
          have vAlloc : BlockAllocation v := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa only [hd] using alloc.unique
            · simpa only [hd, hb] using alloc.allocated
            · simpa only [hc, hb] using alloc.current
            · simpa only [hc, ho, hd] using alloc.fresh
          have keep : LeavesReserved t v := by
            intro id r
            simpa only [Reserved, DoneAt, hb, hc, hd] using r
          obtain ⟨a, k⟩ := ih _ _ _ _ h vAlloc (ho.trans openBlock)
          exact ⟨a, keep.trans k⟩
      · cases i <;> try simp [Wasm.Instr.linear] at linear
        case block body =>
          rw [goSeq] at h
          dsimp only at h
          split at h
          · contradiction
          · next v hv =>
            split at h
            · contradiction
            · next stack _ =>
              have ⟨a, keep⟩ := ih _ _ _ _ hv (alloc.reserve 1) openBlock
              have free := keep t.nextBlock (alloc.newSlot 1 0 (by decide))
              have joined := join_alloc a t.nextBlock (.jmp t.nextBlock []) stack free
              obtain ⟨a', keep'⟩ := ih _ _ _ _ h joined.1 (by split <;> rfl)
              refine ⟨a', fun id r => keep' id (joined.2 id ?_ (keep id (reserve_keeps t 1 id r)))⟩
              exact Nat.ne_of_lt r.1
        case loop body =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next bound supply _ =>
            dsimp only at h
            split at h
            · contradiction
            · next v hv =>
              let reserved : T := { t with nextBlock := t.nextBlock + 2, boundsSupply := supply, loopBoundsRev := (t.nextBlock, bound) :: t.loopBoundsRev }
              have base : BlockAllocation reserved := by
                let a := alloc.reserve 2
                exact ⟨a.unique, a.allocated, a.current, a.fresh⟩
              let term : Terminator := .jmp t.nextBlock []
              have ca := base.close openBlock term
              have free0 : Reserved reserved t.nextBlock := alloc.newSlot 2 0 (by decide)
              have free1 : Reserved reserved (t.nextBlock + 1) := alloc.newSlot 2 1 (by decide)
              have r0 := close_keeps reserved term _ free0
              have head := ca.start r0.1 r0.2.2
              have atHead (id : BlockId) (ne : id ≠ t.nextBlock) (r : Reserved reserved id) :
                  Reserved ((reserved.close term).start t.nextBlock) id := by
                have kept := close_keeps reserved term id r
                exact ⟨kept.1, ne, kept.2.2⟩
              obtain ⟨a, keep⟩ := ih _ _ _ _ hv head rfl
              have endFree := keep _ (atHead _ (by simp) free1)
              have joined := join_alloc a (t.nextBlock + 1) (.jmp (t.nextBlock + 1) []) v.stack endFree
              have aj := joined.1
              have kj := joined.2
              have heq : (if v.closed then v.start (t.nextBlock + 1) else (v.close (.jmp (t.nextBlock + 1) [])).start (t.nextBlock + 1)).stack = v.stack := by split <;> rfl
              simp only [← heq] at aj kj
              obtain ⟨a', keep'⟩ := ih _ _ _ _ h aj (by split <;> rfl)
              refine ⟨a', fun id r => keep' id (kj id ?_ (keep id (atHead id (Nat.ne_of_lt r.1) (reserve_keeps t 2 id r))))⟩
              exact Nat.ne_of_lt (Nat.lt_trans r.1 (Nat.lt_succ_self _))
        case if_ yes no =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next cond incoming _ =>
            dsimp only at h
            split at h
            · contradiction
            · next v hv =>
              split at h
              · contradiction
              · next w hw =>
                split at h
                · contradiction
                · next stack _ =>
                  split at h
                  · contradiction
                  · let y := t.nextBlock
                    let n := t.nextBlock + 1
                    let a := t.nextBlock + 2
                    let reserved : T := { t with nextBlock := t.nextBlock + 3, stack := incoming }
                    let term : Terminator := .brIf cond y [] n []
                    have base : BlockAllocation reserved := by
                      let al := alloc.reserve 3
                      exact ⟨al.unique, al.allocated, al.current, al.fresh⟩
                    have freeY : Reserved reserved y := alloc.newSlot 3 0 (by decide)
                    have freeN : Reserved reserved n := alloc.newSlot 3 1 (by decide)
                    have freeA : Reserved reserved a := alloc.newSlot 3 2 (by decide)
                    have r0 := close_keeps reserved term _ freeY
                    have head := (base.close openBlock term).start r0.1 r0.2.2
                    have atYes (id : BlockId) (ne : id ≠ y) (r : Reserved reserved id) :
                        Reserved ((reserved.close term).start y) id := by
                      have kept := close_keeps reserved term id r
                      exact ⟨kept.1, ne, kept.2.2⟩
                    obtain ⟨av, kv⟩ := ih _ _ _ _ hv head rfl
                    have jn := join_alloc av n (.jmp a []) incoming (kv n (atYes n (by simp [n, y]) freeN))
                    obtain ⟨aw, kw⟩ := ih _ _ _ _ hw jn.1 (by split <;> rfl)
                    have atElse (id : BlockId) (ny : id ≠ y) (nn : id ≠ n) (r : Reserved reserved id) : Reserved w id :=
                      kw id (jn.2 id nn (kv id (atYes id ny r)))
                    have ja := join_alloc aw a (.jmp a []) stack (atElse a (by simp [a, y]) (by simp [a, n]) freeA)
                    obtain ⟨au, ku⟩ := ih _ _ _ _ h ja.1 (by split <;> rfl)
                    refine ⟨au, fun id r => ku id (ja.2 id ?_ (atElse id (Nat.ne_of_lt r.1) ?_ (reserve_keeps t 3 id r)))⟩
                    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le r.1 (Nat.le_add_right _ _))
                    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le r.1 (Nat.le_add_right _ _))
        case br k =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            cases hl : labels[k]? with
            | none => simp [goSeq, hl] at h
            | some label =>
              by_cases he : (t.stack == label.stack) = true
              · simp only [goSeq, hl, he, ite_true, Option.some.injEq] at h
                subst u
                have a := alloc.close openBlock (.jmp label.target [])
                exact ⟨⟨a.unique, a.allocated, a.current, a.fresh⟩, close_keeps t _⟩
              · simp [goSeq, hl, he] at h
        case return_ =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            rw [goSeq] at h
            cases h
            exact ⟨alloc.close openBlock _, close_keeps t _⟩
        case call => rw [goSeq] at h; contradiction
        case callIndirect => rw [goSeq] at h; contradiction
        case brTable =>
          obtain ⟨v, _, edges, _, _, _, rfl⟩ := goSeq_brTable_cases h
          have a := alloc.close openBlock (tableTerm v edges)
          exact ⟨⟨a.unique, a.allocated, a.current, a.fresh⟩, close_keeps t _⟩

/-- A successful translation from an open block preserves block ownership. -/
public theorem goSeq_blockAllocation (fuel : Nat) (t u : T) (labels : List Label)
    (code : List Wasm.Instr) (h : goSeq fuel t labels code = some u)
    (alloc : BlockAllocation t) (openBlock : t.closed = false) : BlockAllocation u :=
  (goSeq_blockAllocation_aux fuel t u labels code h alloc openBlock).1

/-- Live stack IDs all precede the next value allocation. -/
@[expose] public def StackAllocated (t : T) : Prop := ∀ id ∈ t.stack, id < t.nextVal

private theorem StackAllocated.raise {t u : T} (valid : StackAllocated t)
    (le : t.nextVal ≤ u.nextVal) (stack : u.stack = t.stack) : StackAllocated u := by
  intro id hm
  exact Nat.lt_of_lt_of_le (valid id (stack ▸ hm)) le

public theorem fallthrough_eq {t : T} {ids : List ValId} (h : fallthroughStack t = some ids) :
    ids = t.stack := by
  unfold fallthroughStack at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

private theorem fallthrough_allocated {t : T} {ids : List ValId}
    (valid : StackAllocated t) (h : fallthroughStack t = some ids) :
    ∀ id ∈ ids, id < t.nextVal := by
  rw [fallthrough_eq h]
  exact valid

/-- Every successful sequence keeps all live SSA values inside the
allocated environment; explicit branch requirements only accumulate. -/
public theorem goSeq_stackAllocation (fuel : Nat) (t u : T) (labels : List Label)
    (code : List Wasm.Instr) (h : goSeq fuel t labels code = some u)
    (valid : StackAllocated t) :
    StackAllocated u ∧ (∀ id ∈ t.branchTargets, id ∈ u.branchTargets) := by
  induction fuel generalizing t u labels code with
  | zero => rw [goSeq_zero] at h; contradiction
  | succ f ih =>
    cases code with
    | nil => rw [goSeq_nil] at h; cases h; exact ⟨valid, fun _ hm => hm⟩
    | cons i rest =>
      by_cases linear : i.linear = true
      · rw [goSeq_linear _ _ _ _ _ linear] at h
        split at h
        · contradiction
        · next v hv =>
          obtain ⟨_, _, _, _, _, _, hvalid⟩ := goInstr_isolate hv
          obtain ⟨v', keep⟩ := ih _ _ _ _ h (hvalid valid)
          refine ⟨v', fun id hm => keep id ?_⟩
          cases i <;> simp only [goInstr] at hv <;>
            first | contradiction | (cases hv; exact hm) |
              (split at hv <;> first | contradiction | (cases hv; exact hm))
      · cases i <;> try simp [Wasm.Instr.linear] at linear
        case block body =>
          rw [goSeq] at h
          dsimp only at h
          split at h
          · contradiction
          · next v hv =>
            split at h
            · contradiction
            · next stack hm =>
              obtain ⟨vv, keepv⟩ := ih _ _ _ _ hv valid
              have vLe := (goSeq_allocation _ _ _ _ _ hv).1
              have hstack : ∀ id ∈ stack, id < v.nextVal := by
                rcases mergeStacks_member hm with live | branch | rfl
                · exact fallthrough_allocated vv live
                · split at branch
                  · cases branch; exact fun id hi => Nat.lt_of_lt_of_le (valid id hi) vLe
                  · contradiction
                · exact fun id hi => Nat.lt_of_lt_of_le (valid id hi) vLe
              have hstart : StackAllocated { (if v.closed then v.start t.nextBlock else (v.close (.jmp t.nextBlock [])).start t.nextBlock) with stack := stack } := by
                unfold StackAllocated
                split <;> exact hstack
              obtain ⟨vu, keepu⟩ := ih _ _ _ _ h hstart
              refine ⟨vu, fun id hi => keepu id ?_⟩
              split <;> exact keepv id hi
        case loop body =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next bound supply _ =>
            dsimp only at h
            split at h
            · contradiction
            · next v hv =>
              obtain ⟨vv, keepv⟩ := ih _ _ _ _ hv valid
              have hstart : StackAllocated (if v.closed then v.start (t.nextBlock + 1) else (v.close (.jmp (t.nextBlock + 1) [])).start (t.nextBlock + 1)) := by
                split <;> exact vv
              obtain ⟨vu, keepu⟩ := ih _ _ _ _ h hstart
              refine ⟨vu, fun id hi => keepu id ?_⟩
              split <;> exact keepv id hi
        case if_ yes no =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next cond incoming hp =>
            have hpop : t.stack = cond :: incoming := by
              cases hs : t.stack <;> simp_all [pop]
            have vin : ∀ id ∈ incoming, id < t.nextVal :=
              fun id hm => valid id (hpop ▸ List.mem_cons_of_mem cond hm)
            dsimp only at h
            split at h
            · contradiction
            · next v hv =>
              obtain ⟨vv, keepv⟩ := ih _ _ _ _ hv vin
              have leV := (goSeq_allocation _ _ _ _ _ hv).1
              split at h
              · contradiction
              · next w hw =>
                let startElse := if v.closed then v.start (t.nextBlock + 1) else
                  (v.close (.jmp (t.nextBlock + 2) [])).start (t.nextBlock + 1)
                have eValid : StackAllocated { startElse with stack := incoming } := by
                  intro id hm
                  have room := Nat.lt_of_lt_of_le (vin id hm) leV
                  dsimp only [startElse]
                  split <;> exact room
                obtain ⟨wv, keepw⟩ := ih _ _ _ _ hw eValid
                have leW : v.nextVal ≤ w.nextVal := by
                  have le := (goSeq_allocation _ _ _ _ _ hw).1
                  split at le <;> exact le
                split at h
                · contradiction
                · next stack hm =>
                  split at h
                  · contradiction
                  · have hs : ∀ id ∈ stack, id < w.nextVal := by
                      rcases mergeStacks_member hm with left | right | rfl
                      · exact fun id hi => Nat.lt_of_lt_of_le (fallthrough_allocated vv left id hi) leW
                      · exact fallthrough_allocated wv right
                      · exact fun id hi => Nat.lt_of_lt_of_le (vin id hi) (Nat.le_trans leV leW)
                    have av : StackAllocated { (if w.closed then w.start (t.nextBlock + 2) else (w.close (.jmp (t.nextBlock + 2) [])).start (t.nextBlock + 2)) with stack := stack } := by
                      unfold StackAllocated
                      split <;> exact hs
                    obtain ⟨uv, keepu⟩ := ih _ _ _ _ h av
                    refine ⟨uv, fun id hi => keepu id ?_⟩
                    have inherited := keepw id (by split <;> exact keepv id hi)
                    split <;> exact inherited
        case br k =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            cases hl : labels[k]? with
            | none => simp [goSeq, hl] at h
            | some label =>
              by_cases he : (t.stack == label.stack) = true
              · simp only [goSeq, hl, he, ite_true, Option.some.injEq] at h
                subst u
                exact ⟨valid, fun _ hi => List.mem_cons_of_mem _ hi⟩
              · simp [goSeq, hl, he] at h
        case return_ =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil => rw [goSeq] at h; cases h; exact ⟨valid, fun _ hi => hi⟩
        case call => rw [goSeq] at h; contradiction
        case callIndirect => rw [goSeq] at h; contradiction
        case brTable =>
          obtain ⟨v, _, _, _, hp, _, rfl⟩ := goSeq_brTable_cases h
          refine ⟨?_, fun id hm => List.mem_append_right _ hm⟩
          intro id hm
          exact valid id (hp ▸ List.mem_cons_of_mem v hm)

/-! ## Block assembly and function/module translation -/

/-- Place finished blocks at their ids. Refuses if ids are not dense. -/
public def assemble (done : List (Nat × Block)) : Option (Array Block) :=
  let maxId := done.foldr (fun p m => max p.1 m) 0
  let n := maxId + 1
  let placed := done.foldl (fun a p => a.set! p.1 p.2) (List.replicate n default |>.toArray)
  let seen := done.foldl (fun s p => s.set! p.1 true) (List.replicate n false |>.toArray)
  if seen.all (fun b => b) then some placed else none

private theorem place_preserves_other (done : List (Nat × Block))
    (initial : Array Block) (bid : Nat) (other : ∀ p ∈ done, p.1 ≠ bid) :
    (done.foldl (fun a p => a.set! p.1 p.2) initial)[bid]? = initial[bid]? := by
  induction done generalizing initial with
  | nil => rfl
  | cons p tail ih =>
    rw [List.foldl_cons, ih _ (fun q h => other q (List.mem_cons_of_mem _ h)),
      Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
    exact other p (by simp)

private theorem place_of_lookup (done : List (Nat × Block)) (initial : Array Block)
    (bid : Nat) (block : Block) (room : bid < initial.size)
    (found : (bid, block) ∈ done)
    (unique : (done.map Prod.fst).Nodup) :
    (done.foldl (fun a p => a.set! p.1 p.2) initial)[bid]? = some block := by
  induction done generalizing initial with
  | nil => simp at found
  | cons p tail ih =>
    have hu := List.nodup_cons.mp unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp found with rfl | htail
    · rw [place_preserves_other]
      · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, ite_eq_left room]
      · intro q hq eq
        have hmem : q.1 ∈ tail.map Prod.fst := List.mem_map_of_mem hq
        rw [eq] at hmem
        exact hu.1 hmem
    · apply ih _ _ htail hu.2
      simpa only [Array.size_set!] using room

private theorem place_capacity (done : List (Nat × Block)) (bid : Nat) (blk : Block)
    (h : (bid, blk) ∈ done) : bid ≤ done.foldr (fun p m => max p.1 m) 0 := by
  induction done with
  | nil => simp at h
  | cons p tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Assembling a list with distinct block identifiers preserves each emitted
block at its own identifier. In particular, there is no default-block read
at a certified edge. -/
public theorem assemble_lookup (done : List (Nat × Block)) (blocks : Array Block)
    (bid : BlockId) (blk : Block) (assembled : assemble done = some blocks)
    (unique : (done.map Prod.fst).Nodup) (found : (bid, blk) ∈ done) :
    blocks[bid]? = some blk := by
  unfold assemble at assembled
  dsimp only at assembled
  split at assembled
  · injection assembled with h
    subst blocks
    apply place_of_lookup _ _ _ _ _ found unique
    simpa using Nat.lt_succ_of_le (place_capacity done bid blk found)
  · contradiction

/-- Map a Wasm value type to an SMIR type. -/
@[expose] public def transTy : Wasm.ValType → Ty
  | .i32 => .i32
  | .i64 => .i64
  | .funcref => .funcref
  | .externref => .externref

/-- Translate a function type. -/
@[expose] public def transFuncTy (ft : Wasm.FuncType) : FuncType :=
  { params := ft.params.map transTy, results := ft.results.map transTy }

/-- Translate a global's constant value. -/
public def transSmirValue : Wasm.Value → SmirValue
  | .i32 v => .i32 v
  | .i64 v => .i64 v
  | .funcref f => .funcref f
  | .externref e => .externref e

/-- Translate a global. -/
public def transGlobal (g : Wasm.Global) : Global :=
  { value := transSmirValue g.value, mutable := g.mutable }

/-- Translate a single function. `bounds` supplies the static trip bound
for each `loop` encountered, in program order. -/
public def transFunc (bounds : List Nat) (ft : Wasm.FuncType) (f : Wasm.Func) : Option Func :=
  match goSeq wasmFuelBudget { curId := 0, boundsSupply := bounds } [] f.body.toList with
  | none => none
  | some t =>
    let t' := if t.closed then t else t.close (.ret t.stack.reverse)
    match assemble t'.done with
    | none => none
    | some blocks =>
      some { signature := transFuncTy ft
           , nVals := t'.nextVal
           , entry := 0
           , blocks := blocks
           , loopBounds := t'.loopBoundsRev.reverse }

/-- Recover the actual emitter state and assembled block list of a successful
translation. In particular, no emitted block is overwritten at assembly. -/
public theorem transFunc_layout (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Func) (translated : transFunc bounds ft wf = some f) :
    ∃ t, goSeq wasmFuelBudget { boundsSupply := bounds } [] wf.body.toList = some t ∧
      let final := if t.closed then t else t.close (.ret t.stack.reverse)
      f.entry = 0 ∧ f.nVals = final.nextVal ∧ assemble final.done = some f.blocks ∧
      (final.done.map Prod.fst).Nodup := by
  unfold transFunc at translated
  split at translated
  · contradiction
  · next t emitted =>
    dsimp only at translated
    split at translated
    · contradiction
    · next blocks assembled =>
      cases translated
      have initial : BlockAllocation { boundsSupply := bounds } :=
        ⟨List.nodup_nil, by simp, Nat.zero_lt_succ _, by simp⟩
      have halloc := goSeq_blockAllocation _ _ _ _ _ emitted initial rfl
      exact ⟨t, emitted, rfl, rfl, assembled, (halloc.closeIfOpen _).unique⟩

/-- Translation preserves the declared function signature. -/
public theorem transFunc_signature (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (fn : Func) (h : transFunc bounds ft wf = some fn) :
    fn.signature = transFuncTy ft := by
  unfold transFunc at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · cases h; rfl

/-- A refusal by the emitter is a refusal by the function translator. -/
public theorem transFunc_refused (bounds : List Nat) (ft : Wasm.FuncType) (wf : Wasm.Func)
    (h : goSeq wasmFuelBudget { boundsSupply := bounds } [] wf.body.toList = none) :
    transFunc bounds ft wf = none := by
  simp only [transFunc, h]

/-- A linear body starting at function entry emits no other blocks. Given
its emitter result, recover the exact function that `transFunc` returns. -/
public theorem transFunc_one_block (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (t : T)
    (emitted : goSeq wasmFuelBudget { boundsSupply := bounds } [] wf.body.toList = some t)
    (hclosed : t.closed = false) (hid : t.curId = 0) (hdone : t.done = [])
    (hloops : t.loopBoundsRev = []) :
    transFunc bounds ft wf =
      some { signature := transFuncTy ft, nVals := t.nextVal, entry := 0,
             blocks := #[⟨[], t.cur, .ret t.stack.reverse⟩], loopBounds := [] } := by
  have seen : (((Array.replicate (max 0 0 + 1) false).setIfInBounds 0 true).all (fun b => b) 0 1) = true := by
    apply Array.all_iff_forall.mpr
    intro i _ hi
    have : i = 0 := by omega
    subst i
    rfl
  unfold transFunc
  rw [emitted]
  simp only [hclosed, Bool.false_eq_true, ite_false]
  have hblocks : (T.close t (.ret t.stack.reverse)).done = [(0, ⟨[], t.cur, .ret t.stack.reverse⟩)] := by
    change (t.curId, _) :: t.done = _
    rw [hid, hdone]
  rw [hblocks]
  simp [T.close, hloops, assemble, seen]

/-- The first forward join does not alias the entry block. -/
public theorem transFunc_empty_block (bounds : List Nat) (ft : Wasm.FuncType)
    (typeIdx : Nat) :
    transFunc bounds ft ⟨typeIdx, #[.block #[]]⟩ =
      some { signature := transFuncTy ft, nVals := 0, entry := 0,
             blocks := #[⟨[], #[], .jmp 1 []⟩, ⟨[], #[], .ret []⟩], loopBounds := [] } := by
  have hseen : (((Array.replicate 2 false).setIfInBounds 1 true).setIfInBounds 0 true).all
      (fun b => b) 0 2 = true := by
    apply Array.all_iff_forall.mpr
    intro i _ hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  simp [transFunc, wasmFuelBudget, goSeq, T.close, T.start, assemble, hseen,
    mergeStacks, fallthroughStack]

/-- Translate a whole module. Fails (`none`) if any function is refused
(or lacks a valid type index). -/
public def transModule (bounds : List Nat) (m : Wasm.Module) : Option Module :=
  let funcs' : Array (Option Func) := m.funcs.map (fun f =>
    match m.types[f.typeIdx]? with
    | none => none
    | some ft => transFunc bounds ft f)
  if funcs'.all (fun fo => match fo with | .some _ => true | .none => false) then
    some { types := m.types.map transFuncTy
         , funcs := funcs'.map (fun fo => match fo with | .some g => g | .none => default)
         , memoryPages := m.memory.min
         , globals := m.globals.map transGlobal }
  else none

/-- Successful module translation preserves function indices and lowers each
function with the signature at its original Wasm type index. -/
public theorem transModule_lookup (bounds : List Nat) (m : Wasm.Module) (out : Module)
    (fid : FuncId) (wf : Wasm.Func) (translated : transModule bounds m = some out)
    (look : m.funcs[fid]? = some wf) :
    ∃ ft fn, m.types[wf.typeIdx]? = some ft ∧ out.funcs[fid]? = some fn ∧
      transFunc bounds ft wf = some fn := by
  let lower (f : Wasm.Func) := match m.types[f.typeIdx]? with
    | none => none
    | some ft => transFunc bounds ft f
  let lowered := m.funcs.map lower
  change (if lowered.all (fun fo => match fo with | some _ => true | none => false) then
      some { types := m.types.map transFuncTy, funcs := lowered.map (fun fo => match fo with | some fn => fn | none => default),
             memoryPages := m.memory.min, globals := m.globals.map transGlobal } else none) = some out at translated
  split at translated
  · next all =>
    obtain ⟨hi, hget⟩ := Array.getElem_of_getElem? look
    have hsize : fid < lowered.size := by simpa [lowered] using hi
    have ha := Array.all_iff_forall.mp all fid hsize ⟨Nat.zero_le _, hsize⟩
    have hl : lowered[fid] = lower wf := by
      change (m.funcs.map lower)[fid] = lower wf
      rw [Array.getElem_map]
      exact congrArg lower hget
    rw [hl] at ha
    have pick : lowered[fid]? = some (lower wf) := by rw [Array.getElem?_eq_getElem hsize, hl]
    cases ht : m.types[wf.typeIdx]? with
    | none => simp [lower, ht] at ha
    | some ft =>
      cases hr : transFunc bounds ft wf with
      | none => simp [lower, ht, hr] at ha
      | some fn =>
        refine ⟨ft, fn, rfl, ?_, hr⟩
        cases translated
        change (lowered.map (fun fo => match fo with | some fn => fn | none => default))[fid]? = some fn
        simp [Array.getElem?_map, pick, lower, ht, hr]
  · contradiction

/-- Successful module translation does not add or drop functions. -/
public theorem transModule_size (bounds : List Nat) (m : Wasm.Module) (out : Module)
    (translated : transModule bounds m = some out) : out.funcs.size = m.funcs.size := by
  unfold transModule at translated
  dsimp only at translated
  split at translated
  · cases translated
    simp only [Array.size_map]
  · contradiction

end Revold.Smir.FromWasm
