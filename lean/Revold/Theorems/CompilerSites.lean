module

public import Revold.Theorems.ControlCfg

set_option autoImplicit false

namespace Revold.Theorems.CompilerSites

open Revold.Smir (Block BlockId Instr Terminator ValId)
open Revold.Smir.FromWasm (T Label goInstr goSeq)
open Revold.Theorems.ControlCfg (Site Sites Body Ending Certified)

/-- A later site table cannot change an already assigned block entry. -/
private def Extends (s u : Sites) : Prop := ∀ id p, s id = some p → u id = some p

private theorem Extends.refl (s : Sites) : Extends s s := fun _ _ h => h

private theorem Extends.trans {s u v : Sites} (hu : Extends s u) (hv : Extends u v) :
    Extends s v := fun id p h => hv id p (hu id p h)

private def insert (s : Sites) (id : BlockId) (p : Site) : Sites :=
  fun i => if i = id then some p else s i

private theorem insert_extends {s : Sites} {id : BlockId} (p : Site) (absent : s id = none) :
    Extends s (insert s id p) := by
  intro i q eq
  by_cases hi : i = id
  · subst i
    rw [absent] at eq
    contradiction
  · simpa [insert, hi] using eq

private theorem Ending.extend {s u : Sites} (ext : Extends s u) {q : Site} {term : Terminator}
    (h : Ending s q term) : Ending u q term := by
  cases h with
  | returnDone ids => exact .returnDone ids
  | returnExplicit rest frames ids => exact .returnExplicit rest frames ids
  | fallthrough h => exact .fallthrough (ext _ _ h)
  | branch branch h => exact .branch branch (ext _ _ h)
  | loop h => exact .loop (ext _ _ h)
  | loopRestart branch h => exact .loopRestart branch (ext _ _ h)
  | table edges =>
    apply Ending.table
    intro i
    obtain ⟨q, site, edge, ids⟩ := edges i
    exact ⟨q, ext _ _ site, edge, ids⟩
  | if_ hy hn => exact .if_ (ext _ _ hy) (ext _ _ hn)

private def Done (t : T) (id : BlockId) : Prop := ∃ b, (id, b) ∈ t.done

private def Finished (cap : Nat) (s : Sites) (id : BlockId) (blk : Block) : Prop :=
  ∃ p q, s id = some p ∧ blk.params = [] ∧ Body cap p blk.body.toList q ∧ Ending s q blk.term

private def Pending := BlockId → Prop

/-- The map describes both emitted blocks and forward targets reserved by
an enclosing construct. `pending` is the set of the latter targets. -/
private structure Ledger (cap : Nat) (pending : Pending) (t : T) (s : Sites) : Prop where
  bounded : ∀ i, t.nextBlock ≤ i → s i = none
  covered : ∀ i p, s i = some p → i = t.curId ∨ pending i ∨ Done t i
  finished : ∀ i b, (i, b) ∈ t.done → Finished cap s i b

/-- An open block has a certified prefix that reaches the current cursor.
A closed block has already entered the ledger. -/
private def Cursor (cap : Nat) (t : T) (s : Sites) (code : List Wasm.Instr)
    (frames : List Wasm.Frame) : Prop :=
  if t.closed then Done t t.curId
  else ∃ p, s t.curId = some p ∧ Body cap p t.cur.toList ⟨code, frames, t.stack⟩

private theorem Ledger.add {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    (h : Ledger cap pending t s) (p : Site) :
    Ledger cap (fun i => pending i ∨ i = t.nextBlock) { t with nextBlock := t.nextBlock + 1 }
      (insert s t.nextBlock p) ∧ Extends s (insert s t.nextBlock p) := by
  have ext := insert_extends p (h.bounded t.nextBlock (Nat.le_refl _))
  refine ⟨⟨?_, ?_, ?_⟩, ext⟩
  · intro i hi
    have ne : i ≠ t.nextBlock := Nat.ne_of_gt hi
    simpa [insert, ne] using h.bounded i (Nat.le_trans (Nat.le_succ _) hi)
  · intro i q eq
    by_cases hi : i = t.nextBlock
    · exact Or.inr (Or.inl (Or.inr hi))
    · have hs : s i = some q := by simpa [insert, hi] using eq
      rcases h.covered i q hs with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl (Or.inl b))
      · exact Or.inr (Or.inr c)
  · intro i b hb
    obtain ⟨p', q, hp, he, body, ending⟩ := h.finished i b hb
    exact ⟨p', q, ext i p' hp, he, body, Ending.extend ext ending⟩

private theorem Cursor.extend {cap : Nat} {t : T} {s u : Sites} {code : List Wasm.Instr}
    {frames : List Wasm.Frame} (cur : Cursor cap t s code frames) (ext : Extends s u) :
    Cursor cap t u code frames := by
  cases hc : t.closed with
  | true => exact (by simpa only [Cursor, hc, ite_true] using cur)
  | false =>
    simp only [Cursor, hc, Bool.false_eq_true, ite_false] at cur ⊢
    obtain ⟨p, hp, body⟩ := cur
    exact ⟨p, ext _ _ hp, body⟩

private theorem Cursor.open' {cap : Nat} {t : T} {s : Sites} {code : List Wasm.Instr}
    {frames : List Wasm.Frame} (cur : Cursor cap t s code frames) (op : t.closed = false) :
    ∃ p, s t.curId = some p ∧ Body cap p t.cur.toList ⟨code, frames, t.stack⟩ := by
  simpa only [Cursor, op, Bool.false_eq_true, ite_false] using cur

private theorem Ledger.close {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    {code : List Wasm.Instr} {frames : List Wasm.Frame} {term : Terminator}
    (h : Ledger cap pending t s) (cur : Cursor cap t s code frames) (op : t.closed = false)
    (ending : Ending s ⟨code, frames, t.stack⟩ term) :
    Ledger cap pending (t.close term) s ∧ Done (t.close term) t.curId := by
  refine ⟨⟨h.bounded, ?_, ?_⟩, ⟨_, List.mem_cons_self⟩⟩
  · intro i p hp
    rcases h.covered i p hp with eq | reserved | done
    · exact Or.inl eq
    · exact Or.inr (Or.inl reserved)
    · obtain ⟨b, hb⟩ := done
      exact Or.inr (Or.inr ⟨b, List.mem_cons_of_mem _ hb⟩)
  · intro i b mem
    rcases List.mem_cons.mp mem with new | old
    · cases new
      obtain ⟨p, hp, body⟩ := cur.open' op
      exact ⟨p, _, hp, rfl, body, ending⟩
    · exact h.finished i b old

private theorem Ledger.start {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    {id : BlockId} {code : List Wasm.Instr} {frames : List Wasm.Frame} {ids : List ValId}
    (h : Ledger cap (fun i => pending i ∨ i = id) t s) (done : Done t t.curId)
    (site : s id = some ⟨code, frames, ids⟩) :
    Ledger cap pending { (t.start id) with stack := ids } s ∧
      Cursor cap { (t.start id) with stack := ids } s code frames := by
  refine ⟨⟨h.bounded, ?_, h.finished⟩, ?_⟩
  · intro i p hp
    rcases h.covered i p hp with rfl | (reserved | eq) | finished
    · exact Or.inr (Or.inr done)
    · exact Or.inr (Or.inl reserved)
    · exact Or.inl eq
    · exact Or.inr (Or.inr finished)
  · change ∃ p, s id = some p ∧ Body cap p [] ⟨code, frames, ids⟩
    exact ⟨_, site, .done _⟩

private theorem Ledger.join {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    {id : BlockId} {term : Terminator} {code nextCode : List Wasm.Instr}
    {frames nextFrames : List Wasm.Frame} {ids : List ValId}
    (h : Ledger cap (fun i => pending i ∨ i = id) t s) (cur : Cursor cap t s code frames)
    (ending : t.closed = false → Ending s ⟨code, frames, t.stack⟩ term)
    (site : s id = some ⟨nextCode, nextFrames, ids⟩) :
    let u := if t.closed then t.start id else (t.close term).start id
    Ledger cap pending { u with stack := ids } s ∧ Cursor cap { u with stack := ids } s nextCode nextFrames := by
  cases hc : t.closed with
  | false =>
    have closed := h.close cur hc (ending hc)
    simpa only [hc, Bool.false_eq_true, ite_false] using closed.1.start closed.2 site
  | true =>
    have done : Done t t.curId := by simpa only [Cursor, hc, ite_true] using cur
    simpa only [hc, ite_true] using h.start done site

open Revold.Smir.FromWasm (StackAllocated goSeq_stackAllocation goSeq_allocation goInstr_isolate
  goInstr_allocation goSeq_linear goSeq_nil goSeq_zero mergeStacks fallthroughStack fallthrough_eq
  mergeStacks_agree)

private theorem Ledger.weaken {cap : Nat} {p q : Pending} {t : T} {s : Sites}
    (h : Ledger cap p t s) (sub : ∀ id, p id → q id) : Ledger cap q t s :=
  ⟨h.bounded, fun i a ha => (h.covered i a ha).imp_right (Or.imp_left (sub i)), h.finished⟩

private theorem insert_self (s : Sites) (id : BlockId) (p : Site) :
    insert s id p id = some p := by simp [insert]

private theorem Ledger.step {cap : Nat} {pending : Pending} {t u : T} {s : Sites}
    {i : Wasm.Instr} {rest : List Wasm.Instr} {frames : List Wasm.Frame}
    (h : Ledger cap pending t s) (cur : Cursor cap t s (i :: rest) frames)
    (opened : t.closed = false) (linear : i.linear = true) (emitted : goInstr t i = some u)
    (valid : StackAllocated t) (room : t.nextVal < cap) :
    Ledger cap pending u s ∧ Cursor cap u s rest frames ∧ u.closed = false := by
  obtain ⟨_, hb, hc, ho, hd⟩ := goInstr_allocation emitted
  obtain ⟨isolated, op, em, hi, hs, hp, _⟩ := goInstr_isolate emitted
  have hu := ho.trans opened
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hu⟩
  · simpa only [hb] using h.bounded
  · simpa only [hc, Done, hd] using h.covered
  · simpa only [hd] using h.finished
  · obtain ⟨p, site, body⟩ := cur.open' opened
    simp only [Cursor, hu, Bool.false_eq_true, ite_false, hc, hp, Array.toList_push]
    refine ⟨p, site, body.append ?_⟩
    rw [← hs]
    exact .emit linear room valid em hi (.done _)

private theorem Cursor.enterBlock {cap : Nat} {t : T} {s : Sites}
    {body : Array Wasm.Instr} {rest : List Wasm.Instr} {frames : List Wasm.Frame}
    (cur : Cursor cap t s (.block body :: rest) frames) (openBlock : t.closed = false) :
    Cursor cap { t with nextBlock := t.nextBlock + 1 } s body.toList (⟨rest, rest⟩ :: frames) := by
  obtain ⟨p, hp, hbody⟩ := cur.open' openBlock
  simp only [Cursor]
  change if t.closed then Done _ _ else ∃ q, s t.curId = some q ∧ Body cap q t.cur.toList _
  simp only [openBlock, Bool.false_eq_true, ite_false]
  have step := hbody.append (Body.enterBlock (Body.done ⟨body.toList, ⟨rest, rest⟩ :: frames, t.stack⟩))
  exact ⟨p, hp, by simpa only [List.append_nil] using step⟩

/-- Only labels that the successful emission actually targets constrain
its forward join stack. This avoids disallowing a value-producing block
whose label is never branched to. -/
private def LabelsAgree (s : Sites) (used : BlockId → Prop) (labels : List Label)
    (frames : List Wasm.Frame) : Prop :=
  ∀ n label, labels[n]? = some label → used label.target →
    ∃ code ks, Wasm.branchFrame n frames = some (code, ks) ∧
      (s label.target = some ⟨code, ks, label.stack⟩ ∨
        ∃ body after, code = .loop body :: after ∧
          s label.target = some ⟨body.toList, ⟨after, .loop body :: after⟩ :: ks, label.stack⟩)

private theorem LabelsAgree.extend {s u : Sites} {used : BlockId → Prop}
    {labels : List Label} {frames : List Wasm.Frame} (h : LabelsAgree s used labels frames)
    (ext : Extends s u) : LabelsAgree u used labels frames := by
  intro n l hl hu
  obtain ⟨code, ks, target, direct | restart⟩ := h n l hl hu
  · exact ⟨code, ks, target, Or.inl (ext _ _ direct)⟩
  · obtain ⟨body, after, eq, site⟩ := restart
    exact ⟨code, ks, target, Or.inr ⟨body, after, eq, ext _ _ site⟩⟩

private theorem LabelsAgree.push {s : Sites} {used : BlockId → Prop}
    {labels : List Label} {frames : List Wasm.Frame} (h : LabelsAgree s used labels frames)
    (l : Label) (k : Wasm.Frame)
    (here : used l.target → s l.target = some ⟨k.label, frames, l.stack⟩ ∨
      ∃ body after, k.label = .loop body :: after ∧
        s l.target = some ⟨body.toList, ⟨after, .loop body :: after⟩ :: frames, l.stack⟩) :
    LabelsAgree s used (l :: labels) (k :: frames) := by
  intro n label hl hu
  cases n with
  | zero =>
    change some l = some label at hl
    cases hl
    exact ⟨k.label, frames, rfl, here hu⟩
  | succ n => exact h n label hl hu

private theorem LabelsAgree.restrict {s : Sites} {p q : BlockId → Prop}
    {labels : List Label} {frames : List Wasm.Frame} (h : LabelsAgree s p labels frames)
    (sub : ∀ id, q id → p id) : LabelsAgree s q labels frames :=
  fun n l hl hu => h n l hl (sub _ hu)

private theorem Ledger.restate {cap : Nat} {pending : Pending} {t u : T} {s : Sites}
    (h : Ledger cap pending t s) (blocks : u.nextBlock = t.nextBlock)
    (cur : u.curId = t.curId) (done : u.done = t.done) : Ledger cap pending u s := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [blocks] using h.bounded
  · simpa only [cur, Done, done] using h.covered
  · simpa only [done] using h.finished

private theorem fallthrough_open (t : T) (h : t.closed = false) :
    fallthroughStack t = some t.stack := by simp [fallthroughStack, h]

private theorem appendExit {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    {id : BlockId} {nextCode : List Wasm.Instr} {frames : List Wasm.Frame}
    {labelCode : List Wasm.Instr} {ids : List ValId}
    (ledger : Ledger cap (fun i => pending i ∨ i = id) t s)
    (cur : Cursor cap t s [] (⟨nextCode, labelCode⟩ :: frames))
    (same : t.closed = false → t.stack = ids)
    (site : s id = some ⟨nextCode, frames, ids⟩) :
    let u := if t.closed then t.start id else (t.close (.jmp id [])).start id
    Ledger cap pending { u with stack := ids } s ∧ Cursor cap { u with stack := ids } s nextCode frames := by
  apply ledger.join cur _ site
  intro h
  rw [same h]
  exact .fallthrough site

private theorem joined_open (t : T) (id : BlockId) (term : Terminator) (s : List ValId) :
    ({(if t.closed then t.start id else (t.close term).start id) with stack := s} : T).closed = false := by
  split <;> rfl

private theorem join_stack (t : T) (id : BlockId) (term : Terminator) :
    (if t.closed then t.start id else (t.close term).start id).stack = t.stack := by
  split <;> rfl

private theorem join_values (t : T) (id : BlockId) (term : Terminator) :
    (if t.closed then t.start id else (t.close term).start id).nextVal = t.nextVal := by
  split <;> rfl

private theorem ledger_branch {cap : Nat} {pending : Pending} {t : T} {s : Sites}
    {frames : List Wasm.Frame} {labels : List Label} {n : Nat} {l : Label}
    (ledger : Ledger cap pending t s) (cur : Cursor cap t s [.br n] frames)
    (opened : t.closed = false) (label : labels[n]? = some l) (eq : t.stack = l.stack)
    (agree : LabelsAgree s (fun id => id ∈ l.target :: t.branchTargets) labels frames) :
    Ledger cap pending ({t with branchTargets := l.target :: t.branchTargets}.close (.jmp l.target [])) s ∧
      Cursor cap ({t with branchTargets := l.target :: t.branchTargets}.close (.jmp l.target [])) s [] frames := by
  obtain ⟨code, ks, dest, hd | hr⟩ := agree n l label List.mem_cons_self
  · have e : Ending s ⟨[.br n], frames, t.stack⟩ (.jmp l.target []) := by
      rw [eq]
      exact .branch dest hd
    obtain ⟨led, done⟩ := ledger.close cur opened e
    exact ⟨led.restate rfl rfl rfl, done⟩
  · obtain ⟨body, after, rfl, restart⟩ := hr
    have e : Ending s ⟨[.br n], frames, t.stack⟩ (.jmp l.target []) := by
      rw [eq]
      exact .loopRestart dest restart
    obtain ⟨led, done⟩ := ledger.close cur opened e
    exact ⟨led.restate rfl rfl rfl, done⟩

private theorem derive (fuel : Nat) (t u : T) (labels : List Label) (code : List Wasm.Instr)
    (h : goSeq fuel t labels code = some u) (cap : Nat) (room : u.nextVal ≤ cap)
    (valid : StackAllocated t) (opened : t.closed = false) (pending : Pending) (s : Sites)
    (frames : List Wasm.Frame) (ledger : Ledger cap pending t s) (cur : Cursor cap t s code frames)
    (agree : LabelsAgree s (fun id => id ∈ u.branchTargets) labels frames) :
    ∃ v, Extends s v ∧ Ledger cap pending u v ∧ Cursor cap u v [] frames := by
  induction fuel generalizing t u labels code pending s frames with
  | zero => rw [goSeq_zero] at h; contradiction
  | succ f ih =>
    cases code with
    | nil => rw [goSeq_nil] at h; cases h; exact ⟨s, Extends.refl s, ledger, cur⟩
    | cons i rest =>
      by_cases linear : i.linear = true
      · rw [goSeq_linear _ _ _ _ _ linear] at h
        split at h
        · contradiction
        · next mid hm =>
          have ha := goInstr_allocation hm
          have le := (goSeq_allocation _ _ _ _ _ h).1
          have space : t.nextVal < cap := by
            rw [ha.1] at le
            omega
          have ⟨l, c, op⟩ := ledger.step cur opened linear hm valid space
          obtain ⟨_, _, _, _, _, _, vmax⟩ := goInstr_isolate hm
          exact ih _ _ _ _ h room (vmax valid) op _ _ _ l c agree
      · cases i <;> try simp [Wasm.Instr.linear] at linear
        case br n =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            cases hl : labels[n]? with
            | none => simp [goSeq, hl] at h
            | some l =>
              by_cases eq : (t.stack == l.stack) = true
              · simp only [goSeq, hl, eq, ite_true, Option.some.injEq] at h
                subst u
                obtain ⟨ld, c⟩ := ledger_branch ledger cur opened hl (beq_iff_eq.mp eq) agree
                exact ⟨s, Extends.refl s, ld, c⟩
              · simp [goSeq, hl, eq] at h
        case return_ =>
          cases rest with
          | cons => simp [goSeq] at h
          | nil =>
            rw [goSeq] at h
            cases h
            obtain ⟨ld, done⟩ := ledger.close cur opened (Ending.returnExplicit [] frames t.stack)
            exact ⟨s, Extends.refl s, ld, done⟩
        case brTable targets fallback =>
          obtain ⟨selector, ids, edges, rfl, hp, ht, rfl⟩ := Smir.FromWasm.goSeq_brTable_cases h
          have ending : Ending s ⟨[.brTable targets fallback], frames, t.stack⟩
              (Smir.FromWasm.tableTerm selector edges) := by
            rw [hp]
            apply Ending.table
            intro i
            obtain ⟨selected, member⟩ := Smir.FromWasm.lowerTable_select ht i
            obtain ⟨lbl, lookup, same, eq⟩ := Smir.FromWasm.tableTarget_spec selected
            have used : lbl.target ∈ (Smir.FromWasm.closeTable t selector ids edges).branchTargets :=
              List.mem_append_left _ (eq ▸ member)
            obtain ⟨code, ks, branch, direct | restart⟩ := agree _ lbl lookup used
            · rw [eq, same] at direct
              exact ⟨_, direct, .direct branch, rfl⟩
            · obtain ⟨body, after, rfl, site⟩ := restart
              rw [eq, same] at site
              exact ⟨_, site, .restart branch, rfl⟩
          obtain ⟨ld, done⟩ := ledger.close cur opened ending
          exact ⟨s, Extends.refl s, ld.restate rfl rfl rfl, done⟩
        case call => rw [goSeq] at h; contradiction
        case callIndirect => rw [goSeq] at h; contradiction
        case block body =>
          rw [goSeq] at h
          dsimp only at h
          split at h
          · contradiction
          · next mid hm =>
            split at h
            · contradiction
            · next ids hs =>
              let dst := t.nextBlock
              let frame : Wasm.Frame := ⟨rest, rest⟩
              let p : Site := ⟨rest, frames, ids⟩
              let k : Label := ⟨dst, t.stack⟩
              let s1 := insert s dst p
              have ⟨l1, e1⟩ := ledger.add p
              have site1 : s1 dst = some p := insert_self _ _ _
              have le : mid.nextVal ≤ u.nextVal := by
                have le := (goSeq_allocation _ _ _ _ _ h).1
                exact (join_values mid dst (.jmp dst []) ▸ le)
              have keep : ∀ id ∈ mid.branchTargets, id ∈ u.branchTargets := by
                intro id hi
                have ks := (goSeq_stackAllocation _ _ _ _ _ h ?_).2
                exact ks id (by split <;> exact hi)
                have vv := (goSeq_stackAllocation _ _ _ _ _ hm valid).1
                have tv := (goSeq_allocation _ _ _ _ _ hm).1
                have space : ∀ id ∈ ids, id < mid.nextVal := by
                  rcases Smir.FromWasm.mergeStacks_member hs with live | branch | rfl
                  · rw [fallthrough_eq live]; exact vv
                  · split at branch
                    · cases branch; exact fun i hi => Nat.lt_of_lt_of_le (valid i hi) tv
                    · contradiction
                  · exact fun i hi => Nat.lt_of_lt_of_le (valid i hi) tv
                unfold StackAllocated
                split <;> exact space
              have labelAgree := (agree.restrict keep).extend e1
              have a1 := labelAgree.push k frame (by
                intro used
                have contained : mid.branchTargets.contains dst = true := List.contains_iff_mem.mpr used
                have same := (mergeStacks_agree hs).2 t.stack (by simp only [dst, contained, ite_true])
                exact Or.inl (by change s1 dst = some ⟨rest, frames, t.stack⟩; rw [same]; exact site1))
              have ⟨s2, e2, l2, c2⟩ := ih _ _ _ _ hm (Nat.le_trans le room) valid opened _ s1 _ l1
                ((cur.enterBlock opened).extend e1) a1
              have site2 := e2 dst p site1
              have same : mid.closed = false → mid.stack = ids :=
                fun op => (mergeStacks_agree hs).1 mid.stack (fallthrough_open mid op)
              have ⟨l3, c3⟩ := appendExit l2 c2 same site2
              have hv : StackAllocated { (if mid.closed then mid.start dst else (mid.close (.jmp dst [])).start dst) with stack := ids } := by
                have vv := (goSeq_stackAllocation _ _ _ _ _ hm valid).1
                have tv := (goSeq_allocation _ _ _ _ _ hm).1
                have space : ∀ id ∈ ids, id < mid.nextVal := by
                  rcases Smir.FromWasm.mergeStacks_member hs with live | branch | rfl
                  · rw [fallthrough_eq live]; exact vv
                  · split at branch
                    · cases branch; exact fun i hi => Nat.lt_of_lt_of_le (valid i hi) tv
                    · contradiction
                  · exact fun i hi => Nat.lt_of_lt_of_le (valid i hi) tv
                unfold StackAllocated
                split <;> exact space
              obtain ⟨s3, e3, l4, c4⟩ := ih _ _ _ _ h room hv (joined_open _ _ _ _) _ s2 _ l3 c3
                (agree.extend (e1.trans e2))
              exact ⟨s3, e1.trans (e2.trans e3), l4, c4⟩
        case loop body =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next bound supply _ =>
            dsimp only at h
            split at h
            · contradiction
            · next mid hm =>
              let y := t.nextBlock
              let dst := t.nextBlock + 1
              let frame : Wasm.Frame := ⟨rest, .loop body :: rest⟩
              let p : Site := ⟨body.toList, frame :: frames, t.stack⟩
              let q : Site := ⟨rest, frames, mid.stack⟩
              let s1 := insert s y p
              let s2 := insert s1 dst q
              obtain ⟨l1, e1⟩ := ledger.add p
              obtain ⟨l2, e2⟩ := l1.add q
              have ey : s2 y = some p := e2 _ _ (insert_self s y p)
              have ea : s2 dst = some q := insert_self _ _ _
              let t0 : T := { t with nextBlock := dst + 1, boundsSupply := supply, loopBoundsRev := (y, bound) :: t.loopBoundsRev }
              have l0 : Ledger cap (fun i => (pending i ∨ i = dst) ∨ i = y) t0 s2 :=
                (l2.weaken (fun _ hi => hi.elim (fun hp => hp.elim (fun h => Or.inl (Or.inl h)) Or.inr) (fun h => Or.inl (Or.inr h)))).restate rfl rfl rfl
              have c0 : Cursor cap t0 s2 (.loop body :: rest) frames := cur.extend (e1.trans e2)
              obtain ⟨lc, dc⟩ := l0.close c0 opened (Ending.loop ey)
              obtain ⟨lh, ch⟩ := lc.start dc ey
              have midValid := (goSeq_stackAllocation _ _ _ _ _ hm valid).1
              have jValid : StackAllocated (if mid.closed then mid.start dst else (mid.close (.jmp dst [])).start dst) := by
                split <;> exact midValid
              have ml : mid.nextVal ≤ u.nextVal := (join_values mid dst (.jmp dst []) ▸
                (goSeq_allocation _ _ _ _ _ h).1)
              have keep : ∀ id ∈ mid.branchTargets, id ∈ u.branchTargets := by
                intro id hi
                exact (goSeq_stackAllocation _ _ _ _ _ h jValid).2 id (by split <;> exact hi)
              have al := ((agree.restrict keep).extend (e1.trans e2)).push ⟨y, t.stack⟩ frame
                (fun _ => Or.inr ⟨body, rest, rfl, ey⟩)
              obtain ⟨s3, e3, l3, c3⟩ := ih _ _ _ _ hm (Nat.le_trans ml room) valid rfl _ s2 _ lh ch al
              have ⟨l4, c4⟩ := appendExit l3 c3 (fun _ => rfl) (e3 _ _ ea)
              have heq : (if mid.closed then mid.start dst else (mid.close (.jmp dst [])).start dst).stack = mid.stack :=
                join_stack mid dst (.jmp dst [])
              rw [← heq] at l4 c4
              have jOpen : (if mid.closed then mid.start dst else (mid.close (.jmp dst [])).start dst).closed = false := by
                split <;> rfl
              obtain ⟨s4, e4, l5, c5⟩ := ih _ _ _ _ h room jValid jOpen _ s3 _ l4 c4
                (agree.extend (e1.trans (e2.trans e3)))
              exact ⟨s4, e1.trans (e2.trans (e3.trans e4)), l5, c5⟩
        case if_ yes no =>
          rw [goSeq] at h
          split at h
          · contradiction
          · next cond incoming hp =>
            have hpop : t.stack = cond :: incoming := by
              cases hs : t.stack <;> simp_all [Smir.FromWasm.pop]
            have vin : ∀ id ∈ incoming, id < t.nextVal :=
              fun id hi => valid id (hpop ▸ List.mem_cons_of_mem cond hi)
            dsimp only at h
            split at h
            · contradiction
            · next ty hy =>
              split at h
              · contradiction
              · next tn hn =>
                split at h
                · contradiction
                · next ids hs =>
                  split at h
                  · contradiction
                  · rename_i allowed
                    let y := t.nextBlock
                    let n := t.nextBlock + 1
                    let a := t.nextBlock + 2
                    let frame : Wasm.Frame := ⟨rest, rest⟩
                    let py : Site := ⟨yes.toList, frame :: frames, incoming⟩
                    let pn : Site := ⟨no.toList, frame :: frames, incoming⟩
                    let pa : Site := ⟨rest, frames, ids⟩
                    let s1 := insert s y py
                    let s2 := insert s1 n pn
                    let s3 := insert s2 a pa
                    obtain ⟨l1, e1⟩ := ledger.add py
                    obtain ⟨l2, e2⟩ := l1.add pn
                    obtain ⟨l3, e3⟩ := l2.add pa
                    have sy : s3 y = some py := e3 _ _ (e2 _ _ (insert_self s y py))
                    have sn : s3 n = some pn := e3 _ _ (insert_self s1 n pn)
                    have sa : s3 a = some pa := insert_self _ _ _
                    have ex := e1.trans (e2.trans e3)
                    let t0 : T := { t with nextBlock := a + 1, stack := incoming }
                    let headTerm : Terminator := .brIf cond y [] n []
                    let headState : T := { t with nextBlock := a + 1 }
                    have lbase : Ledger cap (fun i => ((pending i ∨ i = a) ∨ i = n) ∨ i = y) headState s3 := by
                      apply l3.weaken
                      intro i hi
                      rcases hi with ((p | ey) | en) | ea
                      · exact Or.inl (Or.inl (Or.inl p))
                      · exact Or.inr ey
                      · exact Or.inl (Or.inr en)
                      · exact Or.inl (Or.inl (Or.inr ea))
                    have cbase : Cursor cap headState s3 (.if_ yes no :: rest) frames :=
                      cur.extend ex
                    obtain ⟨lc, dc⟩ := lbase.close cbase opened
                      (show Ending s3 ⟨.if_ yes no :: rest, frames, t.stack⟩ headTerm from by
                        rw [hpop]; exact .if_ sy sn)
                    have lhead : Ledger cap (fun i => ((pending i ∨ i = a) ∨ i = n) ∨ i = y)
                        (t0.close headTerm) s3 := lc.restate rfl rfl rfl
                    obtain ⟨ly, cy⟩ := lhead.start dc sy
                    have vy := (goSeq_stackAllocation _ _ _ _ _ hy vin).1
                    have leY := (goSeq_allocation _ _ _ _ _ hy).1
                    have vn0 : StackAllocated { (if ty.closed then ty.start n else (ty.close (.jmp a [])).start n) with stack := incoming } := by
                      intro id hi
                      have room := Nat.lt_of_lt_of_le (vin id hi) leY
                      split <;> exact room
                    have vn := (goSeq_stackAllocation _ _ _ _ _ hn vn0).1
                    have leN : ty.nextVal ≤ tn.nextVal :=
                      join_values ty n (.jmp a []) ▸ (goSeq_allocation _ _ _ _ _ hn).1
                    have va0 : StackAllocated { (if tn.closed then tn.start a else (tn.close (.jmp a [])).start a) with stack := ids } := by
                      have space : ∀ id ∈ ids, id < tn.nextVal := by
                        rcases Smir.FromWasm.mergeStacks_member hs with left | right | rfl
                        · rw [fallthrough_eq left]
                          exact fun id hi => Nat.lt_of_lt_of_le (vy id hi) leN
                        · rw [fallthrough_eq right]; exact vn
                        · exact fun id hi => Nat.lt_of_lt_of_le (vin id hi) (Nat.le_trans leY leN)
                      unfold StackAllocated
                      split <;> exact space
                    have leA : tn.nextVal ≤ u.nextVal :=
                      join_values tn a (.jmp a []) ▸ (goSeq_allocation _ _ _ _ _ h).1
                    have kn : ∀ id ∈ tn.branchTargets, id ∈ u.branchTargets := by
                      intro id hi
                      exact (goSeq_stackAllocation _ _ _ _ _ h va0).2 id (by split <;> exact hi)
                    have ky : ∀ id ∈ ty.branchTargets, id ∈ tn.branchTargets := by
                      intro id hi
                      exact (goSeq_stackAllocation _ _ _ _ _ hn vn0).2 id (by split <;> exact hi)
                    have branchIds (used : a ∈ tn.branchTargets) : ids = incoming := by
                      have ht : tn.branchTargets.contains a = true := List.contains_iff_mem.mpr used
                      by_cases eq : ids = incoming
                      · exact eq
                      · have neq : (ids != incoming) = true := bne_iff_ne.mpr eq
                        exact (allowed (by simp only [a, ht, neq, Bool.and_self])).elim
                    let label : Label := ⟨a, incoming⟩
                    have ay := ((agree.restrict (fun id hi => kn id (ky id hi))).extend ex).push label frame
                      (fun used => Or.inl (by change s3 a = some ⟨rest, frames, incoming⟩; rw [← branchIds (ky a used)]; exact sa))
                    obtain ⟨sy', ey', ly', cy'⟩ := ih _ _ _ _ hy (Nat.le_trans leN (Nat.le_trans leA room)) vin rfl _ s3 _ ly cy ay
                    have syExit := ey' _ _ sa
                    have thenEnd (op : ty.closed = false) : Ending sy' ⟨[], frame :: frames, ty.stack⟩ (.jmp a []) := by
                      rw [(mergeStacks_agree hs).1 _ (fallthrough_open ty op)]
                      exact .fallthrough syExit
                    obtain ⟨ln, cn⟩ := ly'.join cy' thenEnd (ey' _ _ sn)
                    have en := ex.trans ey'
                    have an := ((agree.restrict kn).extend en).push label frame
                      (fun used => Or.inl (by change sy' a = some ⟨rest, frames, incoming⟩; rw [← branchIds used]; exact syExit))
                    obtain ⟨sn', en', ln', cn'⟩ := ih _ _ _ _ hn (Nat.le_trans leA room) vn0
                      (joined_open _ _ _ _) _ sy' _ ln cn an
                    have ⟨la, ca⟩ := appendExit ln' cn' (fun op => (mergeStacks_agree hs).2 _ (fallthrough_open tn op))
                      (en' _ _ syExit)
                    have ea := en.trans en'
                    obtain ⟨out, eo, lo, co⟩ := ih _ _ _ _ h room va0 (joined_open _ _ _ _) _ sn' _ la ca
                      (agree.extend ea)
                    exact ⟨out, ea.trans eo, lo, co⟩

private theorem Ledger.finish {cap : Nat} {t : T} {s : Sites}
    (h : Ledger cap (fun _ => False) t s) (cur : Cursor cap t s [] []) :
    let final := if t.closed then t else t.close (.ret t.stack.reverse)
    Ledger cap (fun _ => False) final s ∧ Done final final.curId := by
  cases hc : t.closed with
  | true =>
    have done : Done t t.curId := by simpa only [Cursor, hc, ite_true] using cur
    simpa only [hc, ite_true] using And.intro h done
  | false =>
    simpa only [hc, Bool.false_eq_true, ite_false, T.close] using
      h.close cur hc (Ending.returnDone t.stack)

/-- Successful translation supplies the whole static certificate, including
value allocation and the concrete blocks read by the runtime. -/
public theorem transFunc_certified (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Smir.Func)
    (translated : Smir.FromWasm.transFunc bounds ft wf = some f) :
    ∃ sites, Certified f.nVals f.blocks sites ∧ sites f.entry = some ⟨wf.body.toList, [], []⟩ := by
  obtain ⟨t, emitted, entry, capacity, assembled, unique⟩ :=
    Smir.FromWasm.transFunc_layout bounds ft wf f translated
  let init : T := { boundsSupply := bounds }
  let p : Site := ⟨wf.body.toList, [], []⟩
  let s : Sites := insert (fun _ => none) 0 p
  have hs : s 0 = some p := insert_self _ _ _
  have ledger : Ledger f.nVals (fun _ => False) init s := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have ne : i ≠ 0 := Nat.ne_of_gt hi
      simp [s, insert, ne]
    · intro i q hq
      by_cases he : i = 0
      · exact Or.inl he
      · simp [s, insert, he] at hq
    · intro i b h; contradiction
  have cursor : Cursor f.nVals init s wf.body.toList [] := ⟨_, hs, .done _⟩
  have cap : t.nextVal ≤ f.nVals := by
    rw [capacity]
    split <;> exact Nat.le_refl _
  obtain ⟨sites, ext, annotated, last⟩ := derive _ init t [] wf.body.toList emitted f.nVals cap
    (by simp [StackAllocated, init]) rfl _ s [] ledger cursor (by intro n l h; simp at h)
  obtain ⟨final, done⟩ := annotated.finish last
  refine ⟨sites, ?_, entry ▸ ext 0 p hs⟩
  unfold Certified
  intro id point hp
  have found : Done (if t.closed then t else t.close (.ret t.stack.reverse)) id := by
    rcases final.covered id point hp with eq | impossible | hb
    · rw [eq]
      exact done
    · exact impossible.elim
    · exact hb
  obtain ⟨b, hb⟩ := found
  obtain ⟨p', q, hsite, params, body, ending⟩ := final.finished id b hb
  have e := Option.some.inj (hsite.symm.trans hp)
  subst p'
  exact ⟨b, q, Smir.FromWasm.assemble_lookup _ _ _ _ assembled unique hb, params, body, ending⟩

/-- Any non-timeout execution of a successfully compiled function has a
matching Wasm execution: the same return values or the same trap kind.
No simulation or certificate is assumed of the caller. -/
public theorem transFunc_complete (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Smir.Func) (funcs : Array Smir.Func) (fid fuel : Nat)
    (args : List Smir.Value) (mi : Wasm.ModuleInst) (ws : Wasm.St) (res : Smir.Res)
    (translated : Smir.FromWasm.transFunc bounds ft wf = some f)
    (hf : funcs[fid]? = some f) (empty : ws.stack = [])
    (ran : Smir.execFunc funcs fid fuel args ws.mem = res) (finished : res ≠ .timeout) :
    ∃ out, Reachability.Reaches mi ⟨wf.body.toList, ws⟩ out ∧ Reachability.ResultMatches out res := by
  obtain ⟨sites, cert, entry⟩ := transFunc_certified bounds ft wf f translated
  exact ControlCfg.certified_execFunc_complete mi sites funcs fid f fuel args wf.body.toList ws res
    hf cert entry empty ran finished

/-- For an accepted function, every finished Wasm run is reproduced by
SMIR at a sufficient budget derived from the source fuel. This bound is
not a validation of the declared loop bounds. -/
public theorem transFunc_preserves (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Smir.Func) (funcs : Array Smir.Func) (fid fuel : Nat)
    (args : List Smir.Value) (mi : Wasm.ModuleInst) (ws : Wasm.St) (out : Reachability.Exit)
    (translated : Smir.FromWasm.transFunc bounds ft wf = some f)
    (hf : funcs[fid]? = some f) (empty : ws.stack = [])
    (sf : Nat) (source : Reachability.ReachesAt mi ⟨wf.body.toList, ws⟩ out sf)
    (budget : 2 * Wasm.fuelWeight sf ≤ fuel) :
    Reachability.ResultMatches out (Smir.execFunc funcs fid fuel args ws.mem) := by
  obtain ⟨sites, cert, entry⟩ := transFunc_certified bounds ft wf f translated
  exact ControlCfg.certified_execFunc_preserves mi sites funcs fid f fuel args wf.body.toList ws out
    hf cert entry empty sf source budget

/-- Equality of the observable outcomes of the two interpreters when each
may use its own fuel. This makes no claim about support for rejected code. -/
public theorem transFunc_equiv (bounds : List Nat) (ft : Wasm.FuncType)
    (wf : Wasm.Func) (f : Smir.Func) (funcs : Array Smir.Func) (fid : Nat)
    (args : List Smir.Value) (mi : Wasm.ModuleInst) (ws : Wasm.St) (res : Smir.Res)
    (translated : Smir.FromWasm.transFunc bounds ft wf = some f)
    (hf : funcs[fid]? = some f) (empty : ws.stack = []) (finished : res ≠ .timeout) :
    (∃ fuel, Smir.execFunc funcs fid fuel args ws.mem = res) ↔
    ∃ out, Reachability.Reaches mi ⟨wf.body.toList, ws⟩ out ∧ Reachability.ResultMatches out res := by
  constructor
  · rintro ⟨fuel, ran⟩
    exact transFunc_complete bounds ft wf f funcs fid fuel args mi ws res translated hf empty ran finished
  · rintro ⟨out, ⟨sf, source⟩, result⟩
    have ran := transFunc_preserves bounds ft wf f funcs fid (2 * Wasm.fuelWeight sf) args mi ws out
      translated hf empty sf source (Nat.le_refl _)
    refine ⟨2 * Wasm.fuelWeight sf, ?_⟩
    generalize Smir.execFunc funcs fid (2 * Wasm.fuelWeight sf) args ws.mem = actual at ran ⊢
    cases result with
    | returned w => cases ran; rfl
    | trapped exactTrap =>
      cases ran with
      | trapped ranTrap => cases exactTrap <;> cases ranTrap <;> rfl

/-- Lift function equivalence through the actual module translator. The
same index selects the original Wasm body and its translated SMIR function. -/
public theorem transModule_equiv (bounds : List Nat) (m : Wasm.Module) (out : Smir.Module)
    (fid : Nat) (wf : Wasm.Func) (args : List Smir.Value) (mi : Wasm.ModuleInst)
    (ws : Wasm.St) (res : Smir.Res)
    (translated : Smir.FromWasm.transModule bounds m = some out)
    (lookup : m.funcs[fid]? = some wf) (empty : ws.stack = []) (finished : res ≠ .timeout) :
    (∃ fuel, Smir.execFunc out.funcs fid fuel args ws.mem = res) ↔
    ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ws⟩ exit ∧ Reachability.ResultMatches exit res := by
  obtain ⟨ft, fn, _, hfn, htrans⟩ := Smir.FromWasm.transModule_lookup bounds m out fid wf translated lookup
  exact transFunc_equiv bounds ft wf fn out.funcs fid args mi ws res htrans hfn empty finished

end Revold.Theorems.CompilerSites
