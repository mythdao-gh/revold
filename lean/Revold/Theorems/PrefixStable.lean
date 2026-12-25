/-
Revold Theorems: SMIR prefix stability.

An appended trailing frame of slots is never read or written by a function
whose every slot lies below its frame size (`Relocate.SlotsBelow`). This is
what lets an inner spliced program (whose environment is
`callerSlots + callee.nVals` wide) simulate a smaller SMIR function, i.e. the
prerequisite for nested / dependency-order call inlining.
-/
module
public import Revold.Theorems.Relocate
public import Revold.Theorems.Cfg
public import Revold.Theorems.InlineFunc

set_option autoImplicit false

namespace Revold.Theorems.PrefixStable
open Revold.Smir
open Revold.Theorems.Relocate

/-- Carry an appended suffix through a result. -/
@[expose] public def appendRes (after : Array Value) : Res → Res
  | .timeout => .timeout
  | .trap t => .trap t
  | .ret vals m => .ret vals m
  | .ok s => .ok ⟨s.env ++ after, s.mem⟩

private theorem readAppend {st : St} {after : Array Value} {v : ValId}
    (h : v < st.env.size) :
    (⟨st.env ++ after, st.mem⟩ : St).env[v]? = st.env[v]? :=
  Array.getElem?_append_left h

private theorem lt_of_mem {x n : Nat} {l : List ValId}
    (hl : l.all (· < n) = true) (hx : x ∈ l) : x < n :=
  decide_eq_true_eq.mp (List.all_eq_true.mp hl x hx)

/-- Binding parameters preserves the frame size. -/
public theorem bindParams_size (blocks : Array Block) (bid : BlockId) (args : List ValId)
    (st next : St) (h : bindParams blocks bid args st = some next) :
    next.env.size = st.env.size := by
  cases hb : blocks[bid]? with
  | none => simp [bindParams, hb] at h
  | some b =>
    have hba : bindArgs b.params args st = some next := by simpa [bindParams, hb] using h
    exact Revold.Theorems.InlineFunc.bindArgs_size b.params args st next hba

/-- Prefix stability of the SMIR block-CFG evaluator: for a call-free function
whose slots all lie below `n`, an appended trailing frame of slots is never
read or written. Proved by mutual induction on fuel for both `execBlock` and
`execTerm`. -/
public theorem exec_append (blocks : Array Block) (funcs : Array Func)
    (n : Nat) (below : SlotsBelow blocks n = true) :
    ∀ (g : CfgFuel),
      (∀ (bid : BlockId) (st : St) (after : Array Value), st.env.size = n →
        execBlock blocks funcs g bid ⟨st.env ++ after, st.mem⟩ =
          appendRes after (execBlock blocks funcs g bid st)) ∧
      (∀ (term : Terminator) (st : St) (after : Array Value),
        (termSlots term).all (· < n) = true →
        termCallFree term = true →
        st.env.size = n →
        execTerm blocks funcs g term ⟨st.env ++ after, st.mem⟩ =
          appendRes after (execTerm blocks funcs g term st)) := by
  intro g
  induction g with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro bid st after room; simp only [execBlock, appendRes]
    · intro term st after tslot cfree room; simp only [execTerm, appendRes]
  | succ f ih =>
    refine ⟨?_, ?_⟩
    · intro bid st after room
      cases hb : blocks[bid]? with
      | none => simp only [execBlock, hb, appendRes]
      | some b =>
        simp only [execBlock, hb]
        obtain ⟨hbody, _, htslot, hcfree⟩ := slotsBelow_of_mem blocks n below bid b hb
        have hbody' : Smir.Relocate.fits st.env.size b.body = true := by rwa [room]
        have hrun := Revold.Theorems.Relocate.runInstrs_append st after b.body hbody'
        cases hr : runInstrsFrom st b.body 0 with
        | error t =>
          rw [hr] at hrun
          dsimp only [Except.map] at hrun
          simp only [hrun, appendRes]
        | ok next =>
          rw [hr] at hrun
          dsimp only [Except.map] at hrun
          have nextRoom : next.env.size = n := by
            have := Revold.Theorems.Relocate.runInstrs_size b.body st next hr
            rwa [room] at this
          simp only [hrun, appendRes]
          exact ih.2 b.term next after htslot hcfree nextRoom
    · intro term st after tslot cfree room
      simp only [termSlots] at tslot
      cases term with
      | call a b c d e => simp [termCallFree] at cfree
      | callIndirect a b c d e g' => simp [termCallFree] at cfree
      | ret vals =>
        simp only [execTerm, appendRes]
        have h : vals.map (fun v => (⟨st.env ++ after, st.mem⟩ : St).env[v]?.getD (.i32 0)) =
            vals.map (fun v => st.env[v]?.getD (.i32 0)) := by
          apply List.map_congr_left
          intro v hv
          rw [readAppend (by rw [room]; exact lt_of_mem tslot hv)]
        simp only [h]
      | jmp dst args =>
        simp only [execTerm, appendRes]
        have argsRoom : args.all (· < n) = true := by
          rw [List.all_eq_true]; intro x hx
          exact decide_eq_true (lt_of_mem tslot hx)
        have bpa := bindParams_append blocks n below dst args st after room argsRoom
        cases bp : bindParams blocks dst args st with
        | none => rw [bpa, bp]; simp
        | some next =>
          rw [bpa, bp]; simp only [Option.map_some]
          exact ih.1 dst next after (by
            have := bindParams_size blocks dst args st next bp; rwa [room] at this)
      | brIf cond yes ya no na =>
        simp only [execTerm, appendRes]
        have condLt : cond < st.env.size := by
          rw [room]; exact lt_of_mem tslot (by simp)
        simp only [readAppend condLt]
        cases hcv : st.env[cond]? with
        | none => rfl
        | some v =>
          cases v with
          | i32 c =>
            have yaRoom : ya.all (· < n) = true := by
              rw [List.all_eq_true]; intro x hx
              exact decide_eq_true (lt_of_mem tslot (by simp [hx]))
            have naRoom : na.all (· < n) = true := by
              rw [List.all_eq_true]; intro x hx
              exact decide_eq_true (lt_of_mem tslot (by simp [hx]))
            by_cases hc : (c != 0) = true
            · simp only [hc, ite_true]
              have bpa := bindParams_append blocks n below yes ya st after room yaRoom
              cases bp : bindParams blocks yes ya st with
              | none => rw [bpa, bp]; simp
              | some next =>
                rw [bpa, bp]; simp only [Option.map_some]
                exact ih.1 yes next after (by
                  have := bindParams_size blocks yes ya st next bp; rwa [room] at this)
            · simp only [hc]
              have bpa := bindParams_append blocks n below no na st after room naRoom
              cases bp : bindParams blocks no na st with
              | none => rw [bpa, bp]; simp
              | some next =>
                rw [bpa, bp]; simp only [Option.map_some]
                exact ih.1 no next after (by
                  have := bindParams_size blocks no na st next bp; rwa [room] at this)
          | i64 _ => rfl
          | funcref _ => rfl
          | externref _ => rfl
      | switch sel targets dflt args =>
        simp only [execTerm, appendRes]
        have selLt : sel < st.env.size := by
          rw [room]; exact lt_of_mem tslot (by simp)
        simp only [readAppend selLt]
        cases hsv : st.env[sel]? with
        | none => rfl
        | some v =>
          cases v with
          | i32 c =>
            dsimp only
            have argsRoom : args.all (· < n) = true := by
              rw [List.all_eq_true]; intro x hx
              exact decide_eq_true (lt_of_mem tslot (by simp [hx]))
            have bpa := bindParams_append blocks n below
              (targets[c.toNat]?.getD dflt) args st after room argsRoom
            cases bp : bindParams blocks (targets[c.toNat]?.getD dflt) args st with
            | none => rw [bpa, bp]; simp
            | some next =>
              rw [bpa, bp]; simp only [Option.map_some]
              exact ih.1 (targets[c.toNat]?.getD dflt) next after (by
                have := bindParams_size blocks _ args st next bp; rwa [room] at this)
          | i64 _ => rfl
          | funcref _ => rfl
          | externref _ => rfl

/-- The block-CFG corollary: a call-free function's run ignores an appended frame. -/
public theorem execBlock_append (blocks : Array Block) (funcs : Array Func)
    (n : Nat) (below : SlotsBelow blocks n = true) (fuel : CfgFuel)
    (bid : BlockId) (st : St) (after : Array Value) (room : st.env.size = n) :
    execBlock blocks funcs fuel bid ⟨st.env ++ after, st.mem⟩ =
      appendRes after (execBlock blocks funcs fuel bid st) :=
  (exec_append blocks funcs n below fuel).1 bid st after room

end Revold.Theorems.PrefixStable
