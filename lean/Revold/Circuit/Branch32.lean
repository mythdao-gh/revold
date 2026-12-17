module

public import Revold.Circuit.Addition32
public import Clean.Gadgets.IsZero

set_option autoImplicit false

namespace Revold.CleanLowering.Branch32

/-- Read an i32 selector, then return only the selected arm's constant. -/
@[expose] public def program (yes no : UInt32) : Fmir.Program :=
  ⟨0, 2, #[⟨[], #[], .branch 0 1 [] 2 []⟩,
             ⟨[], #[.const32 yes 1], .ret [1]⟩,
             ⟨[], #[.const32 no 1], .ret [1]⟩]⟩

public theorem exec (selector yes no : UInt32) (mem : ByteArray) :
    Fmir.exec (program yes no) 2 [.i32 selector] mem =
      .ret [.i32 (if selector = 0 then no else yes)] mem := by
  let st : Smir.St := ⟨#[.i32 selector, .i32 0], mem⟩
  change Fmir.run (program yes no).arms 2 0 st = _
  rw [Fmir.run]
  have onYes : Fmir.run (program yes no).arms 1 1 st = .ret [.i32 yes] mem := by
    rw [Fmir.run]
    have step : Fmir.step (program yes no).arms 1 st = .ret [.i32 yes] mem := by
      change (match Smir.runInstrsFrom st #[.const32 yes 1] 0 with
        | .error t => Fmir.Step.trap t
        | .ok s => Fmir.Step.ret [s.env[1]?.getD (.i32 0)] s.mem) = _
      rw [Theorems.Cfg.runInstrsFrom_zero]
      rfl
    rw [step]
  have onNo : Fmir.run (program yes no).arms 1 2 st = .ret [.i32 no] mem := by
    rw [Fmir.run]
    have step : Fmir.step (program yes no).arms 2 st = .ret [.i32 no] mem := by
      change (match Smir.runInstrsFrom st #[.const32 no 1] 0 with
        | .error t => Fmir.Step.trap t
        | .ok s => Fmir.Step.ret [s.env[1]?.getD (.i32 0)] s.mem) = _
      rw [Theorems.Cfg.runInstrsFrom_zero]
      rfl
    rw [step]
  have dispatch : Fmir.step (program yes no).arms 0 st =
      (if selector != 0 then .next 1 st else .next 2 st) := by
    change (match Smir.runInstrsFrom st #[] 0 with
      | .error t => Fmir.Step.trap t
      | .ok (s : Smir.St) => match s.env[0]? with
        | some (Smir.Value.i32 c) => if c != 0 then Fmir.jump (program yes no).arms 1 [] s
                        else Fmir.jump (program yes no).arms 2 [] s
        | _ => .trap .unreachable) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    rfl
  rw [dispatch]
  by_cases zero : selector = 0
  · simpa [zero] using onNo
  · have nonzero : (selector != 0) = true := bne_iff_ne.mpr zero
    simpa [nonzero, zero] using onYes

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- A single constrained zero test controls all four selected limbs. -/
@[expose] public def main (yes no : UInt32) (selector : Var U32 (F p)) : Circuit (F p) (Var U32 (F p)) := do
  let z ← Gadgets.IsZero.circuit (M := U32) selector
  let a := ProvableType.const (M := U32) (U32.fromUInt32 (p := p) yes)
  let b := ProvableType.const (M := U32) (U32.fromUInt32 (p := p) no)
  return ⟨a.x0 + z * (b.x0 - a.x0), a.x1 + z * (b.x1 - a.x1),
    a.x2 + z * (b.x2 - a.x2), a.x3 + z * (b.x3 - a.x3)⟩

@[expose] public def select (yes no : UInt32) : FormalCircuit (F p) U32 U32 where
  main := main yes no
  Assumptions selector := selector.Normalized
  Spec selector out := out = U32.fromUInt32 (if Addition32.decode selector = 0 then no else yes)
  soundness := by
    unfold main
    circuit_proof_start [Gadgets.IsZero.circuit]
    have test := h_holds trivial
    change _ = (if _ = (0 : U32 (F p)) then 1 else 0) at test
    have zeros (s : U32 (F p)) (valid : s.Normalized) : Addition32.decode s = 0 ↔ s = 0 := by
      rw [← UInt32.toNat_inj, Addition32.decode_toNat s valid]
      exact (U32.value_zero_iff_zero valid).trans (by rw [U32.value_zero])
    have const_eval (x : UInt32) :
        let a := ProvableType.const (M := U32) (U32.fromUInt32 (p := p) x)
        U32.mk (Expression.eval env a.x0) (Expression.eval env a.x1)
          (Expression.eval env a.x2) (Expression.eval env a.x3) = U32.fromUInt32 x := by
      dsimp only
      rw [← U32.eval_of_literal]
      cases h : ProvableType.const (M := U32) (U32.fromUInt32 (p := p) x) with
      | mk a b c d => rw [← h]; exact ProvableType.eval_const
    by_cases hz : Addition32.decode input = 0
    · have hz' := (zeros _ h_assumptions).mp hz
      simp only [hz', ite_true] at test
      rw [test]
      simpa [hz, circuit_norm] using const_eval no
    · have hn : input ≠ 0 := fun e => hz ((zeros _ h_assumptions).mpr e)
      simp only [hn, ite_false] at test
      rw [test]
      simpa [hz, circuit_norm] using const_eval yes
  completeness := by
    unfold main
    circuit_proof_start [Gadgets.IsZero.circuit]
    trivial

/-- Reuse the proven selector constraints with the actual FMIR outcome as
specification, leaving the input's normalization assumption explicit. -/
public def circuit (yes no : UInt32) : FormalCircuit (F p) U32 U32 where
  base := (select yes no).base
  Assumptions := (select yes no).Assumptions
  Spec selector out := out.Normalized ∧ ∀ mem,
    Fmir.exec (program yes no) 2 [.i32 (Addition32.decode selector)] mem =
      .ret [.i32 (Addition32.decode out)] mem
  soundness := by
    intro offset env vars input evaluated valid holds
    have checked := (select yes no).soundness offset env vars input evaluated valid holds
    let out := eval env ((select yes no).base.output vars offset)
    have correct : out = U32.fromUInt32 (if Addition32.decode input = 0 then no else yes) := checked.1
    have hnorm : out.Normalized := by rw [correct]; exact U32.fromUInt32_normalized _
    refine ⟨⟨hnorm, fun mem => ?_⟩, checked.2⟩
    change Fmir.exec (program yes no) 2 [.i32 (Addition32.decode input)] mem =
      .ret [.i32 (Addition32.decode out)] mem
    rw [exec, correct, Addition32.decode_encode]
  completeness := (select yes no).completeness

/-- Read the two constants only after checking the entire dispatcher shape. -/
@[expose] public def armsOf (candidate : Fmir.Program) : Option (UInt32 × UInt32) :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 2, [⟨[], first, .branch 0 1 [] 2 []⟩, ⟨[], yes, .ret [1]⟩, ⟨[], no, .ret [1]⟩] =>
    match first.toList, yes.toList, no.toList with
    | [], [.const32 a 1], [.const32 b 1] => some (a, b)
    | _, _, _ => none
  | _, _, _ => none

public theorem armsOf_eq {candidate : Fmir.Program} {a b : UInt32}
    (accepted : armsOf candidate = some (a, b)) : candidate = program a b := by
  cases candidate with
  | mk entry slots arms =>
    unfold armsOf at accepted
    split at accepted
    · rename_i first yes no he hs ha
      split at accepted
      · rename_i av bv hf hy hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
        have harms := congrArg List.toArray ha
        have hfirst := congrArg List.toArray hf
        have hyes := congrArg List.toArray hy
        have hno := congrArg List.toArray hn
        simp at harms hfirst hyes hno
        change entry = 0 at he
        change slots = 2 at hs
        rw [he, hs, harms, hfirst, hyes, hno]
        rfl
      · contradiction
    · contradiction

@[expose] public def lower (candidate : Fmir.Program) : Option (FormalCircuit (F p) U32 U32) :=
  (armsOf candidate).map fun (a, b) => circuit a b

/-- Connect the selected circuit to the actual program supplied to lowering. -/
public theorem lower_spec (candidate : Fmir.Program) (c : FormalCircuit (F p) U32 U32)
    (lowered : lower candidate = some c) (input out : U32 (F p)) :
    c.Spec input out ↔ out.Normalized ∧ ∀ mem,
      Fmir.exec candidate 2 [.i32 (Addition32.decode input)] mem =
        .ret [.i32 (Addition32.decode out)] mem := by
  unfold lower at lowered
  cases h : armsOf candidate with
  | none => simp [h] at lowered
  | some pair =>
    obtain ⟨a, b⟩ := pair
    simp [h] at lowered
    subst c
    rw [armsOf_eq h]
    rfl

end Revold.CleanLowering.Branch32
