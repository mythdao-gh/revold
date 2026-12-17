module

public import Revold.Circuit.DynamicLoad

set_option autoImplicit false

namespace Revold.CleanLowering.DynamicStore

open DynamicLoad (maskedSum maskCircuit MaskSpec maskedSum_spec eval_maskedSum)

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

public abbrev Ports (n : Nat) := ProvablePair U32 (DenseBank.Ports n)
public abbrev Output (n : Nat) := ProvablePair field (fields n)

/-- Apply just the selected update. If no four-byte access fits, each byte
keeps its old value, including the bytes of a partially in-bounds word. -/
@[expose] public def update {α : Type} [Zero α] [One α] [Add α] [Sub α] [Mul α] {n : Nat}
    (offset : Nat) (bank : Vector α n) (word : U32 α) (bits : Vector α (n + 1)) : α × Vector α n :=
  (maskedSum offset bits (fun _ _ => 1), Vector.ofFn fun j : Fin n =>
    bank[j.val]'j.isLt + maskedSum offset bits (fun i _ =>
      (DenseBank.write bank (i.val + offset) word)[j.val]'j.isLt - bank[j.val]'j.isLt))

omit [Fact (p > 512)] in
private theorem eval_update {n : Nat} (env : Environment (F p)) (offset : Nat)
    (bank : Vector (Expression (F p)) n) (word : Var U32 (F p)) (bits : Vector (Expression (F p)) (n + 1)) :
    (Expression.eval env (update offset bank word bits).1,
      (update offset bank word bits).2.map (Expression.eval env)) =
      update offset (bank.map (Expression.eval env)) (eval env word) (bits.map (Expression.eval env)) := by
  have wordEval : word.map (Expression.eval env) = eval env word := by
    cases word with
    | mk a b c d => exact (U32.eval_of_literal env a b c d).symm
  apply Prod.ext
  · simp only [update, eval_maskedSum, circuit_norm]
  · apply Vector.ext
    intro j hj
    simp only [update, circuit_norm, Vector.getElem_map, Vector.getElem_ofFn, eval_maskedSum]
    apply congrArg (fun x : F p => Expression.eval env bank[j] + x)
    apply congrArg (maskedSum offset (bits.map (Expression.eval env)))
    funext i fits
    have eq := congrArg (fun b : Vector (F p) n => b[j])
      (DenseBank.map_write (Expression.eval env) bank (i.val + offset) word)
    simp only [Vector.getElem_map, wordEval] at eq
    exact congrArg (fun x : F p => x - Expression.eval env bank[j]) eq

private theorem update_spec {n offset : Nat} (range : n < 2^32) (addr : U32 (F p))
    (bank : Vector (F p) n) (word : U32 (F p)) (bits : Vector (F p) (n + 1))
    (normalized : addr.Normalized) (h : MaskSpec n addr bits) :
    update offset bank word bits =
      if (Addition32.decode addr).toNat + offset + 4 ≤ n then
        (1, DenseBank.write bank ((Addition32.decode addr).toNat + offset) word)
      else (0, bank) := by
  by_cases fits : (Addition32.decode addr).toNat + offset + 4 ≤ n
  · rw [ite_eq_left fits]
    apply Prod.ext
    · simp only [update, maskedSum_spec range addr bits normalized h, dite_eq_left fits]
    · apply Vector.ext
      intro j hj
      simp only [update, Vector.getElem_ofFn, maskedSum_spec range addr bits normalized h, dite_eq_left fits]
      ring
  · rw [ite_eq_right fits]
    apply Prod.ext
    · simp only [update, maskedSum_spec range addr bits normalized h, dite_eq_right fits]
    · apply Vector.ext
      intro j hj
      simp only [update, Vector.getElem_ofFn, maskedSum_spec range addr bits normalized h, dite_eq_right fits, add_zero]

@[expose] public def main (n offset : Nat) (input : Var (Ports n) (F p)) :
    Circuit (F p) (Var (Output n) (F p)) := do
  let bits ← maskCircuit n input.1
  let result := update offset input.2.1 input.2.2 bits
  return (result.1, result.2)

@[expose] public def circuit (n offset : Nat) (range : n < 2^32) : FormalCircuit (F p) (Ports n) (Output n) where
  main := main n offset
  Assumptions input := input.1.Normalized ∧ DenseBank.BankBytes input.2.1 ∧ input.2.2.Normalized
  Spec input out := out = if (Addition32.decode input.1).toNat + offset + 4 ≤ n then
    (1, DenseBank.write input.2.1 ((Addition32.decode input.1).toNat + offset) input.2.2) else (0, input.2.1)
  soundness := by
    unfold main
    circuit_proof_start [maskCircuit]
    have addr : eval env input_var.1 = input.1 := congrArg Prod.fst h_input
    have bank : input_var.2.1.map (Expression.eval env) = input.2.1 := congrArg (fun x => x.2.1) h_input
    have word : eval env input_var.2.2 = input.2.2 := congrArg (fun x => x.2.2) h_input
    rw [eval_pair_left_expr (β := fields n)]
    simp only [circuit_norm]
    rw [eval_update, bank, word]
    apply update_spec range _ _ _ _ h_assumptions.1
    simpa only [addr, circuit_norm] using h_holds
  completeness := by
    unfold main
    circuit_proof_start [maskCircuit]

/-- A single runtime-address store, with the address and word in argument slots. -/
@[expose] public def program (offset : Nat) : Fmir.Program :=
  ⟨0, 2, #[⟨[], #[.store offset 0 1], .ret []⟩]⟩

public theorem exec (offset : Nat) (base word : UInt32) (mem : ByteArray) :
    Fmir.exec (program offset) 1 [.i32 base, .i32 word] mem =
      if base.toNat + offset + 4 ≤ mem.size then
        .ret [] (Smir.writeU32Le mem (base.toNat + offset) word) else .trap .outOfBounds := by
  let st : Smir.St := ⟨#[.i32 base, .i32 word], mem⟩
  change Fmir.run (program offset).arms 1 0 st = _
  have step : Fmir.step (program offset).arms 0 st =
      if base.toNat + offset + 4 ≤ mem.size then
        .ret [] (Smir.writeU32Le mem (base.toNat + offset) word) else .trap .outOfBounds := by
    change (match Smir.runInstrsFrom st #[.store offset 0 1] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    have store : Smir.stepInstr st (.store offset 0 1) =
        if base.toNat + offset + 4 ≤ mem.size then
          Except.ok { st with mem := Smir.writeU32Le mem (base.toNat + offset) word }
        else Except.error Smir.Trap.outOfBounds := rfl
    by_cases fits : base.toNat + offset + 4 ≤ mem.size <;>
      simp only [Theorems.StraightLine.execFrom, store, fits, ite_true, ite_false]
  rw [Fmir.run, step]
  by_cases fits : base.toNat + offset + 4 ≤ mem.size <;> simp only [fits, ite_true, ite_false]

/-- A satisfying result yields the exact final memory or the exact trap. -/
public theorem exec_of_spec {n offset : Nat} (range : n < 2^32) (input : Ports n (F p)) (out : Output n (F p))
    (valid : (circuit n offset range).Assumptions input) (spec : (circuit n offset range).Spec input out) :
    DenseBank.BankBytes out.2 ∧
      Fmir.exec (program offset) 1 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode input.2.1) =
        if out.1 = 1 then .ret [] (DenseBank.decode out.2) else .trap .outOfBounds := by
  change out = (if (Addition32.decode input.1).toNat + offset + 4 ≤ n then
      (1, DenseBank.write input.2.1 ((Addition32.decode input.1).toNat + offset) input.2.2) else (0, input.2.1)) at spec
  rw [exec, DenseBank.size_decode, spec]
  by_cases fits : (Addition32.decode input.1).toNat + offset + 4 ≤ n
  · simp only [ite_eq_left fits, ite_true]
    exact ⟨DenseBank.write_normalized _ _ _ valid.2.1 valid.2.2,
      congrArg (Smir.Res.ret []) (DenseBank.decode_write _ _ _ valid.2.2).symm⟩
  · simp only [ite_eq_right fits, zero_ne_one, ite_false]
    exact ⟨valid.2.1, trivial⟩

/-- Recognize the complete single-store program, including both operand slots. -/
@[expose] public def offsetOf (candidate : Fmir.Program) : Option Nat :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 2, [⟨[], body, .ret []⟩] =>
    match body.toList with
    | [.store offset 0 1] => some offset
    | _ => none
  | _, _, _ => none

public theorem offsetOf_eq {candidate : Fmir.Program} {offset : Nat}
    (found : offsetOf candidate = some offset) : candidate = program offset := by
  cases candidate with
  | mk entry slots arms =>
    unfold offsetOf at found
    split at found
    · rename_i body he hs ha
      split at found
      · rename_i off hb
        cases found
        have armsEq := congrArg List.toArray ha
        have bodyEq := congrArg List.toArray hb
        simp at armsEq bodyEq
        change entry = 0 at he
        change slots = 2 at hs
        rw [he, hs, armsEq, bodyEq]
        rfl
      · contradiction
    · contradiction

/-- Check the layout and capacity. A bad runtime address is a trap, not a
compiler refusal. -/
@[expose] public def lower (n : Nat) (candidate : Fmir.Program) :
    Option (FormalCircuit (F p) (Ports n) (Output n)) := do
  let offset ← offsetOf candidate
  if range : n < 2^32 then some (circuit n offset range) else none

public theorem lower_exec {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (Output n)} (lowered : lower n candidate = some c)
    (input : Ports n (F p)) (out : Output n (F p)) (valid : c.Assumptions input) (spec : c.Spec input out) :
    DenseBank.BankBytes out.2 ∧
      Fmir.exec candidate 1 [.i32 (Addition32.decode input.1), .i32 (Addition32.decode input.2.2)]
        (DenseBank.decode input.2.1) =
          if out.1 = 1 then .ret [] (DenseBank.decode out.2) else .trap .outOfBounds := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some offset =>
    simp [found] at lowered
    obtain ⟨range, rfl⟩ := lowered
    rw [offsetOf_eq found]
    exact exec_of_spec range input out valid spec

public theorem lower_interactions {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (Output n)} (lowered : lower n candidate = some c)
    (vars : Var (Ports n) (F p)) (start : Nat) : ((c.main vars).operations start).interactions = [] := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some offset =>
    simp [found] at lowered
    obtain ⟨range, rfl⟩ := lowered
    simp [circuit, main, circuit_norm, FormalCircuit.toSubcircuit_interactions, DynamicLoad.mask_interactions]

public theorem lower_computable {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (Output n)} (lowered : lower n candidate = some c)
    (vars : Var (Ports n) (F p)) (start : Nat)
    (reads : ProverEnvironment.OnlyAccessedBelow start
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment vars.1)) :
    (c.main vars).ComputableWitnesses start := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some offset =>
    simp [found] at lowered
    obtain ⟨range, rfl⟩ := lowered
    intro env other
    have dep := DynamicLoad.mask_computable n start vars.1 reads env other
    simpa only [circuit, main, Circuit.operations, circuit_norm, Operations.ComputableWitnesses,
      Operations.forAllFlat, FormalCircuit.toSubcircuit, Operations.forAll_toFlat_iff,
      Operations.toNested_toFlat] using dep

end Revold.CleanLowering.DynamicStore
