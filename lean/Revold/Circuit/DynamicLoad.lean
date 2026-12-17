module

public import Clean.Gadgets.IsEqual
public import Revold.Circuit.DenseBank

set_option autoImplicit false

namespace Revold.CleanLowering.DynamicLoad

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

public abbrev Ports (n : Nat) := ProvablePair U32 (fields n)
public abbrev Result := ProvablePair field U32

/-- Compare the whole word, not its residue in the circuit field. The final
entry is a sentinel so that even an empty bank uses a nonempty scan. -/
@[expose] public def test (addr : Var U32 (F p)) (i : Nat) : Circuit (F p) (Expression (F p)) :=
  Gadgets.IsEqual.circuit (α := U32)
    (addr, ProvableType.const (M := U32) (U32.fromUInt32 (UInt32.ofNat i)))

@[expose] public def masks (n : Nat) (addr : Var U32 (F p)) : Circuit (F p) (Var (fields (n + 1)) (F p)) :=
  Circuit.mapFinRange (n + 1) fun i => test addr i.val

@[expose] public def MaskSpec (n : Nat) (addr : U32 (F p)) (out : Vector (F p) (n + 1)) : Prop :=
  ∀ i : Fin (n + 1), out[i.val]'i.isLt = if addr = U32.fromUInt32 (UInt32.ofNat i.val) then 1 else 0

@[expose] public def maskCircuit (n : Nat) : FormalCircuit (F p) U32 (fields (n + 1)) where
  main := masks n
  requirementsChannelsLawful := by
    simp [masks, test, Gadgets.IsEqual.circuit, circuit_norm]
  Spec := MaskSpec n
  soundness := by
    unfold masks test
    circuit_proof_start [Gadgets.IsEqual.circuit]
    intro i
    have eq := h_holds i trivial
    simpa only [circuit_norm, h_input, Gadgets.IsEqual.Spec, Vector.getElem_mapFinRange,
      Vector.getElem_map] using eq
  completeness := by
    unfold masks test
    circuit_proof_start [Gadgets.IsEqual.circuit]
    intro i
    trivial

omit [Fact (p > 512)] in
private theorem zeroComputable (start : Nat) (addr : Var U32 (F p))
    (reads : ProverEnvironment.OnlyAccessedBelow start
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment addr)) :
    (Gadgets.IsZero.main addr).ComputableWitnesses start := by
  intro env other
  unfold Operations.ComputableWitnesses Operations.forAllFlat Gadgets.IsZero.main
  rw [Circuit.foldlRange.forAll]
  intro i
  simp only [circuit_norm, FormalCircuit.toSubcircuit, Gadgets.IsZeroField.circuit, Operations.toFlat, FlatOperation.forAll]
  have limb (k : Nat) (hk : start ≤ k) (same : ProverEnvironment.AgreesBelow k env other) :
      Expression.eval env.toEnvironment (toElements (M := U32) addr)[i.val] =
        Expression.eval other.toEnvironment (toElements (M := U32) addr)[i.val] := by
    have eq := reads env other (ProverEnvironment.agreesBelow_of_le same hk)
    dsimp only at eq
    rw [ProvableType.getElem_eval_toElements, ProvableType.getElem_eval_toElements, eq]
  refine ⟨?_, ?_, ?_⟩
  · intro agree
    have same := limb _ (by omega) agree
    have invEq {x y : F p} (dx : Decidable (x = 0)) (dy : Decidable (y = 0)) (h : x = y) :
        (if @decide (x = 0) dx = true then (0 : F p) else x⁻¹) =
          (if @decide (y = 0) dy = true then (0 : F p) else y⁻¹) := by
      subst y
      rw [Subsingleton.elim dx dy]
    exact congrArg (fun x : F p => #[x]) (invEq _ _ same)
  · intro agree
    rw [limb _ (by omega) agree, agree _ (by omega)]
  · simp [FormalAssertion.toSubcircuit, Gadgets.Equality.main, circuit_norm, Operations.toFlat,
      FlatOperation.forAll, Circuit.forEach]

omit [Fact (p > 512)] in
/-- Address comparison witnesses depend only on the input and earlier local wires. -/
public theorem mask_computable (n start : Nat) (addr : Var U32 (F p))
    (reads : ProverEnvironment.OnlyAccessedBelow start
      (fun env : ProverEnvironment (F p) => eval env.toEnvironment addr)) :
    ((maskCircuit n).main addr).ComputableWitnesses start := by
  intro env other
  unfold Operations.ComputableWitnesses Operations.forAllFlat
  change Operations.forAll start _ ((masks n addr).operations start)
  unfold masks
  rw [Circuit.mapFinRange.forAll]
  intro j
  simp only [test, circuit_norm, FormalCircuit.toSubcircuit, Gadgets.IsEqual.circuit, Gadgets.IsEqual.main]
  rw [Operations.forAll_toFlat_iff]
  apply zeroComputable _ _ _ env other
  intro e e' agree
  have same := reads e e' (ProverEnvironment.agreesBelow_of_le agree (Nat.le_add_right ..))
  dsimp only at same ⊢
  rw [ProvableType.ext_iff]
  intro i hi
  rw [← ProvableType.getElem_eval_toElements, ← ProvableType.getElem_eval_toElements]
  simp only [ProvableType.toElements_fromElements, Gadgets.IsEqual.diffs, Vector.getElem_mapFinRange,
    circuit_norm]
  have atLimb (x : Var U32 (F p)) (ev : Environment (F p)) :
      Expression.eval ev (toElements (M := U32) x)[i] = (toElements (M := U32) (eval ev x : U32 (F p)))[i] :=
    ProvableType.getElem_eval_toElements (α := U32) x i hi
  rw [atLimb, atLimb, atLimb, atLimb, same,
    ProvableType.eval_const (α := U32), ProvableType.eval_const (α := U32)]

/-- Sum weighted values only for candidates whose entire word fits. -/
@[expose] public def maskedSum {α : Type} [Zero α] [Add α] [Mul α] {n : Nat}
    (offset : Nat) (bits : Vector α (n + 1)) (f : (i : Fin (n + 1)) → i.val + offset + 4 ≤ n → α) : α :=
  (List.ofFn fun i : Fin (n + 1) =>
    if fits : i.val + offset + 4 ≤ n then (bits[i.val]'i.isLt) * f i fits else 0).sum

@[expose] public def collect {α : Type} [Zero α] [One α] [Add α] [Mul α] {n : Nat}
    (offset : Nat) (bank : Vector α n) (bits : Vector α (n + 1)) : α × U32 α :=
  let limb (f : U32 α → α) := maskedSum offset bits fun i fits => f (DenseBank.read bank (i.val + offset) fits)
  (maskedSum offset bits (fun _ _ => 1), ⟨limb U32.x0, limb U32.x1, limb U32.x2, limb U32.x3⟩)

omit [Fact (p > 512)] in
private theorem eval_sum (env : Environment (F p)) (xs : List (Expression (F p))) :
    Expression.eval env xs.sum = (xs.map (Expression.eval env)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.sum_cons, List.map_cons, circuit_norm, ih]

omit [Fact (p > 512)] in
public theorem eval_maskedSum {n : Nat} (env : Environment (F p)) (offset : Nat)
    (bits : Vector (Expression (F p)) (n + 1)) (f : (i : Fin (n + 1)) → i.val + offset + 4 ≤ n → Expression (F p)) :
    Expression.eval env (maskedSum offset bits f) =
      maskedSum offset (bits.map (Expression.eval env)) (fun i fits => Expression.eval env (f i fits)) := by
  simp only [maskedSum, eval_sum, List.map_ofFn, Function.comp_def]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  by_cases fits : i.val + offset + 4 ≤ n <;> simp [fits, circuit_norm]

omit [Fact (p > 512)] in
private theorem eval_collect {n : Nat} (env : Environment (F p)) (offset : Nat)
    (bank : Vector (Expression (F p)) n) (bits : Vector (Expression (F p)) (n + 1)) :
    eval env (collect offset bank bits : Var Result (F p)) =
      collect offset (bank.map (Expression.eval env)) (bits.map (Expression.eval env)) := by
  simp only [collect, circuit_norm, U32.eval_of_literal, eval_maskedSum, DenseBank.read, Vector.getElem_map]

/-- The mask selects one natural index; the offset is added without wrapping. -/
public theorem maskedSum_spec {n offset : Nat} (range : n < 2^32)
    (addr : U32 (F p)) (bits : Vector (F p) (n + 1))
    (normalized : addr.Normalized) (h : MaskSpec n addr bits)
    (f : (i : Fin (n + 1)) → i.val + offset + 4 ≤ n → F p) :
    maskedSum offset bits f =
      if fits : (Addition32.decode addr).toNat + offset + 4 ≤ n then
        f ⟨(Addition32.decode addr).toNat, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ offset) (Nat.le_add_right _ 4)) fits)⟩ fits
      else 0 := by
  let a := (Addition32.decode addr).toNat
  have match_index (i : Fin (n + 1)) : addr = U32.fromUInt32 (UInt32.ofNat i.val) ↔ i.val = a := by
    have small : i.val < UInt32.size := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) range
    have natEq : (UInt32.ofNat i.val).toNat = i.val := UInt32.toNat_ofNat_of_lt' small
    constructor
    · intro eq
      have same := congrArg (fun x : U32 (F p) => (Addition32.decode x).toNat) eq
      rw [Addition32.decode_encode, natEq] at same
      exact same.symm
    · intro eq
      apply U32.value_injective_on_normalized _ _ normalized (U32.fromUInt32_normalized _)
      rw [U32.value_fromUInt32, natEq, eq]
      exact (Addition32.decode_toNat _ normalized).symm
  have bit (i : Fin (n + 1)) : bits[i.val]'i.isLt = if i.val = a then (1 : F p) else 0 := by
    have hmask := h i
    by_cases eq : i.val = a
    · exact (hmask.trans (ite_eq_left ((match_index i).mpr eq))).trans (ite_eq_left eq).symm
    · have ne : addr ≠ U32.fromUInt32 (UInt32.ofNat i.val) := fun same => eq ((match_index i).mp same)
      exact (hmask.trans (ite_eq_right ne)).trans (ite_eq_right eq).symm
  unfold maskedSum
  rw [List.sum_ofFn]
  by_cases fits : a + offset + 4 ≤ n
  · have bound : a < n + 1 := by omega
    let j : Fin (n + 1) := ⟨a, bound⟩
    change _ = (if ok : a + offset + 4 ≤ n then f j ok else 0)
    rw [dite_eq_left fits, Finset.sum_eq_single j]
    · have on : bits[j.val]'j.isLt = 1 := (bit j).trans (ite_eq_left (show j.val = a from rfl))
      have row : j.val + offset + 4 ≤ n := fits
      rw [dite_eq_left row, on, one_mul]
    · intro i _ hi
      have off := (bit i).trans (ite_eq_right (fun eq => hi (Fin.ext eq)))
      split
      · rw [off, zero_mul]
      · rfl
    · simp
  · rw [dite_eq_right fits]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i inside
      have ne : i.val ≠ a := fun eq => fits (eq ▸ inside)
      rw [(bit i).trans (ite_eq_right ne), zero_mul]
    · rfl

private theorem collect_spec {n offset : Nat} (range : n < 2^32)
    (addr : U32 (F p)) (bank : Vector (F p) n) (bits : Vector (F p) (n + 1))
    (normalized : addr.Normalized) (h : MaskSpec n addr bits) :
    collect offset bank bits =
      if fits : (Addition32.decode addr).toNat + offset + 4 ≤ n then
        (1, DenseBank.read bank ((Addition32.decode addr).toNat + offset) fits)
      else (0, 0) := by
  by_cases fits : (Addition32.decode addr).toNat + offset + 4 ≤ n
  · simp only [collect, maskedSum_spec range addr bits normalized h, dite_eq_left fits]
  · simp only [collect, maskedSum_spec range addr bits normalized h, dite_eq_right fits]
    rfl

/-- A success bit and a word; on failure the word is canonically zero. -/
@[expose] public def main (n offset : Nat) (input : Var (Ports n) (F p)) :
    Circuit (F p) (Var Result (F p)) := do
  let bits ← maskCircuit n input.1
  return collect offset input.2 bits

@[expose] public def circuit (n offset : Nat) (range : n < 2^32) :
    FormalCircuit (F p) (Ports n) Result where
  main := main n offset
  Assumptions input := input.1.Normalized ∧ DenseBank.BankBytes input.2
  Spec input out := out = if fits : (Addition32.decode input.1).toNat + offset + 4 ≤ n then
      (1, DenseBank.read input.2 ((Addition32.decode input.1).toNat + offset) fits)
    else (0, 0)
  soundness := by
    unfold main
    circuit_proof_start [maskCircuit]
    have addr : eval env input_var.1 = input.1 := congrArg Prod.fst h_input
    have bank : input_var.2.map (Expression.eval env) = input.2 := congrArg Prod.snd h_input
    rw [eval_collect, bank]
    apply collect_spec range _ _ _ h_assumptions.1
    simpa only [addr, circuit_norm] using h_holds
  completeness := by
    unfold main
    circuit_proof_start [maskCircuit]

omit [Fact (p > 512)] in
private theorem interactions_flatten_empty (xs : List (Operations (F p)))
    (h : ∀ ops ∈ xs, Operations.interactions ops = []) : Operations.interactions xs.flatten = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, Operations.interactions_append, h x List.mem_cons_self, List.nil_append]
    exact ih (fun ops hm => h ops (List.mem_cons_of_mem _ hm))

omit [Fact (p > 512)] in
private theorem zero_test_interactions (addr : Var U32 (F p)) (start : Nat) :
    ((Gadgets.IsZero.main addr).operations start).interactions = [] := by
  unfold Gadgets.IsZero.main
  rw [Circuit.foldlRange.operations_eq]
  apply interactions_flatten_empty
  intro ops h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  simp [circuit_norm, FormalCircuit.toSubcircuit_interactions, FormalAssertion.toSubcircuit_interactions,
    Gadgets.IsZeroField.circuit, Gadgets.Equality.main]

omit [Fact (p > 512)] in
public theorem mask_interactions (n start : Nat) (addr : Var U32 (F p)) :
    ((maskCircuit n).main addr |>.operations start).interactions = [] := by
  simp [maskCircuit, masks, test, circuit_norm, FormalCircuit.toSubcircuit_interactions,
    Gadgets.IsEqual.circuit, Gadgets.IsEqual.main, Gadgets.IsZero.circuit, zero_test_interactions]

public theorem interactions (n offset start : Nat) (range : n < 2^32) (vars : Var (Ports n) (F p)) :
    (((circuit n offset range).main vars).operations start).interactions = [] := by
  simp [circuit, main, circuit_norm, FormalCircuit.toSubcircuit_interactions, mask_interactions]

/-- Single i32 load with a runtime base and the instruction's static offset. -/
@[expose] public def program (offset : Nat) : Fmir.Program :=
  ⟨0, 2, #[⟨[], #[.load offset 0 1], .ret [1]⟩]⟩

public theorem exec (offset : Nat) (base : UInt32) (mem : ByteArray) :
    Fmir.exec (program offset) 1 [.i32 base] mem =
      if base.toNat + offset + 4 ≤ mem.size then
        .ret [.i32 (Smir.readU32Le mem (base.toNat + offset))] mem
      else .trap .outOfBounds := by
  let st : Smir.St := ⟨#[.i32 base, .i32 0], mem⟩
  change Fmir.run (program offset).arms 1 0 st = _
  have step : Fmir.step (program offset).arms 0 st =
      if base.toNat + offset + 4 ≤ mem.size then
        .ret [.i32 (Smir.readU32Le mem (base.toNat + offset))] mem else .trap .outOfBounds := by
    change (match Smir.runInstrsFrom st #[.load offset 0 1] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[1]?.getD (.i32 0)] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    have load : Smir.stepInstr st (.load offset 0 1) =
        if base.toNat + offset + 4 ≤ mem.size then
          Except.ok ⟨#[.i32 base, .i32 (Smir.readU32Le mem (base.toNat + offset))], mem⟩
        else Except.error Smir.Trap.outOfBounds := by
      change (if base.toNat + offset + 4 ≤ mem.size then
        Except.ok { st with env := st.env.set! 1 (.i32 (Smir.readU32Le mem (base.toNat + offset))) }
        else Except.error Smir.Trap.outOfBounds) = _
      rfl
    by_cases fits : base.toNat + offset + 4 ≤ mem.size <;>
      simp only [Theorems.StraightLine.execFrom, load, fits, ite_true, ite_false]
    rfl
  rw [Fmir.run, step]
  by_cases fits : base.toNat + offset + 4 ≤ mem.size <;> simp only [fits, ite_true, ite_false]

/-- On a valid input, the circuit result fully determines the return or trap. -/
public theorem exec_of_spec {n offset : Nat} (range : n < 2^32) (input : Ports n (F p))
    (out : Result (F p)) (valid : (circuit n offset range).Assumptions input)
    (spec : (circuit n offset range).Spec input out) :
    out.2.Normalized ∧ Fmir.exec (program offset) 1 [.i32 (Addition32.decode input.1)]
      (DenseBank.decode input.2) =
        if out.1 = 1 then .ret [.i32 (Addition32.decode out.2)] (DenseBank.decode input.2)
        else .trap .outOfBounds := by
  have eq : out = if fits : (Addition32.decode input.1).toNat + offset + 4 ≤ n then
      (1, DenseBank.read input.2 ((Addition32.decode input.1).toNat + offset) fits) else (0, 0) := spec
  rw [exec, DenseBank.size_decode, eq]
  by_cases fits : (Addition32.decode input.1).toNat + offset + 4 ≤ n
  · simp only [dite_eq_left fits, ite_eq_left fits, ite_true]
    exact ⟨DenseBank.read_normalized _ _ fits valid.2,
      congrArg (fun w => Smir.Res.ret [.i32 w] (DenseBank.decode input.2))
        (DenseBank.decode_read _ _ fits valid.2).symm⟩
  · simp only [dite_eq_right fits, ite_eq_right fits, zero_ne_one, ite_false]
    refine ⟨?_, trivial⟩
    change (0 : F p).val < 256 ∧ (0 : F p).val < 256 ∧
      (0 : F p).val < 256 ∧ (0 : F p).val < 256
    simp

/-- Recognize the complete single-load program, including its return slot. -/
@[expose] public def offsetOf (candidate : Fmir.Program) : Option Nat :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 2, [⟨[], body, .ret [1]⟩] =>
    match body.toList with
    | [.load offset 0 1] => some offset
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

/-- Check the scan's capacity bound before emitting the circuit. An
out-of-bounds runtime address is an execution trap, not a refusal. -/
@[expose] public def lower (n : Nat) (candidate : Fmir.Program) :
    Option (FormalCircuit (F p) (Ports n) Result) := do
  let offset ← offsetOf candidate
  if range : n < 2^32 then some (circuit n offset range) else none

public theorem lower_exec {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) Result} (lowered : lower n candidate = some c)
    (input : Ports n (F p)) (out : Result (F p)) (valid : c.Assumptions input) (spec : c.Spec input out) :
    out.2.Normalized ∧ Fmir.exec candidate 1 [.i32 (Addition32.decode input.1)] (DenseBank.decode input.2) =
      if out.1 = 1 then .ret [.i32 (Addition32.decode out.2)] (DenseBank.decode input.2)
      else .trap .outOfBounds := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some offset =>
    simp [found] at lowered
    obtain ⟨range, rfl⟩ := lowered
    rw [offsetOf_eq found]
    exact exec_of_spec range input out valid spec

public theorem lower_interactions {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) Result} (lowered : lower n candidate = some c)
    (vars : Var (Ports n) (F p)) (start : Nat) : ((c.main vars).operations start).interactions = [] := by
  unfold lower at lowered
  cases found : offsetOf candidate with
  | none => simp [found] at lowered
  | some offset =>
    simp [found] at lowered
    obtain ⟨range, rfl⟩ := lowered
    exact interactions n offset start range vars

public theorem lower_computable {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) Result} (lowered : lower n candidate = some c)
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
    have dep := mask_computable n start vars.1 reads env other
    simpa only [circuit, main, Circuit.operations, circuit_norm, Operations.ComputableWitnesses,
      Operations.forAllFlat, FormalCircuit.toSubcircuit, Operations.forAll_toFlat_iff,
      Operations.toNested_toFlat] using dep

end Revold.CleanLowering.DynamicLoad
