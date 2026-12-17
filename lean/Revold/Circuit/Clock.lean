module

public import Clean.Circuit.StructuralLemmas
public import Revold.Fmir.Schedule

set_option autoImplicit false

namespace Revold.CleanLowering.Clock

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- One compiled dispatcher tick. The encoding may reject malformed rows.
The tick specification must establish the successor and the next tick's
input invariant, including on already-finished rows. -/
public structure Tick (arms : Array Fmir.Arm) (Row : TypeMap) [ProvableType Row]
    (F : Type) [FiniteField F] where
  decode : Row F → Option Fmir.Step
  circuit : FormalCircuit F Row Row
  valid : ∀ row, circuit.Assumptions row → ∃ state, decode row = some state
  advance : ∀ row out state, circuit.Assumptions row → decode row = some state →
    circuit.Spec row out → decode out = some (Fmir.Schedule.advance arms state) ∧ circuit.Assumptions out
  lengthStable : ∀ x y, circuit.localLength x = circuit.localLength y

private def pass (valid : Row F → Prop) : FormalCircuit F Row Row where
  main := pure
  Assumptions := valid
  Spec x y := y = x
  soundness := by simp only [circuit_norm]; aesop
  completeness := by simp only [circuit_norm]

private theorem trace_snoc {arms : Array Fmir.Arm} {start mid : Fmir.Step}
    {rows : List Fmir.Step} (tr : Fmir.Schedule.Trace arms start rows mid) :
    Fmir.Schedule.Trace arms start (rows ++ [Fmir.Schedule.advance arms mid])
      (Fmir.Schedule.advance arms mid) := by
  induction tr with
  | stop => exact .tick rfl (.stop _)
  | tick eq _ ih => exact .tick eq ih

/-- A finite sequence of actual Clean subcircuits, with a certificate about
its specification. No witness row is assumed correct at the interface. -/
public structure Schedule {arms : Array Fmir.Arm} (tick : Tick arms Row F) (n : Nat) where
  circuit : FormalCircuit F Row Row
  assumptions : circuit.Assumptions = tick.circuit.Assumptions
  lengthStable : ∀ x y, circuit.localLength x = circuit.localLength y
  trace : ∀ input output start, tick.circuit.Assumptions input → tick.decode input = some start →
    circuit.Spec input output → tick.circuit.Assumptions output ∧
    ∃ rows final, rows.length = n ∧ Fmir.Schedule.Trace arms start rows final ∧
      tick.decode output = some final

public def unroll {arms : Array Fmir.Arm} (tick : Tick arms Row F) :
    (n : Nat) → Schedule tick n
  | 0 => {
      circuit := pass tick.circuit.Assumptions
      assumptions := rfl
      lengthStable := by intros; rfl
      trace := by
        intro input output start pre decoded eq
        change output = input at eq
        subst output
        exact ⟨pre, [], start, rfl, .stop _, decoded⟩ }
  | n + 1 => by
    let earlier := unroll tick n
    have compatible : ∀ input mid, earlier.circuit.Assumptions input →
        earlier.circuit.Spec input mid → tick.circuit.Assumptions mid := by
      intro input mid pre h
      rw [earlier.assumptions] at pre
      obtain ⟨start, decoded⟩ := tick.valid input pre
      exact (earlier.trace input mid start pre decoded h).1
    refine { circuit := FormalCircuit.concat earlier.circuit tick.circuit compatible tick.lengthStable
             assumptions := earlier.assumptions
             lengthStable := ?_
             trace := ?_ }
    · intro x y
      rw [FormalCircuit.concat_localLength, FormalCircuit.concat_localLength,
        earlier.lengthStable x y, tick.lengthStable (earlier.circuit.output x 0) (earlier.circuit.output y 0)]
    intro input output start pre decoded h
    obtain ⟨mid, hm, ho⟩ := h
    obtain ⟨validMid, rows, state, len, tr, decodedMid⟩ := earlier.trace input mid start pre decoded hm
    obtain ⟨decodedOut, validOut⟩ := tick.advance mid output state validMid decodedMid ho
    exact ⟨validOut, rows ++ [Fmir.Schedule.advance arms state], _, by simp [len], trace_snoc tr, decodedOut⟩

/-- The circuit specification implies acceptance by the same row contract
used in the Wasm preservation theorem. A live final row is not accepted. -/
public theorem accepts {p : Fmir.Program} (tick : Tick p.arms Row F) (n : Nat)
    (input output : Row F) (args : List Smir.Value) (mem : ByteArray) (final : Fmir.Step)
    (valid : (unroll tick n).circuit.Assumptions input)
    (start : tick.decode input = some (Fmir.Schedule.start p args mem))
    (spec : (unroll tick n).circuit.Spec input output)
    (decoded : tick.decode output = some final)
    (finished : Fmir.Schedule.result final ≠ .timeout) :
    ∃ rows, Fmir.Schedule.Accepts p n args mem rows (Fmir.Schedule.result final) := by
  rw [(unroll tick n).assumptions] at valid
  obtain ⟨_, rows, expected, len, tr, eq⟩ := (unroll tick n).trace input output _ valid start spec
  rw [decoded] at eq
  cases eq
  exact ⟨rows, len, finished, _, tr, rfl⟩

end Revold.CleanLowering.Clock
