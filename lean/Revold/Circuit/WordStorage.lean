module

public import Revold.Circuit.Addition32
public import Revold.Theorems.WordStorage

set_option autoImplicit false

namespace Revold.CleanLowering.WordStorage

/-- One preallocated four-byte bank. Store the input at byte address zero,
then load the same word. Slot 0 is the input, slot 1 the address. -/
@[expose] public def program : Fmir.Program :=
  ⟨0, 3, #[⟨[], #[.const32 0 1, .store 0 1 0, .load 0 1 2], .ret [2]⟩]⟩

/-- The bank's initial contents are irrelevant: the store covers every byte. -/
public theorem exec (word : UInt32) (mem : ByteArray) (capacity : mem.size = 4) :
    Fmir.exec program 1 [.i32 word] mem = .ret [.i32 word] (Theorems.WordStorage.bytes word) := by
  let st : Smir.St := ⟨#[.i32 word, .i32 0, .i32 0], mem⟩
  change Fmir.run program.arms 1 0 st = _
  rw [Fmir.run]
  have stepped : Fmir.step program.arms 0 st = .ret [.i32 word] (Theorems.WordStorage.bytes word) := by
    change (match Smir.runInstrsFrom st #[.const32 0 1, .store 0 1 0, .load 0 1 2] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[2]?.getD (.i32 0)] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    have inBounds : 4 ≤ mem.size := by omega
    have stored : Smir.stepInstr st (.store 0 1 0) = .ok { st with mem := Theorems.WordStorage.bytes word } := by
      change (if 4 ≤ mem.size then Except.ok { st with mem := Smir.writeU32Le mem 0 word }
        else Except.error Smir.Trap.outOfBounds) = _
      rw [ite_eq_left inBounds, Theorems.WordStorage.write_word mem word capacity]
    have nop : Smir.stepInstr st (.const32 0 1) = .ok st := rfl
    simp only [Theorems.StraightLine.execFrom, nop, stored]
    have loaded : Smir.stepInstr { st with mem := Theorems.WordStorage.bytes word } (.load 0 1 2) =
        .ok ⟨#[.i32 word, .i32 0, .i32 word], Theorems.WordStorage.bytes word⟩ := by
      change (if 4 ≤ (Theorems.WordStorage.bytes word).size then
          Except.ok (⟨#[.i32 word, .i32 0, .i32 (Smir.readU32Le (Theorems.WordStorage.bytes word) 0)],
            Theorems.WordStorage.bytes word⟩ : Smir.St) else Except.error Smir.Trap.outOfBounds) = _
      rw [Theorems.WordStorage.size_bytes, ite_eq_left (Nat.le_refl 4), Theorems.WordStorage.read_bytes]
    rw [loaded]
    rfl
  rw [stepped]

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- The dense one-word specialization can use direct wires. The written
limbs become both the read value and the final bank. No witness can choose
an independent read or memory value. -/
@[expose] public def main (input : Var U32 (F p)) : Circuit (F p) (Var U32 (F p)) :=
  pure input

public def circuit : FormalCircuit (F p) U32 U32 where
  main := main
  Assumptions input := input.Normalized
  Spec input out := out.Normalized ∧ ∀ mem, mem.size = 4 →
    Fmir.exec program 1 [.i32 (Addition32.decode input)] mem =
      .ret [.i32 (Addition32.decode out)] (Theorems.WordStorage.bytes (Addition32.decode out))
  soundness := by
    unfold main
    circuit_proof_start
    exact ⟨h_assumptions, fun mem capacity => exec _ mem capacity⟩
  completeness := by
    unfold main
    circuit_proof_start

/-- Select the direct-wired implementation only for the exact four-byte
bank and the complete store/load program shape. -/
@[expose] public def recognizes (candidate : Fmir.Program) (capacity : Nat) : Bool :=
  match capacity, candidate.entry, candidate.nVals, candidate.arms.toList with
  | 4, 0, 3, [⟨[], ops, .ret [2]⟩] =>
    match ops.toList with
    | [.const32 0 1, .store 0 1 0, .load 0 1 2] => true
    | _ => false
  | _, _, _, _ => false

public theorem recognizes_eq {candidate : Fmir.Program} {capacity : Nat}
    (accepted : recognizes candidate capacity = true) : capacity = 4 ∧ candidate = program := by
  cases candidate with
  | mk entry slots arms =>
    unfold recognizes at accepted
    split at accepted
    · rename_i ops he hs ha
      split at accepted
      · rename_i body
        have blocks := congrArg List.toArray ha
        have opsEq := congrArg List.toArray body
        simp at blocks opsEq
        change entry = 0 at he
        change slots = 3 at hs
        refine ⟨rfl, ?_⟩
        rw [he, hs, blocks, opsEq]
        rfl
      · contradiction
    · contradiction

@[expose] public def lower (candidate : Fmir.Program) (capacity : Nat) : Option (FormalCircuit (F p) U32 U32) :=
  if recognizes candidate capacity then some circuit else none

omit [Fact (p > 512)] in
public theorem lower_spec (candidate : Fmir.Program) (capacity : Nat) (c : FormalCircuit (F p) U32 U32)
    (lowered : lower candidate capacity = some c) (input out : U32 (F p)) :
    c.Spec input out ↔ out.Normalized ∧ ∀ mem, mem.size = capacity →
      Fmir.exec candidate 1 [.i32 (Addition32.decode input)] mem =
        .ret [.i32 (Addition32.decode out)] (Theorems.WordStorage.bytes (Addition32.decode out)) := by
  unfold lower at lowered
  split at lowered
  · next accepted =>
    cases lowered
    obtain ⟨rfl, rfl⟩ := recognizes_eq accepted
    rfl
  · contradiction

end Revold.CleanLowering.WordStorage
