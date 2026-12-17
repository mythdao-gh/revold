module

public import Revold.Circuit.WordStorage

set_option autoImplicit false

namespace Revold.CleanLowering.DenseBank

/-- Replace one little-endian word in a statically sized bank. The operation
also runs on wires, without allocating an independent read or memory witness. -/
@[expose] public def write {α : Type} {n : Nat} (bank : Vector α n) (addr : Nat)
    (word : U32 α) : Vector α n :=
  let bank := bank.setIfInBounds addr word.x0
  let bank := bank.setIfInBounds (addr + 1) word.x1
  let bank := bank.setIfInBounds (addr + 2) word.x2
  bank.setIfInBounds (addr + 3) word.x3

public theorem map_write {α β : Type} {n : Nat} (f : α → β) (bank : Vector α n)
    (addr : Nat) (word : U32 α) :
    (write bank addr word).map f = write (bank.map f) addr (word.map f) := by
  simp only [write, Vector.map_setIfInBounds, U32.map]

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- Project the bank's limbs into WebAssembly bytes. The circuit's input
contract requires that each field element already lies in the byte range. -/
@[expose] public def decode {n : Nat} (bank : Vector (F p) n) : ByteArray :=
  ⟨(bank.map fun limb => UInt8.ofNat limb.val).toArray⟩

omit [Fact p.Prime] [Fact (p > 512)] in
public theorem size_decode {n : Nat} (bank : Vector (F p) n) : (decode bank).size = n := by
  change (bank.map (fun limb => UInt8.ofNat limb.val)).toArray.size = n
  simp

/-- Within the byte range the canonical field representation has exactly
 the byte decomposition used by SMIR's word store. -/
private theorem word_limbs (word : U32 (F p)) (valid : word.Normalized) :
    word.map (fun limb => UInt8.ofNat limb.val) =
      ⟨(Addition32.decode word).toUInt8, (Addition32.decode word >>> 8).toUInt8,
       (Addition32.decode word >>> 16).toUInt8, (Addition32.decode word >>> 24).toUInt8⟩ := by
  let value := Addition32.decode word
  have encoded : U32.fromUInt32 (p := p) value = word := by
    apply U32.value_injective_on_normalized _ _ (U32.fromUInt32_normalized value) valid
    rw [U32.value_fromUInt32]
    exact Addition32.decode_toNat word valid
  change word.map (fun limb => UInt8.ofNat limb.val) =
    U32.mk value.toUInt8 (value >>> 8).toUInt8 (value >>> 16).toUInt8 (value >>> 24).toUInt8
  rw [← encoded]
  have cast_byte (x : Nat) (hx : x < 256) : ((x : F p)).val = x :=
    ZMod.val_cast_of_lt (Nat.lt_trans hx (Nat.lt_trans (by decide : 256 < 512) Fact.out))
  unfold U32.fromUInt32 U32.decomposeNat U32.map
  simp only [UInt32.toFin_val]
  rw [cast_byte _ (Nat.mod_lt _ (by decide)), cast_byte _ (Nat.mod_lt _ (by decide)),
    cast_byte _ (Nat.mod_lt _ (by decide)), cast_byte _ (Nat.mod_lt _ (by decide))]
  congr 1 <;> apply UInt8.toNat_inj.mp <;>
    simp [Nat.shiftRight_eq_div_pow]

/-- Decoding commutes with the circuit's byte-wise store at every address.
The no-truncation requirement on the written word is explicit. -/
public theorem decode_write {n : Nat} (bank : Vector (F p) n) (addr : Nat)
    (word : U32 (F p)) (valid : word.Normalized) :
    decode (write bank addr word) = Smir.writeU32Le (decode bank) addr (Addition32.decode word) := by
  unfold decode
  rw [map_write, word_limbs word valid]
  simp only [write, Vector.toArray_setIfInBounds, Smir.writeU32Le, Array.set!_eq_setIfInBounds]

public def BankBytes {n : Nat} (bank : Vector (F p) n) : Prop :=
  ∀ i : Fin n, bank[i.val].val < 256

omit [Fact p.Prime] [Fact (p > 512)] in
/-- The bank stays byte-normalized after replacing one word. -/
public theorem write_normalized {n : Nat} (bank : Vector (F p) n) (addr : Nat)
    (word : U32 (F p)) (bankBytes : BankBytes bank)
    (wordBytes : word.Normalized) : BankBytes (write bank addr word) := by
  intro i
  have original := bankBytes i
  rcases wordBytes with ⟨b0, b1, b2, b3⟩
  simp only [write, Vector.getElem_setIfInBounds]
  split <;> try assumption
  split <;> try assumption
  split <;> try assumption
  split <;> assumption

/-- Select four consecutive little-endian wires, without an alignment assumption. -/
@[expose] public def read {α : Type} {n : Nat} (bank : Vector α n) (addr : Nat)
    (fits : addr + 4 ≤ n) : U32 α :=
  ⟨bank[addr]'(by omega), bank[addr + 1]'(by omega),
    bank[addr + 2]'(by omega), bank[addr + 3]'(by omega)⟩

public theorem map_read {α β : Type} {n : Nat} (f : α → β) (bank : Vector α n)
    (addr : Nat) (fits : addr + 4 ≤ n) :
    (read bank addr fits).map f = read (bank.map f) addr fits := by
  simp only [read, U32.map, Vector.getElem_map]

omit [Fact p.Prime] [Fact (p > 512)] in
public theorem read_normalized {n : Nat} (bank : Vector (F p) n) (addr : Nat)
    (fits : addr + 4 ≤ n) (valid : BankBytes bank) : (read bank addr fits).Normalized :=
  ⟨valid ⟨addr, by omega⟩, valid ⟨addr + 1, by omega⟩,
    valid ⟨addr + 2, by omega⟩, valid ⟨addr + 3, by omega⟩⟩

omit [Fact p.Prime] [Fact (p > 512)] in
/-- Any normalized bank read decodes to the evaluator's exact load value. -/
public theorem decode_read {n : Nat} (bank : Vector (F p) n) (addr : Nat)
    (fits : addr + 4 ≤ n) (valid : BankBytes bank) :
    Addition32.decode (read bank addr fits) = Smir.readU32Le (decode bank) addr := by
  have byte (i : Fin n) : ((decode bank).get! i.val).toNat = bank[i.val].val := by
    let data := (bank.map fun limb => UInt8.ofNat limb.val).toArray
    have inside : i.val < data.size := by simp [data]
    change data[i.val]!.toNat = _
    rw [getElem!_pos data i.val inside]
    simp only [data, Vector.getElem_toArray, Vector.getElem_map]
    exact Nat.mod_eq_of_lt (valid i)
  apply UInt32.toNat_inj.mp
  rw [Addition32.decode_toNat _ (read_normalized bank addr fits valid), Theorems.WordStorage.read_toNat]
  simp only [read, U32.value]
  have atByte (idx : Nat) (hi : idx < n) : ((decode bank).get! idx).toNat = bank[idx].val :=
    byte ⟨idx, hi⟩
  rw [atByte addr (by omega), atByte (addr + 1) (by omega),
    atByte (addr + 2) (by omega), atByte (addr + 3) (by omega)]

/-- A checked byte address and the full bank are explicit in the circuit
interface. The output bank keeps all bytes not written by this step. -/
public abbrev Ports (n : Nat) := ProvablePair (fields n) U32

@[expose] public def main (n addr : Nat) (input : Var (Ports n) (F p)) :
    Circuit (F p) (Var (Ports n) (F p)) :=
  pure (write input.1 addr input.2, input.2)

public def circuit (n addr : Nat) (fits : addr + 4 ≤ n) : FormalCircuit (F p) (Ports n) (Ports n) where
  main := main n addr
  Assumptions input := BankBytes input.1 ∧ input.2.Normalized
  Spec input out := out.2 = input.2 ∧
    decode out.1 = Smir.writeU32Le (decode input.1) addr (Addition32.decode input.2) ∧
    Smir.readU32Le (decode out.1) addr = Addition32.decode out.2 ∧
    BankBytes out.1 ∧ out.2.Normalized
  soundness := by
    unfold main
    circuit_proof_start
    have hbank : input_var.1.map (Expression.eval env) = input.1 := congrArg Prod.fst h_input
    have hword : eval env input_var.2 = input.2 := congrArg Prod.snd h_input
    have wordEval : input_var.2.map (Expression.eval env) = input.2 := by
      cases h : input_var.2 with
      | mk a b c d =>
        rw [h] at hword
        exact (U32.eval_of_literal env a b c d).symm.trans hword
    rw [map_write, hbank, wordEval, hword]
    refine ⟨rfl, decode_write input.1 addr input.2 h_assumptions.2, ?_,
      write_normalized input.1 addr input.2 h_assumptions.1 h_assumptions.2, h_assumptions.2⟩
    rw [decode_write input.1 addr input.2 h_assumptions.2]
    exact Theorems.WordStorage.read_write _ _ _ (by rw [size_decode]; exact fits)
  completeness := by
    unfold main
    circuit_proof_start

/-- A static byte offset need not be word aligned. The sole argument is
stored and read back, with the rest of the bank passed through. -/
@[expose] public def program (addr : Nat) : Fmir.Program :=
  ⟨0, 3, #[⟨[], #[.const32 0 1, .store addr 1 0, .load addr 1 2], .ret [2]⟩]⟩

public theorem exec (addr : Nat) (word : UInt32) (mem : ByteArray) (fits : addr + 4 ≤ mem.size) :
    Fmir.exec (program addr) 1 [.i32 word] mem = .ret [.i32 word] (Smir.writeU32Le mem addr word) := by
  let st : Smir.St := ⟨#[.i32 word, .i32 0, .i32 0], mem⟩
  let stored := Smir.writeU32Le mem addr word
  change Fmir.run (program addr).arms 1 0 st = _
  rw [Fmir.run]
  have step : Fmir.step (program addr).arms 0 st = .ret [.i32 word] stored := by
    change (match Smir.runInstrsFrom st #[.const32 0 1, .store addr 1 0, .load addr 1 2] 0 with
      | .error t => Fmir.Step.trap t
      | .ok s => Fmir.Step.ret [s.env[2]?.getD (.i32 0)] s.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    have hzero : Smir.stepInstr st (.const32 0 1) = .ok st := rfl
    have hstore : Smir.stepInstr st (.store addr 1 0) = .ok { st with mem := stored } := by
      change (if 0 + addr + 4 ≤ mem.size then Except.ok { st with mem := Smir.writeU32Le mem (0 + addr) word }
        else Except.error Smir.Trap.outOfBounds) = _
      simp only [Nat.zero_add, fits, ite_true, stored]
    have hload : Smir.stepInstr { st with mem := stored } (.load addr 1 2) =
        .ok ⟨#[.i32 word, .i32 0, .i32 word], stored⟩ := by
      change (if 0 + addr + 4 ≤ stored.size then Except.ok
        ({ st with env := st.env.set! 2 (.i32 (Smir.readU32Le stored (0 + addr))), mem := stored })
        else Except.error Smir.Trap.outOfBounds) = _
      simp only [Nat.zero_add, stored, Theorems.WordStorage.size_write, fits, ite_true,
        Theorems.WordStorage.read_write mem addr word fits]
      rfl
    simp only [Theorems.StraightLine.execFrom, hzero, hstore, hload]
    rfl
  rw [step]

/-- The circuit's storage contract implies exact FMIR observation, including
the entire final bank, not just the return word. -/
public theorem exec_of_spec {n addr : Nat} (fits : addr + 4 ≤ n)
    (input out : Ports n (F p)) (holds : (circuit n addr fits).Spec input out) :
    Fmir.exec (program addr) 1 [.i32 (Addition32.decode input.2)] (decode input.1) =
      .ret [.i32 (Addition32.decode out.2)] (decode out.1) := by
  have inBounds : addr + 4 ≤ (decode input.1).size := by rw [size_decode]; exact fits
  rw [exec _ _ _ inBounds, holds.1, holds.2.1]

/-- Extract the offset only from a complete matching store/readback arm. -/
@[expose] public def offsetOf (candidate : Fmir.Program) : Option Nat :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 3, [⟨[], ops, .ret [2]⟩] =>
    match ops.toList with
    | [.const32 0 1, .store addr 1 0, .load readAddr 1 2] =>
      if addr = readAddr then some addr else none
    | _ => none
  | _, _, _ => none

public theorem offsetOf_eq {candidate : Fmir.Program} {addr : Nat}
    (accepted : offsetOf candidate = some addr) : candidate = program addr := by
  cases candidate with
  | mk entry slots arms =>
    unfold offsetOf at accepted
    split at accepted
    · rename_i ops he hs ha
      split at accepted
      · rename_i writeAddr readAddr body
        split at accepted
        · next same =>
          subst readAddr
          have eq := Option.some.inj accepted
          subst writeAddr
          have blocks := congrArg List.toArray ha
          have code := congrArg List.toArray body
          simp at blocks code
          change entry = 0 at he
          change slots = 3 at hs
          rw [he, hs, blocks, code]
          rfl
        · contradiction
      · contradiction
    · contradiction

/-- Lower a matching FMIR program only if its entire four-byte access fits
in the statically allocated bank. -/
@[expose] public def lower (n : Nat) (candidate : Fmir.Program) :
    Option (FormalCircuit (F p) (Ports n) (Ports n)) := do
  let addr ← offsetOf candidate
  if fits : addr + 4 ≤ n then some (circuit n addr fits) else none

/-- The output of a successfully selected circuit is the actual FMIR
return word and the entire final bank. -/
public theorem lower_exec {n : Nat} {candidate : Fmir.Program}
    {c : FormalCircuit (F p) (Ports n) (Ports n)}
    (lowered : lower n candidate = some c) (input out : Ports n (F p)) (holds : c.Spec input out) :
    Fmir.exec candidate 1 [.i32 (Addition32.decode input.2)] (decode input.1) =
      .ret [.i32 (Addition32.decode out.2)] (decode out.1) := by
  cases found : offsetOf candidate with
  | none => simp [lower, found] at lowered
  | some addr =>
    have shape := offsetOf_eq found
    by_cases fits : addr + 4 ≤ n
    · have eq : circuit n addr fits = c := by simpa [lower, found, fits] using lowered
      subst c
      rw [shape]
      exact exec_of_spec fits input out holds
    · simp [lower, found, fits] at lowered

end Revold.CleanLowering.DenseBank
