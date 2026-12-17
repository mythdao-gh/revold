module

public import Revold.Circuit.Addition32
public import Clean.Utils.Tactics

set_option autoImplicit false

namespace Revold.CleanLowering.ClosedAddition32

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- Commit both operands into the circuit, rather than supplying them as
unconstrained inputs. -/
@[expose] public def main (x y : UInt32) (_ : Var unit (F p)) : Circuit (F p) (Var U32 (F p)) := do
  Gadgets.Addition32.circuit
    ⟨ProvableType.const (U32.fromUInt32 x), ProvableType.const (U32.fromUInt32 y)⟩

@[expose] public def circuit (x y : UInt32) : FormalCircuit (F p) unit U32 where
  main := main x y
  Spec _ out := out.Normalized ∧ Addition32.decode out = x + y
  soundness := by
    unfold main
    circuit_proof_start [Gadgets.Addition32.circuit]
    have valid : Gadgets.Addition32.Assumptions
        (⟨U32.fromUInt32 x, U32.fromUInt32 y⟩ : Gadgets.Addition32.Inputs (F p)) :=
      ⟨U32.fromUInt32_normalized x, U32.fromUInt32_normalized y⟩
    obtain ⟨sum, norm⟩ := h_holds valid
    refine ⟨norm, UInt32.toNat_inj.mp ?_⟩
    rw [Addition32.decode_toNat _ norm, UInt32.toNat_add, sum,
      U32.value_fromUInt32, U32.value_fromUInt32]
  completeness := by
    unfold main
    circuit_proof_start [Gadgets.Addition32.circuit]
    exact ⟨U32.fromUInt32_normalized x, U32.fromUInt32_normalized y⟩

@[expose] public def program (x y : UInt32) : Fmir.Program :=
  ⟨0, 3, #[⟨[], #[.const32 x 0, .const32 y 1, .bin .add 0 1 2], .ret [2]⟩]⟩

public theorem exec (x y : UInt32) (mem : ByteArray) :
    Fmir.exec (program x y) 1 [] mem = .ret [.i32 (x + y)] mem := by
  let st : Smir.St := ⟨#[.i32 0, .i32 0, .i32 0], mem⟩
  change Fmir.run (program x y).arms 1 0 st = _
  rw [Fmir.run]
  have step : Fmir.step (program x y).arms 0 st = .ret [.i32 (x + y)] mem := by
    change (match Smir.runInstrsFrom st #[.const32 x 0, .const32 y 1, .bin .add 0 1 2] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[2]?.getD (.i32 0)] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    rfl
  rw [step]

@[expose] public def operands (candidate : Fmir.Program) : Option (UInt32 × UInt32) :=
  match candidate.entry, candidate.nVals, candidate.arms.toList with
  | 0, 3, [⟨[], ops, .ret [2]⟩] =>
    match ops.toList with
    | [.const32 x 0, .const32 y 1, .bin .add 0 1 2] => some (x, y)
    | _ => none
  | _, _, _ => none

public theorem operands_eq {candidate : Fmir.Program} {x y : UInt32}
    (accepted : operands candidate = some (x, y)) : candidate = program x y := by
  cases candidate with
  | mk entry slots arms =>
    unfold operands at accepted
    split at accepted
    · rename_i ops entryEq slotsEq armsEq
      split at accepted
      · rename_i a b opsEq
        have body := congrArg List.toArray opsEq
        have blocks := congrArg List.toArray armsEq
        simp at body blocks
        change entry = 0 at entryEq
        change slots = 3 at slotsEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
        rw [entryEq, slotsEq, blocks, body]
        rfl
      · contradiction
    · contradiction

/-- Compile a closed, one-tick addition through the actual Wasm and FMIR
passes. Reject invalid module initialization and other body shapes. -/
@[expose] public def compile (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId) :
    Option (FormalCircuit (F p) unit U32) := do
  if !m.hasSignature fid ⟨[], [.i32]⟩ then none else
  let _ ← m.instantiate
  let (candidate, ticks) ← Theorems.AcyclicPipeline.compile bounds m fid
  if ticks ≠ 1 then none else
    let (x, y) ← operands candidate
    some (circuit x y)

/-- The output of any satisfying assignment to the returned circuit
specifies precisely the Wasm result, including unchanged initial memory. -/
public theorem compile_spec (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (c : FormalCircuit (F p) unit U32) (out : U32 (F p))
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : compile bounds m fid = some c) :
    c.Spec () out ↔ out.Normalized ∧ ∃ exit,
      Theorems.Reachability.Reaches mi ⟨wf.body.toList, ⟨#[], [], mi.initialMemory⟩⟩ exit ∧
      Theorems.Reachability.ResultMatches exit (.ret [.i32 (Addition32.decode out)] mi.initialMemory) := by
  unfold compile at compiled
  split at compiled
  · contradiction
  rw [instantiated] at compiled
  cases hc : Theorems.AcyclicPipeline.compile bounds m fid with
  | none => simp [hc] at compiled
  | some pair =>
    obtain ⟨candidate, ticks⟩ := pair
    simp only [hc] at compiled
    by_cases ht : ticks = 1
    · subst ticks
      cases ho : operands candidate with
      | none => simp [ho] at compiled
      | some pair =>
        obtain ⟨x, y⟩ := pair
        simp [ho] at compiled
        subst c
        have agreement := Theorems.AcyclicPipeline.compile_equiv bounds m fid wf mi candidate 1
          [] (.ret [.i32 (Addition32.decode out)] mi.initialMemory) source instantiated hc
        have ran : Theorems.AcyclicPipeline.run m candidate 1 [] =
            some (.ret [.i32 (x + y)] mi.initialMemory) := by
          rw [Theorems.AcyclicPipeline.run, instantiated]
          change some (Fmir.exec candidate 1 [] mi.initialMemory) = _
          rw [operands_eq ho, exec]
        rw [ran, Option.some.injEq] at agreement
        change (out.Normalized ∧ Addition32.decode out = x + y) ↔ _
        constructor
        · rintro ⟨h, eq⟩
          exact ⟨h, agreement.mp (by rw [eq])⟩
        · rintro ⟨h, witness⟩
          have eq := agreement.mpr witness
          exact ⟨h, (Smir.Value.i32.inj (List.cons.inj (Smir.Res.ret.inj eq).1).1).symm⟩
    · simp [ht] at compiled

end Revold.CleanLowering.ClosedAddition32
