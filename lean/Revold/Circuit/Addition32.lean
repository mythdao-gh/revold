module

public import Clean.Gadgets.Addition32.Addition32
public import Revold.Fmir.Run
public import Revold.Theorems.Cfg
public import Revold.Theorems.AcyclicPipeline

set_option autoImplicit false

namespace Revold.CleanLowering.Addition32

/-- A one-tick, two-input FMIR program. The circuit below implements this
program on normalized words, without memory operations or runtime traps. -/
@[expose] public def program : Fmir.Program :=
  ⟨0, 3, #[⟨[], #[.bin .add 0 1 2], .ret [2]⟩]⟩

public theorem exec (x y : UInt32) (mem : ByteArray) :
    Fmir.exec program 1 [.i32 x, .i32 y] mem = .ret [.i32 (x + y)] mem := by
  let st : Smir.St := ⟨#[.i32 x, .i32 y, .i32 0], mem⟩
  change Fmir.run program.arms 1 0 st = _
  rw [Fmir.run]
  have step : Fmir.step program.arms 0 st = .ret [.i32 (x + y)] mem := by
    change (match Smir.runInstrsFrom st #[.bin .add 0 1 2] 0 with
      | .error reason => Fmir.Step.trap reason
      | .ok next => Fmir.Step.ret [next.env[2]?.getD (.i32 0)] next.mem) = _
    rw [Theorems.Cfg.runInstrsFrom_zero]
    rfl
  rw [step]

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- The representation accepts only normalized byte limbs. `ofNat` is
used to decode, but normalization ensures that it never truncates. -/
@[expose] public def decode (x : U32 (F p)) : UInt32 := UInt32.ofNat x.value

omit [Fact p.Prime] [Fact (p > 512)] in
public theorem decode_toNat (x : U32 (F p)) (normalized : x.Normalized) :
    (decode x).toNat = x.value := by
  unfold decode
  exact UInt32.toNat_ofNat_of_lt' (U32.value_lt_of_normalized normalized)

public theorem decode_encode (x : UInt32) : decode (U32.fromUInt32 (p := p) x) = x := by
  apply UInt32.toNat_inj.mp
  rw [decode_toNat _ (U32.fromUInt32_normalized x), U32.value_fromUInt32]

/-- Specification of the actual one-tick FMIR result. The circuit does not
carry memory wires; the theorem says the program preserves any memory. -/
@[expose] public def Spec (input : Gadgets.Addition32.Inputs (F p)) (out : U32 (F p)) : Prop :=
  out.Normalized ∧ ∀ mem, Fmir.exec program 1 [.i32 (decode input.x), .i32 (decode input.y)] mem =
    .ret [.i32 (decode out)] mem

omit [Fact p.Prime] [Fact (p > 512)] in
public theorem spec_iff (input : Gadgets.Addition32.Inputs (F p)) (out : U32 (F p))
    (valid : Gadgets.Addition32.Assumptions input) :
    Spec input out ↔ Gadgets.Addition32.Spec input out := by
  have hx : input.x.Normalized := valid.1
  have hy : input.y.Normalized := valid.2
  constructor
  · rintro ⟨norm, ran⟩
    have equal := ran (default : ByteArray)
    rw [exec] at equal
    have sum : decode input.x + decode input.y = decode out :=
      Smir.Value.i32.inj (List.cons.inj (Smir.Res.ret.inj equal).1).1
    have observed := congrArg UInt32.toNat sum.symm
    rw [decode_toNat out norm, UInt32.toNat_add, decode_toNat input.x hx, decode_toNat input.y hy] at observed
    exact ⟨observed, norm⟩
  · rintro ⟨sum, norm⟩
    refine ⟨norm, fun mem => ?_⟩
    have equal : decode input.x + decode input.y = decode out := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, decode_toNat input.x hx, decode_toNat input.y hy, decode_toNat out norm]
      exact sum.symm
    rw [exec, equal]

/-- The original Clean constraints, with both proof obligations checked
against the FMIR-facing specification. -/
public def circuit : FormalCircuit (F p) Gadgets.Addition32.Inputs U32 where
  base := Gadgets.Addition32.circuit.base
  Assumptions := Gadgets.Addition32.Assumptions
  Spec := Spec
  soundness := by
    intro offset env vars input evaluated valid holds
    obtain ⟨correct, req⟩ := Gadgets.Addition32.circuit.soundness offset env vars input evaluated valid holds
    exact ⟨(spec_iff _ _ valid).mpr correct, req⟩
  completeness := Gadgets.Addition32.circuit.completeness

/-- A deliberately narrow lowering: check the entire program shape before
using the addition circuit. Do not discard other arms or instructions. -/
@[expose] public def recognizes (p : Fmir.Program) : Bool :=
  match p.entry, p.nVals, p.arms.toList with
  | 0, 3, [⟨[], ops, .ret [2]⟩] =>
    match ops.toList with
    | [.bin .add 0 1 2] => true
    | _ => false
  | _, _, _ => false

public theorem recognizes_eq {candidate : Fmir.Program} (accepted : recognizes candidate = true) :
    candidate = program := by
  cases candidate with
  | mk entry slots arms =>
    unfold recognizes at accepted
    split at accepted
    · rename_i ops entryEq slotsEq armsEq
      split at accepted
      · rename_i opsEq
        have body := congrArg List.toArray opsEq
        have blocks := congrArg List.toArray armsEq
        simp at body blocks
        change entry = 0 at entryEq
        change slots = 3 at slotsEq
        rw [entryEq, slotsEq, blocks, body]
        rfl
      · contradiction
    · contradiction

/-- Lower only an exact match. Other programs remain compiler refusals. -/
@[expose] public def lower (candidate : Fmir.Program) : Option (FormalCircuit (F p) Gadgets.Addition32.Inputs U32) :=
  if recognizes candidate then some circuit else none

/-- The selected circuit specification, not just the reference gadget's
specification, is tied to the supplied FMIR program. -/
public theorem lower_spec (candidate : Fmir.Program) (c : FormalCircuit (F p) Gadgets.Addition32.Inputs U32)
    (lowered : lower candidate = some c) (input : Gadgets.Addition32.Inputs (F p)) (out : U32 (F p)) :
    c.Spec input out ↔ out.Normalized ∧ ∀ mem,
      Fmir.exec candidate 1 [.i32 (decode input.x), .i32 (decode input.y)] mem = .ret [.i32 (decode out)] mem := by
  unfold lower at lowered
  split at lowered
  · next accepted =>
    cases lowered
    rw [recognizes_eq accepted]
    rfl
  · contradiction

/-- Compose checked circuit selection with the actual Wasm frontend. The
normalized circuit output encodes exactly the returned word. The input
normalization side condition is the returned circuit's own assumption. -/
public theorem compiled_spec (bounds : List Nat) (m : Wasm.Module) (fid : Smir.FuncId)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (candidate : Fmir.Program)
    (c : FormalCircuit (F p) Gadgets.Addition32.Inputs U32)
    (input : Gadgets.Addition32.Inputs (F p)) (out : U32 (F p))
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : Theorems.AcyclicPipeline.compile bounds m fid = some (candidate, 1))
    (lowered : lower candidate = some c) :
    c.Spec input out ↔ out.Normalized ∧ ∃ exit,
      Theorems.Reachability.Reaches mi
        ⟨wf.body.toList, ⟨#[.i32 (decode input.x), .i32 (decode input.y)], [], mi.initialMemory⟩⟩ exit ∧
      Theorems.Reachability.ResultMatches exit (.ret [.i32 (decode out)] mi.initialMemory) := by
  rw [lower_spec candidate c lowered]
  have agreement := Theorems.AcyclicPipeline.compile_equiv bounds m fid wf mi candidate 1
    [.i32 (decode input.x), .i32 (decode input.y)] (.ret [.i32 (decode out)] mi.initialMemory)
    source instantiated compiled
  have run_eq : Theorems.AcyclicPipeline.run m candidate 1
      [.i32 (decode input.x), .i32 (decode input.y)] =
      some (Fmir.exec candidate 1 [.i32 (decode input.x), .i32 (decode input.y)] mi.initialMemory) := by
    rw [Theorems.AcyclicPipeline.run, instantiated]
    rfl
  rw [run_eq, Option.some.injEq] at agreement
  have shape : candidate = program := by
    unfold lower at lowered
    split at lowered
    · next h => exact recognizes_eq h
    · contradiction
  constructor
  · rintro ⟨normalized, ran⟩
    exact ⟨normalized, agreement.mp (ran mi.initialMemory)⟩
  · rintro ⟨normalized, sourceRun⟩
    have ran := agreement.mpr sourceRun
    rw [shape, exec] at ran
    have eq := (Smir.Res.ret.inj ran).1
    exact ⟨normalized, fun mem => by rw [shape, exec, eq]⟩

end Revold.CleanLowering.Addition32
