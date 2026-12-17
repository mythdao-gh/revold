import Revold.Smir.Exec
import RevoldCompiler.Extraction.Funs

set_option autoImplicit false

namespace Revold.Hax

open Aeneas.Std (RustM)

private def u32 (x : Aeneas.Std.U32) : UInt32 := UInt32.ofBitVec x.bv

private def observe32 : revold_compiler.smir_ops.Res1 → Smir.Res1
  | .Val x => .val (.i32 (u32 x))
  | .TrapDivByZero => .trap .divByZero
  | .TrapIntOverflow => .trap .intOverflow

/-- The extracted Rust smoke test implements the same wrapping addition
as the reference SMIR evaluator. -/
theorem extracted_i32_add (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.i32_add a b; pure (Smir.Res1.val (.i32 (u32 r)))) =
      RustM.ok (Smir.evalBin .add (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.i32_add, CoreModels.core.num.U32.wrapping_add,
    CoreModels.rust_primitives.arithmetic.wrapping_add_u32, u32, Smir.evalBin]
  rfl

/-- Compare the extracted evaluator, not a handwritten mirror, with SMIR. -/
theorem extracted_eval_bin_i32_add (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .Add a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .add (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, CoreModels.core.num.U32.wrapping_add,
    CoreModels.rust_primitives.arithmetic.wrapping_add_u32, observe32, u32, Smir.evalBin]
  rfl

private def u64 (x : Aeneas.Std.U64) : UInt64 := UInt64.ofBitVec x.bv

/-- The extracted 32-bit subtraction agrees for all operands, including wraparound. -/
theorem extracted_eval_bin_i32_sub (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .Sub a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .sub (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, CoreModels.core.num.U32.wrapping_sub,
    CoreModels.rust_primitives.arithmetic.wrapping_sub_u32, observe32, u32, Smir.evalBin]
  rfl

/-- The extracted 32-bit multiplication agrees for all operands. -/
theorem extracted_eval_bin_i32_mul (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .Mul a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .mul (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, CoreModels.core.num.U32.wrapping_mul,
    CoreModels.rust_primitives.arithmetic.wrapping_mul_u32, observe32, u32, Smir.evalBin]
  rfl

private def observe64 : Option Aeneas.Std.U64 → Option Smir.Res1
  | some x => some (.val (.i64 (u64 x)))
  | none => none

/-- The Rust i64 API does not distinguish trap kinds. This result only
covers the operations that always return a value. -/
theorem extracted_eval_bin_i64_add (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .Add a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .add (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, CoreModels.core.num.U64.wrapping_add,
    CoreModels.rust_primitives.arithmetic.wrapping_add_u64, observe64, u64, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i64_sub (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .Sub a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .sub (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, CoreModels.core.num.U64.wrapping_sub,
    CoreModels.rust_primitives.arithmetic.wrapping_sub_u64, observe64, u64, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i64_mul (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .Mul a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .mul (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, CoreModels.core.num.U64.wrapping_mul,
    CoreModels.rust_primitives.arithmetic.wrapping_mul_u64, observe64, u64, Smir.evalBin]
  rfl

/-! The bitwise operations preserve the same bits at both widths. -/

theorem extracted_eval_bin_i32_and (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .And a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .and (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, Aeneas.Std.lift, observe32, u32, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i32_or (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .Or a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .or (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, Aeneas.Std.lift, observe32, u32, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i32_xor (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .Xor a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin .xor (.i32 (u32 a)) (.i32 (u32 b))) := by
  simp [revold_compiler.smir_ops.eval_bin_i32, Aeneas.Std.lift, observe32, u32, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i64_and (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .And a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .and (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, Aeneas.Std.lift, observe64, u64, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i64_or (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .Or a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .or (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, Aeneas.Std.lift, observe64, u64, Smir.evalBin]
  rfl

theorem extracted_eval_bin_i64_xor (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .Xor a b; pure (observe64 r)) =
      RustM.ok (some (Smir.evalBin .xor (.i64 (u64 a)) (.i64 (u64 b)))) := by
  simp [revold_compiler.smir_ops.eval_bin_i64, Aeneas.Std.lift, observe64, u64, Smir.evalBin]
  rfl

/-- The current Rust i64 API reports either a value or an undifferentiated trap. -/
private def forgetTrap64 : Smir.Res1 → Option Smir.Res1
  | .val v => some (.val v)
  | .trap _ => none

theorem extracted_eval_bin_i32_divu (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .DivU a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin (.divU true) (.i32 (u32 a)) (.i32 (u32 b))) := by
  by_cases zero : b.bv = BitVec.ofNat 32 0
  · have hz : b = Aeneas.Std.UScalar.ofNat 0 := by cases b; cases zero; rfl
    subst b
    simp [revold_compiler.smir_ops.eval_bin_i32, observe32, u32, Smir.evalBin]
    rfl
  · have hv : b.val ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have hu : u32 b ≠ 0 := fun h => zero (congrArg UInt32.toBitVec h)
    simp [revold_compiler.smir_ops.eval_bin_i32, HDiv.hDiv, Aeneas.Std.UScalar.div, zero,
      hv, hu, observe32, Smir.evalBin]
    rfl

theorem extracted_eval_bin_i32_remu (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .RemU a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin (.remU true) (.i32 (u32 a)) (.i32 (u32 b))) := by
  by_cases zero : b.bv = BitVec.ofNat 32 0
  · have hz : b = Aeneas.Std.UScalar.ofNat 0 := by cases b; cases zero; rfl
    subst b
    simp [revold_compiler.smir_ops.eval_bin_i32, observe32, u32, Smir.evalBin]
    rfl
  · have hv : b.val ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have hu : u32 b ≠ 0 := fun h => zero (congrArg UInt32.toBitVec h)
    simp [revold_compiler.smir_ops.eval_bin_i32, HMod.hMod, Aeneas.Std.UScalar.rem,
      hv, hu, observe32, Smir.evalBin]
    rfl

theorem extracted_eval_bin_i64_divu (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .DivU a b; pure (observe64 r)) =
      RustM.ok (forgetTrap64 (Smir.evalBin (.divU true) (.i64 (u64 a)) (.i64 (u64 b)))) := by
  by_cases zero : b.bv = BitVec.ofNat 64 0
  · have hz : b = Aeneas.Std.UScalar.ofNat 0 := by cases b; cases zero; rfl
    subst b
    simp [revold_compiler.smir_ops.eval_bin_i64, observe64, u64, Smir.evalBin, forgetTrap64]
    rfl
  · have hv : b.val ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have hu : u64 b ≠ 0 := fun h => zero (congrArg UInt64.toBitVec h)
    simp [revold_compiler.smir_ops.eval_bin_i64, HDiv.hDiv, Aeneas.Std.UScalar.div, zero,
      hv, hu, observe64, Smir.evalBin, forgetTrap64]
    rfl

theorem extracted_eval_bin_i64_remu (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .RemU a b; pure (observe64 r)) =
      RustM.ok (forgetTrap64 (Smir.evalBin (.remU true) (.i64 (u64 a)) (.i64 (u64 b)))) := by
  by_cases zero : b.bv = BitVec.ofNat 64 0
  · have hz : b = Aeneas.Std.UScalar.ofNat 0 := by cases b; cases zero; rfl
    subst b
    simp [revold_compiler.smir_ops.eval_bin_i64, observe64, u64, Smir.evalBin, forgetTrap64]
    rfl
  · have hv : b.val ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have hu : u64 b ≠ 0 := fun h => zero (congrArg UInt64.toBitVec h)
    simp [revold_compiler.smir_ops.eval_bin_i64, HMod.hMod, Aeneas.Std.UScalar.rem,
      hv, hu, observe64, Smir.evalBin, forgetTrap64]
    rfl

private theorem u32_eq_iff (a b : Aeneas.Std.U32) : u32 a = u32 b ↔ a = b := by
  constructor
  · intro eq
    have bits := congrArg UInt32.toBitVec eq
    cases a
    cases b
    cases bits
    rfl
  · exact congrArg u32

/-- Signed division distinguishes a zero divisor from signed overflow. -/
theorem extracted_eval_bin_i32_divs (a b : Aeneas.Std.U32) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i32 .DivS a b; pure (observe32 r)) =
      RustM.ok (Smir.evalBin (.divS true) (.i32 (u32 a)) (.i32 (u32 b))) := by
  let zero : Aeneas.Std.U32 := Aeneas.Std.UScalar.ofNat 0
  let min : Aeneas.Std.U32 := Aeneas.Std.UScalar.ofNat 2147483648
  let negOne : Aeneas.Std.U32 := Aeneas.Std.UScalar.ofNat 4294967295
  have bzero : u32 b = 0 ↔ b = zero := u32_eq_iff b zero
  have amin : u32 a = 2147483648 ↔ a = min := u32_eq_iff a min
  have bneg : u32 b = 4294967295 ↔ b = negOne := u32_eq_iff b negOne
  let ai := Aeneas.Std.UScalar.hcast .I32 a
  let bi := Aeneas.Std.UScalar.hcast .I32 b
  have sameCast (x y : Aeneas.Std.U32)
      (h : (Aeneas.Std.UScalar.hcast .I32 x).val = (Aeneas.Std.UScalar.hcast .I32 y).val) : x = y := by
    have bits := BitVec.toInt_inj.mp h
    have raw : x.bv = y.bv := by
      change (x.bv.zeroExtend 32) = (y.bv.zeroExtend 32) at bits
      simpa [BitVec.zeroExtend_eq_setWidth] using bits
    exact (u32_eq_iff x y).mp (congrArg UInt32.ofBitVec raw)
  have success (hz : b ≠ zero) (ho : ¬(a = min ∧ b = negOne)) :
      ai / bi = RustM.ok ⟨BitVec.sdiv ai.bv bi.bv⟩ := by
    have hv : bi.val ≠ 0 := fun eq => hz (sameCast b zero (eq.trans (by decide)))
    have hn : ¬(ai.val = Aeneas.Std.IScalar.min .I32 ∧ bi.val = -1) := by
      rintro ⟨h1, h2⟩
      have minVal : Aeneas.Std.IScalar.min .I32 = (Aeneas.Std.UScalar.hcast .I32 min).val := by
        rw [Aeneas.Std.IScalar.min_IScalarTy_I32_eq, Aeneas.Std.I32.min_eq]
        decide
      exact ho ⟨sameCast a min (h1.trans minVal), sameCast b negOne (h2.trans (by decide))⟩
    simp only [HDiv.hDiv, Aeneas.Std.IScalar.div, bne_iff_ne, ne_eq, hv, not_false_eq_true,
      ite_true, Bool.and_eq_true, decide_eq_true_eq, hn]
  have result (x y : Aeneas.Std.U32) :
      u32 (Aeneas.Std.IScalar.hcast .U32 (⟨x.bv.sdiv y.bv⟩ : Aeneas.Std.I32)) =
        ((u32 x).toInt32 / (u32 y).toInt32).toUInt32 := by
    suffices h : (u32 (Aeneas.Std.IScalar.hcast .U32 (⟨x.bv.sdiv y.bv⟩ : Aeneas.Std.I32))).toBitVec =
        (((u32 x).toInt32 / (u32 y).toInt32).toUInt32).toBitVec by
      simpa only [UInt32.ofBitVec_toBitVec] using congrArg UInt32.ofBitVec h
    change (x.bv.sdiv y.bv).signExtend 32 = _
    rw [BitVec.signExtend_eq, Int32.toBitVec_toUInt32, Int32.toBitVec_div,
      UInt32.toBitVec_toInt32, UInt32.toBitVec_toInt32]
    rfl
  by_cases hz : b = zero
  · subst b
    simp [revold_compiler.smir_ops.eval_bin_i32, Smir.evalBin, observe32, zero]
    rfl
  · have hz' : u32 b ≠ 0 := fun h => hz (bzero.mp h)
    by_cases ha : a = min
    · by_cases hb : b = negOne
      · subst a
        subst b
        simp [revold_compiler.smir_ops.eval_bin_i32, Smir.evalBin, observe32, min, negOne]
        rfl
      · have hb' : u32 b ≠ 4294967295 := fun h => hb (bneg.mp h)
        have run := success hz (fun h => hb h.2)
        subst a
        dsimp only [ai, bi] at run
        simp [revold_compiler.smir_ops.eval_bin_i32, Smir.evalBin, hz, hb, hz', hb',
          zero, min, negOne, Aeneas.Std.lift, run, observe32]
        exact congrArg (fun x => RustM.ok (Smir.Res1.val (.i32 x))) (result min b)
    · have ha' : u32 a ≠ 2147483648 := fun h => ha (amin.mp h)
      have run := success hz (fun h => ha h.1)
      dsimp only [ai, bi] at run
      simp [revold_compiler.smir_ops.eval_bin_i32, Smir.evalBin, hz, ha, hz', ha',
        zero, min, Aeneas.Std.lift, run, observe32]
      exact congrArg (fun x => RustM.ok (Smir.Res1.val (.i32 x))) (result a b)

private theorem u64_eq_iff (a b : Aeneas.Std.U64) : u64 a = u64 b ↔ a = b := by
  constructor
  · intro eq
    have bits := congrArg UInt64.toBitVec eq
    cases a
    cases b
    cases bits
    rfl
  · exact congrArg u64

/-- Signed i64 division agrees after projecting both trap kinds to `None`. -/
theorem extracted_eval_bin_i64_divs (a b : Aeneas.Std.U64) :
    (do let r ← revold_compiler.smir_ops.eval_bin_i64 .DivS a b; pure (observe64 r)) =
      RustM.ok (forgetTrap64 (Smir.evalBin (.divS true) (.i64 (u64 a)) (.i64 (u64 b)))) := by
  let zero : Aeneas.Std.U64 := Aeneas.Std.UScalar.ofNat 0
  let min : Aeneas.Std.U64 := Aeneas.Std.UScalar.ofNat 9223372036854775808
  let negOne : Aeneas.Std.U64 := Aeneas.Std.UScalar.ofNat 18446744073709551615
  have bzero : u64 b = 0 ↔ b = zero := u64_eq_iff b zero
  have amin : u64 a = 9223372036854775808 ↔ a = min := u64_eq_iff a min
  have bneg : u64 b = 18446744073709551615 ↔ b = negOne := u64_eq_iff b negOne
  let ai := Aeneas.Std.UScalar.hcast .I64 a
  let bi := Aeneas.Std.UScalar.hcast .I64 b
  have sameCast (x y : Aeneas.Std.U64)
      (h : (Aeneas.Std.UScalar.hcast .I64 x).val = (Aeneas.Std.UScalar.hcast .I64 y).val) : x = y := by
    have bits := BitVec.toInt_inj.mp h
    have raw : x.bv = y.bv := by
      change (x.bv.zeroExtend 64) = (y.bv.zeroExtend 64) at bits
      simpa [BitVec.zeroExtend_eq_setWidth] using bits
    exact (u64_eq_iff x y).mp (congrArg UInt64.ofBitVec raw)
  have success (hz : b ≠ zero) (ho : ¬(a = min ∧ b = negOne)) :
      ai / bi = RustM.ok ⟨BitVec.sdiv ai.bv bi.bv⟩ := by
    have hv : bi.val ≠ 0 := fun eq => hz (sameCast b zero (eq.trans (by decide)))
    have hn : ¬(ai.val = Aeneas.Std.IScalar.min .I64 ∧ bi.val = -1) := by
      rintro ⟨h1, h2⟩
      have minVal : Aeneas.Std.IScalar.min .I64 = (Aeneas.Std.UScalar.hcast .I64 min).val := by
        rw [Aeneas.Std.IScalar.min_IScalarTy_I64_eq, Aeneas.Std.I64.min_eq]
        decide
      exact ho ⟨sameCast a min (h1.trans minVal), sameCast b negOne (h2.trans (by decide))⟩
    simp only [HDiv.hDiv, Aeneas.Std.IScalar.div, bne_iff_ne, ne_eq, hv, not_false_eq_true,
      ite_true, Bool.and_eq_true, decide_eq_true_eq, hn]
  have result (x y : Aeneas.Std.U64) :
      u64 (Aeneas.Std.IScalar.hcast .U64 (⟨x.bv.sdiv y.bv⟩ : Aeneas.Std.I64)) =
        ((u64 x).toInt64 / (u64 y).toInt64).toUInt64 := by
    suffices h : (u64 (Aeneas.Std.IScalar.hcast .U64 (⟨x.bv.sdiv y.bv⟩ : Aeneas.Std.I64))).toBitVec =
        (((u64 x).toInt64 / (u64 y).toInt64).toUInt64).toBitVec by
      simpa only [UInt64.ofBitVec_toBitVec] using congrArg UInt64.ofBitVec h
    change (x.bv.sdiv y.bv).signExtend 64 = _
    rw [BitVec.signExtend_eq, Int64.toBitVec_toUInt64, Int64.toBitVec_div,
      UInt64.toBitVec_toInt64, UInt64.toBitVec_toInt64]
    rfl
  by_cases hz : b = zero
  · subst b
    simp [revold_compiler.smir_ops.eval_bin_i64, Smir.evalBin, observe64, forgetTrap64, zero]
    rfl
  · have hz' : u64 b ≠ 0 := fun h => hz (bzero.mp h)
    by_cases ha : a = min
    · by_cases hb : b = negOne
      · subst a
        subst b
        simp [revold_compiler.smir_ops.eval_bin_i64, Smir.evalBin, observe64, forgetTrap64, min, negOne]
        rfl
      · have hb' : u64 b ≠ 18446744073709551615 := fun h => hb (bneg.mp h)
        have run := success hz (fun h => hb h.2)
        subst a
        dsimp only [ai, bi] at run
        simp [revold_compiler.smir_ops.eval_bin_i64, Smir.evalBin, hz, hb, hz', hb',
          zero, min, negOne, Aeneas.Std.lift, run, observe64]
        exact congrArg (fun x => RustM.ok (some (Smir.Res1.val (.i64 x)))) (result min b)
    · have ha' : u64 a ≠ 9223372036854775808 := fun h => ha (amin.mp h)
      have run := success hz (fun h => ha h.1)
      dsimp only [ai, bi] at run
      simp [revold_compiler.smir_ops.eval_bin_i64, Smir.evalBin, hz, ha, hz', ha',
        zero, min, Aeneas.Std.lift, run, observe64]
      exact congrArg (fun x => RustM.ok (some (Smir.Res1.val (.i64 x)))) (result a b)

end Revold.Hax
