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

end Revold.Hax
