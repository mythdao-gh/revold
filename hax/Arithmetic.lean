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

end Revold.Hax
