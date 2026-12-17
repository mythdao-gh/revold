import Revold.Theorems.AcyclicPipeline
import Revold.Theorems.CallAgreement

/-! Generate closed integer fixtures and observe them through Revold's actual
source evaluator and checked FMIR pipeline. Talos consumes the generated WAT. -/
namespace Revold.Oracle.Talos

private inductive Op where
  | divS | remS | divU | remU

private def Op.mnemonic : Op → String
  | .divS => "div_s"
  | .remS => "rem_s"
  | .divU => "div_u"
  | .remU => "rem_u"

private def Op.binOp : Op → Wasm.BinOp
  | .divS => .divS
  | .remS => .remS
  | .divU => .divU
  | .remU => .remU

private structure Fixture where
  name : String
  wide : Bool
  op : Op
  lhs : Int
  rhs : Int

private def fixtures : List Fixture := [false, true].flatMap fun wide =>
  let lane := if wide then "i64" else "i32"
  let minimum := if wide then -9223372036854775808 else -2147483648
  [⟨s!"{lane}_remainder_negative", wide, .remS, -7, 3⟩,
   ⟨s!"{lane}_division_negative", wide, .divS, -7, 3⟩,
   ⟨s!"{lane}_unsigned_remainder", wide, .remU, -1, 2⟩,
   ⟨s!"{lane}_unsigned_division", wide, .divU, -1, 2⟩,
   ⟨s!"{lane}_remainder_min", wide, .remS, minimum, -1⟩,
   ⟨s!"{lane}_division_overflow", wide, .divS, minimum, -1⟩,
   ⟨s!"{lane}_remainder_zero", wide, .remS, 1, 0⟩,
   ⟨s!"{lane}_division_zero", wide, .divS, 1, 0⟩,
   ⟨s!"{lane}_unsigned_remainder_zero", wide, .remU, 1, 0⟩,
   ⟨s!"{lane}_unsigned_division_zero", wide, .divU, 1, 0⟩]

/-- The fixture representation is restricted to closed, well-typed integer
expressions. It cannot emit calls, memory accesses, or unsupported opcodes. -/
private def Fixture.toWat (test : Fixture) : String :=
  let lane := if test.wide then "i64" else "i32"
  s!"  (func (export \"{test.name}\") (result {lane})\n" ++
    s!"    {lane}.const {test.lhs}\n    {lane}.const {test.rhs}\n    {lane}.{test.op.mnemonic})\n"

private def Fixture.toModule (test : Fixture) : Wasm.Module :=
  let ty := if test.wide then Wasm.ValType.i64 else Wasm.ValType.i32
  let body := if test.wide then
      #[Wasm.Instr.i64Const (Int64.ofInt test.lhs).toUInt64,
        .i64Const (Int64.ofInt test.rhs).toUInt64, .i64Bin test.op.binOp]
    else
      #[Wasm.Instr.i32Const (Int32.ofInt test.lhs).toUInt32,
        .i32Const (Int32.ofInt test.rhs).toUInt32, .i32Bin test.op.binOp]
  { types := #[⟨[], [ty]⟩], funcs := #[⟨0, body⟩], tables := #[], elems := #[],
    memory := ⟨0, none⟩, globals := #[] }

private def runSource (test : Fixture) : Option String := do
  let m := test.toModule
  let mi ← m.instantiate
  let caller : Wasm.St := { locals := #[], stack := [], mem := mi.initialMemory }
  match Wasm.invoke (mi.resolveFunc 0) caller (fun code => Wasm.evalSeq 8 code mi) .ok with
  | .ok st =>
    match st.stack with
    | [.i32 v] => some s!"value:{v.toInt32.toInt}"
    | [.i64 v] => some s!"value:{v.toInt64.toInt}"
    | _ => none
  | .trap .divByZero => some "trap:divide-by-zero"
  | .trap .intOverflow => some "trap:overflow"
  | _ => none

private def runCompiled (m : Wasm.Module) : Option String := do
  let (p, ticks) ← Revold.Theorems.AcyclicPipeline.compile [] m 0
  match ← Revold.Theorems.AcyclicPipeline.run m p ticks [] with
  | .ret [.i32 v] _ => some s!"value:{v.toInt32.toInt}"
  | .ret [.i64 v] _ => some s!"value:{v.toInt64.toInt}"
  | .trap .divByZero => some "trap:divide-by-zero"
  | .trap .intOverflow => some "trap:overflow"
  | _ => none

end Revold.Oracle.Talos

open Revold.Oracle.Talos in
def main : List String → IO Unit
  | [file] => do
    IO.FS.writeFile file ("(module\n" ++ String.join (fixtures.map Fixture.toWat) ++ ")\n")
    for test in fixtures do
      let some source := runSource test
        | throw (IO.userError s!"Unexpected L0 outcome for {test.name}")
      let some compiled := runCompiled test.toModule
        | throw (IO.userError s!"Unexpected FMIR outcome for {test.name}")
      unless source == compiled do
        throw (IO.userError s!"{test.name}: L0 returned {source}, FMIR returned {compiled}")
      IO.println s!"{test.name} {source}"
  | _ => throw (IO.userError "Expected an output WAT path")
