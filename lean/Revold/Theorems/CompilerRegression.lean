import Revold.Theorems.CompilerSites

set_option autoImplicit false

namespace Revold.Theorems.CompilerRegression

private def returnsNine (code : Array Wasm.Instr) (bounds : List Nat)
    (wasmFuel smirFuel : Nat) (mem : ByteArray := default) : Bool :=
  let wf : Wasm.Func := ⟨0, code⟩
  match Smir.FromWasm.transFunc bounds ⟨[], [.i32]⟩ wf with
  | none => false
  | some compiled =>
    let initial : Wasm.St := ⟨#[], [], mem⟩
    match Wasm.evalSeq wasmFuel code.toList default initial,
        Smir.execFunc #[compiled] 0 smirFuel [] mem with
    | .ok ws, .ret [.i32 9] => decide (ws.stack = [.i32 9])
    | _, _ => false

-- The untaken then arm's pushed value must not leak into the else stack.
#guard returnsNine #[.i32Const 0, .if_ #[.i32Const 17, .return_] #[], .i32Const 9] [] 8 8

-- br 1 jumps out of the outer block, skipping the return in its suffix.
#guard returnsNine #[.block #[.block #[.br 1], .return_], .i32Const 9] [] 8 8

private def loopCode : Array Wasm.Instr := #[
  .loop #[.i32Const 0, .i32Load 0, .i32Eqz,
    .if_ #[.i32Const 0, .i32Const 1, .i32Store 0, .br 1] #[]],
  .i32Const 9]

private def zeroWord : ByteArray := ⟨#[0, 0, 0, 0]⟩

-- The first iteration stores 1 and restarts. The second exits normally.
#guard match Smir.FromWasm.transFunc [2] ⟨[], [.i32]⟩ ⟨0, loopCode⟩ with
  | some f => match Smir.execFunc #[f] 0 12 [] zeroWord with
    | .timeout => true
    | _ => false
  | none => false
#guard returnsNine loopCode [2] 32 14 zeroWord

-- Each outer iteration resets the inner flag. The inner loop restarts
-- once on each entry, and the outer loop also restarts once.
private def nestedLoops : Array Wasm.Instr := #[
  .loop #[.i32Const 0, .i32Const 0, .i32Store 0,
    .loop #[.i32Const 0, .i32Load 0, .i32Eqz,
      .if_ #[.i32Const 0, .i32Const 1, .i32Store 0, .br 1] #[]],
    .i32Const 0, .i32Load 4, .i32Eqz,
    .if_ #[.i32Const 0, .i32Const 1, .i32Store 4, .br 1] #[]],
  .i32Const 9]

private def zeroWords : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩

#guard match Smir.FromWasm.transFunc [2, 2] ⟨[], [.i32]⟩ ⟨0, nestedLoops⟩ with
  | some f => match Smir.execFunc #[f] 0 37 [] zeroWords with
    | .timeout => true
    | _ => false
  | none => false
#guard returnsNine nestedLoops [2, 2] 32 38 zeroWords

-- Loop annotations alone are not termination evidence.
#guard match Smir.FromWasm.transFunc [1] ⟨[], []⟩ ⟨0, #[.loop #[.br 0]]⟩ with
  | some f => match Smir.execFunc #[f] 0 64 [] default with
    | .timeout => true
    | _ => false
  | none => false

private def agreesOnTrap (code : Array Wasm.Instr) (wt : Wasm.Trap) (mt : Smir.Trap) : Bool :=
  let wf : Wasm.Func := ⟨0, code⟩
  match Smir.FromWasm.transFunc [] ⟨[], []⟩ wf with
  | none => false
  | some compiled =>
    match Wasm.evalSeq 16 code.toList default default, Smir.execFunc #[compiled] 0 16 [] default with
    | .trap a, .trap b => decide (a = wt ∧ b = mt)
    | _, _ => false

#guard agreesOnTrap #[.i32Const 1, .if_ #[.i32Const 9, .i32Const 0, .i32Bin .divU, .return_] #[]]
  .divByZero .divByZero
#guard agreesOnTrap #[.i64Const 0, .if_ #[] #[]] .unreachable .unreachable

-- Values independently defined in both arms need block parameters; this
-- compiler refuses that join instead of silently choosing one arm's ID.
#guard (Smir.FromWasm.transFunc [] ⟨[], [.i32]⟩
  ⟨0, #[.i32Const 1, .if_ #[.i32Const 2] #[.i32Const 3]]⟩).isNone

end Revold.Theorems.CompilerRegression
