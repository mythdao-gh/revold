import Revold.Theorems.CompilerSites
import Revold.Theorems.AcyclicFuel
import Revold.Theorems.Flatten
import Revold.Theorems.AcyclicPipeline
import Revold.Theorems.Countdown
import Revold.Theorems.ModuleFuel
import Revold.Theorems.Relocate
import Revold.Theorems.InlineLeaf
import Revold.Fmir.InlineFunc
import Revold.Fmir.Indirect
import Revold.Theorems.ScheduledPipeline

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
    | .ok ws, .ret [.i32 9] final | .ret ws, .ret [.i32 9] final =>
      decide (ws.stack = [.i32 9] ∧ ws.mem = final)
    | _, _ => false

-- The untaken then arm's pushed value must not leak into the else stack.
#guard returnsNine #[.i32Const 0, .if_ #[.i32Const 17, .return_] #[], .i32Const 9] [] 8 8

-- br 1 jumps out of the outer block, skipping the return in its suffix.
#guard returnsNine #[.block #[.block #[.br 1], .return_], .i32Const 9] [] 8 8

-- Slot zero exits the inner block; the out-of-range selector exits both.
#guard returnsNine #[.block #[.block #[.i32Const 0, .brTable #[0] 1], .i32Const 9, .return_]] [] 12 12
#guard returnsNine #[.block #[.block #[.i32Const 8, .brTable #[0] 1], .return_], .i32Const 9] [] 12 12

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

-- A table edge can leave the if and restart the enclosing loop.
#guard returnsNine #[
  .loop #[.i32Const 0, .i32Load 0, .i32Eqz,
    .if_ #[.i32Const 0, .i32Const 1, .i32Store 0, .i32Const 0, .brTable #[1] 1] #[]],
  .i32Const 9] [2] 32 14 zeroWord

-- Even an untaken entry must resolve to a valid lexical label.
#guard (Smir.FromWasm.transFunc [] ⟨[], []⟩
  ⟨0, #[.block #[.i32Const 1, .brTable #[99] 0]]⟩).isNone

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

-- A function at index 0 is not callable through an absent table.
#guard match Wasm.evalSeq 8 [.i32Const 0, .callIndirect 0 0]
    { funcs := #[⟨0, #[.i32Const 9]⟩], globals := #[], types := #[⟨[], [.i32]⟩] } default with
  | .trap .undefinedElem => true
  | _ => false

private def callModule : Wasm.ModuleInst :=
  { funcs := #[⟨0, #[.i32Const 17]⟩, ⟨1, #[.i32Const 9, .return_, .i32Const 88]⟩]
    globals := #[]
    types := #[⟨[], [.i32]⟩, ⟨[], [.i32]⟩, ⟨[], [.i64]⟩]
    tables := #[#[some 0], #[some 1, none]] }

-- Table 1, slot 0 resolves to function 1. Type indices 0 and 1 have
-- equal signatures, and an explicit callee return resumes the caller.
#guard match Wasm.evalSeq 8 [.i32Const 5, .i32Const 0, .callIndirect 0 1, .i32Bin .add] callModule default with
  | .ok ws => decide (ws.stack = [.i32 14])
  | _ => false

#guard match Wasm.evalSeq 8 [.i32Const 0, .callIndirect 2 1] callModule default with
  | .trap .indirectCallTypeMismatch => true
  | _ => false

#guard match Wasm.evalSeq 8 [.i32Const 1, .callIndirect 0 1] callModule default with
  | .trap .undefinedElem => true
  | _ => false

#guard match Wasm.evalSeq 8 [.i32Const 2, .callIndirect 0 1] callModule default with
  | .trap .undefinedElem => true
  | _ => false

private def initialModule : Wasm.Module :=
  { types := #[⟨[], [.i32]⟩]
    funcs := #[⟨0, #[.i32Const 17]⟩, ⟨0, #[.i32Const 9]⟩]
    tables := #[⟨⟨3, some 3⟩, .funcref⟩]
    elems := #[⟨0, 0, #[0, 0], true⟩, ⟨0, 1, #[1], true⟩]
    memory := ⟨1, some 1⟩
    data := #[⟨3, #[42, 43], true⟩, ⟨4, #[99], true⟩]
    globals := #[⟨.i32 23, false⟩] }

-- Later active segments overwrite earlier writes without changing other slots.
#guard match initialModule.instantiate with
  | none => false
  | some mi =>
    mi.tables == #[#[some 0, some 1, none]] &&
      mi.initialMemory.size == 65536 && (mi.initialMemory.data.extract 2 6 == #[0, 42, 99, 0]) &&
      mi.globals == #[.i32 23]

#guard match initialModule.instantiate with
  | none => false
  | some mi =>
    match Wasm.evalSeq 8 [.i32Const 1, .callIndirect 0 0] mi ⟨#[], [], mi.initialMemory⟩ with
    | .ok ws => ws.stack == [.i32 9]
    | _ => false

#guard ({ initialModule with elems := #[⟨0, 3, #[0], true⟩] }).instantiate.isNone
#guard ({ initialModule with elems := #[⟨0, 1, #[2], true⟩] }).instantiate.isNone
#guard ({ initialModule with elems := #[⟨1, 0, #[], true⟩] }).instantiate.isNone
#guard ({ initialModule with data := #[⟨65536, #[42], true⟩] }).instantiate.isNone
#guard ({ initialModule with data := #[⟨0, #[], false⟩] }).instantiate.isNone
#guard ({ initialModule with funcs := #[⟨1, #[]⟩] }).instantiate.isNone

private def storeCallee : Wasm.ModuleInst :=
  { funcs := #[⟨0, #[.i32Const 0, .i32Const 9, .i32Store 0, .return_]⟩]
    globals := #[]
    types := #[⟨[.i32, .i64], []⟩] }

-- The callee takes only its arguments. Its store persists, and the caller
-- keeps its locals and the operand below the arguments.
#guard match Wasm.evalSeq 12 [.call 0, .i32Const 0, .i32Load 0]
    storeCallee ⟨#[.i64 27], [.i64 8, .i32 6, .i32 3], zeroWord⟩ with
  | .ok ws => decide (ws.stack = [.i32 9, .i32 3] ∧ ws.locals = #[.i64 27])
  | _ => false

#guard match Wasm.evalSeq 12 [.call 0]
    storeCallee ⟨#[], [.i32 8, .i64 6], zeroWord⟩ with
  | .trap .unreachable => true
  | _ => false

-- br_table consumes the selector, leaving the values below it intact.
#guard match Wasm.evalSeq 8 [.block #[.i32Const 9, .i32Const 0, .brTable #[0] 0]] default default with
  | .ok ws => decide (ws.stack = [.i32 9])
  | _ => false

-- The callee writes memory and returns a high-numbered SSA slot. The caller
-- reads the write and combines it with the result, in its own environment.
private def smirStore : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 12, entry := 0, loopBounds := []
    blocks := #[⟨[], #[.const32 0 0, .const32 7 11, .store 0 0 11], .ret [11]⟩] }

private def smirCaller : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 4, entry := 0, loopBounds := []
    blocks := #[⟨[], #[], .call 1 [] [0] 1 []⟩,
                ⟨[], #[.const32 0 1, .load 0 1 2, .bin .add 0 2 3], .ret [3]⟩] }

#guard match Smir.execFunc #[smirCaller, smirStore] 0 4 [] zeroWord with
  | .ret [.i32 14] final => decide (final = ⟨#[7, 0, 0, 0]⟩)
  | _ => false

#guard match Smir.execFunc #[smirCaller, smirStore] 0 3 [] zeroWord with
  | .timeout => true
  | _ => false

private def smirIndirect (expected : Smir.FuncType) (slot : UInt32) : Smir.Func :=
  { smirCaller with blocks := #[
      ⟨[], #[.const32 slot 1], .callIndirect expected #[some 1, none] 1 [] [0] 1 []⟩,
      ⟨[], #[.const32 0 1, .load 0 1 2, .bin .add 0 2 3], .ret [3]⟩] }

#guard match Smir.execFunc #[smirIndirect ⟨[], [.i32]⟩ 0, smirStore] 0 4 [] zeroWord with
  | .ret [.i32 14] final => decide (final = ⟨#[7, 0, 0, 0]⟩)
  | _ => false

#guard match Smir.execFunc #[smirIndirect ⟨[], [.i64]⟩ 0, smirStore] 0 4 [] zeroWord with
  | .trap .indirectCallTypeMismatch => true
  | _ => false

#guard match Smir.execFunc #[smirIndirect ⟨[], [.i32]⟩ 1, smirStore] 0 4 [] zeroWord with
  | .trap .undefinedElem => true
  | _ => false

-- The switch has a two-visit path and a three-visit path. A checked
-- static budget must suffice for both, regardless of the runtime selector.
private def acyclicSwitch (selector : UInt32) : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 1, entry := 0, loopBounds := []
    blocks := #[⟨[], #[.const32 selector 0], .switch 0 #[1] 2 []⟩,
                ⟨[], #[], .jmp 2 []⟩,
                ⟨[], #[.const32 9 0], .ret [0]⟩] }

private def runsWithCheckedBudget (selector : UInt32) : Bool :=
  let f := acyclicSwitch selector
  match AcyclicFuel.infer f with
  | some 6 =>
    match Smir.execFunc #[f] 0 6 [] zeroWord with
    | .ret [.i32 9] mem => mem == zeroWord
    | _ => false
  | _ => false

#guard runsWithCheckedBudget 0
#guard runsWithCheckedBudget 1
#guard (AcyclicFuel.check (acyclicSwitch 1) #[2, 0, 1]).isNone
#guard (AcyclicFuel.check (acyclicSwitch 1) #[2, 1]).isNone
#guard (AcyclicFuel.check smirCaller #[1, 0]).isNone

-- An unselected entry must still name a valid destination.
#guard (AcyclicFuel.check
  { acyclicSwitch 1 with blocks := (acyclicSwitch 1).blocks.set! 0 ⟨[], #[.const32 1 0], .switch 0 #[3] 2 []⟩ }
  #[2, 1, 0]).isNone

-- A self-loop is rejected even with loop-bound metadata.
#guard (AcyclicFuel.infer
  { acyclicSwitch 0 with blocks := #[⟨[], #[], .jmp 0 []⟩], loopBounds := [(0, 1)] }).isNone

-- Real module output uses the same inferred budget, without a supplied rank.
#guard match Smir.FromWasm.transModule [] initialModule with
  | none => false
  | some m =>
    match m.funcs[1]? with
    | none => false
    | some f =>
      match AcyclicFuel.infer f with
      | some 2 =>
        match Smir.execFunc m.funcs 1 2 [] zeroWord with
        | .ret [.i32 9] final => final == zeroWord
        | _ => false
      | _ => false

-- Overlapping source and destination slots are read in parallel. Invalid
-- edges trap; they never synthesize an i32 zero for a missing argument.
private def typedEdge (params : List (Smir.ValId × Smir.Ty)) (args : List Smir.ValId) : Smir.Res :=
  let f : Smir.Func :=
    { signature := ⟨[], [.i32, .i64]⟩, nVals := 3, entry := 0, loopBounds := []
      blocks := #[⟨[], #[.const32 7 0, .const64 9 1, .const32 42 2], .jmp 1 args⟩,
                  ⟨params, #[], .ret [1, 0, 2]⟩] }
  Smir.execFunc #[f] 0 4 [] zeroWord

#guard match typedEdge [(1, .i32), (0, .i64)] [0, 1] with
  | .ret [.i32 7, .i64 9, .i32 42] mem => mem == zeroWord
  | _ => false

private def trapsAtEdge (params : List (Smir.ValId × Smir.Ty)) (args : List Smir.ValId) : Bool :=
  match typedEdge params args with
  | .trap .unreachable => true
  | _ => false

#guard trapsAtEdge [(1, .i32), (0, .i64)] [0]
#guard trapsAtEdge [(1, .i32), (0, .i64)] [0, 3]
#guard trapsAtEdge [(1, .i32), (0, .i64)] [1, 0]
#guard trapsAtEdge [(1, .i32), (1, .i64)] [0, 1]
#guard trapsAtEdge [(1, .i32), (3, .i64)] [0, 1]

-- The first arm divides by zero; the second arm writes and returns 9.
-- An untaken arm cannot trap or update the selected arm's memory.
private def flattenBranch (selector : UInt32) : Option Fmir.Program := do
  let f ← Smir.FromWasm.transFunc [] ⟨[], [.i32]⟩ ⟨0, #[.i32Const selector,
    .if_ #[.i32Const 1, .i32Const 0, .i32Bin .divU, .return_]
         #[.i32Const 0, .i32Const 9, .i32Store 0, .i32Const 9, .return_]]⟩
  Fmir.FromSmir.lower f

#guard match flattenBranch 0 with
  | some p => match Fmir.exec p 2 [] zeroWord with
    | .ret [.i32 9] mem => mem.data == #[9, 0, 0, 0]
    | _ => false
  | none => false

#guard match flattenBranch 1 with
  | some p => match Fmir.exec p 2 [] zeroWord with
    | .trap .divByZero => true
    | _ => false
  | none => false

#guard match flattenBranch 0 with
  | some p => match Fmir.exec p 1 [] zeroWord with
    | .timeout => true
    | _ => false
  | none => false

#guard (Fmir.FromSmir.lower smirCaller).isNone
#guard (Fmir.FromSmir.lower (smirIndirect ⟨[], [.i32]⟩ 0)).isNone

-- Calls are compiler refusals at the SMIR→FMIR seam, not runtime traps.
example : Fmir.FromSmir.lower smirCaller = none := by native_decide
example : Fmir.FromSmir.lower (smirIndirect ⟨[], [.i32]⟩ 0) = none := by native_decide

-- Exercise the whole verified slice with real module initialization.
private def pipelineModule (selector : UInt32) : Wasm.Module :=
  { initialModule with funcs := #[⟨0, #[.i32Const selector,
    .if_ #[.i32Const 1, .i32Const 0, .i32Bin .divU, .return_]
         #[.i32Const 3, .i32Load 0, .return_]]⟩], elems := #[] }

private def runPipeline (m : Wasm.Module) : Option Smir.Res := do
  let (p, ticks) ← AcyclicPipeline.compile [] m 0
  AcyclicPipeline.run m p ticks []

#guard match runPipeline (pipelineModule 0) with
  | some (.ret [.i32 25386] mem) => mem.data.extract 2 6 == #[0, 42, 99, 0]
  | _ => false

#guard match runPipeline (pipelineModule 1) with
  | some (.trap .divByZero) => true
  | _ => false

#guard (runPipeline { pipelineModule 0 with memory := ⟨0, none⟩ }).isNone

-- Countdown 3 visits the body three times, then returns on tick eight.
private def runCountdown (ticks : Nat) (n : UInt32) : Option Smir.Res := do
  let p ← Fmir.FromSmir.lower Countdown.fn
  some (Fmir.exec p ticks [.i32 n] zeroWord)

#guard match runCountdown 7 3 with
  | some .timeout => true
  | _ => false

#guard match runCountdown 8 3 with
  | some (.ret [.i32 0] mem) => mem == zeroWord
  | _ => false

#guard match runCountdown 2 0 with
  | some (.ret [.i32 0] mem) => mem == zeroWord
  | _ => false

-- Calls and continuations both consume depth, but their visit counts do
-- not add to the evaluator's fuel requirement.
private def callTwice : Smir.Func :=
  { smirCaller with blocks := #[⟨[], #[], .call 1 [] [0] 1 []⟩,
                               ⟨[], #[], .call 1 [] [1] 2 []⟩,
                               ⟨[], #[.bin .add 0 1 2], .ret [2]⟩] }

private def runAtModuleBudget (f : Smir.Func) (budget : Nat) : Option Smir.Res := do
  let funcs := #[f, smirStore]
  let inferred ← ModuleFuel.infer funcs 0
  if inferred != budget then none else some (Smir.execFunc funcs 0 inferred [] zeroWord)

#guard match runAtModuleBudget callTwice 6 with
  | some (.ret [.i32 14] mem) => mem.data == #[7, 0, 0, 0]
  | _ => false

#guard match runAtModuleBudget (smirIndirect ⟨[], [.i32]⟩ 0) 4 with
  | some (.ret [.i32 14] mem) => mem.data == #[7, 0, 0, 0]
  | _ => false

#guard match runAtModuleBudget (smirIndirect ⟨[], [.i64]⟩ 0) 4 with
  | some (.trap .indirectCallTypeMismatch) => true
  | _ => false

#guard (ModuleFuel.infer #[{ callTwice with blocks := callTwice.blocks.set! 0 ⟨[], #[], .call 0 [] [0] 1 []⟩ }, smirStore] 0).isNone

-- Two copies of the same callee have disjoint slots. The second loads the
-- first call's store through shared memory, and both results survive in the caller.
private def leafOps : Array Smir.Instr :=
  #[.load 0 0 1, .const32 1 2, .bin .add 1 2 1, .store 0 0 1]

private def relocatedTwice (firstType : Smir.Ty) (mem : ByteArray) : Smir.Res :=
  let copy (base landing : Nat) : Fmir.Arm :=
    ⟨[], leafOps.map (Smir.Relocate.instr base), .jump landing [base + 1]⟩
  Fmir.exec ⟨0, 8, #[copy 2 1, { copy 5 2 with params := [(0, firstType)] },
    ⟨[(1, .i32)], #[], .ret [0, 1]⟩]⟩ 3 [] mem

#guard match relocatedTwice .i32 zeroWord with
  | .ret [.i32 1, .i32 2] mem => mem.data == #[2, 0, 0, 0]
  | _ => false

#guard match relocatedTwice .i64 zeroWord with
  | .trap .unreachable => true
  | _ => false

-- The callee's first trap takes precedence over an invalid result type.
#guard match relocatedTwice .i64 default with
  | .trap .outOfBounds => true
  | _ => false

-- Exercise the actual inliner, preserving live caller arguments and the
-- callee's store through the caller's continuation.
private def runInlined (callee : Smir.Func) (mem : ByteArray) : Option Smir.Res := do
  let continuation := smirCaller.blocks[1]!
  let caller : Smir.Func := { smirCaller with
    signature := ⟨List.replicate 5 .i32, [.i32, .i32]⟩
    nVals := 5
    blocks := smirCaller.blocks.set! 1 { continuation with term := .ret [3, 4] } }
  let p ← Fmir.InlineLeaf.lower #[caller, callee] 0
  some (Fmir.exec p 3 [.i32 11, .i32 22, .i32 33, .i32 44, .i32 55] mem)

#guard match runInlined smirStore zeroWord with
  | some (.ret [.i32 14, .i32 55] mem) => mem.data == #[7, 0, 0, 0]
  | _ => false

#guard match runInlined { smirStore with signature := ⟨[], [.i64]⟩ } zeroWord with
  | some (.trap .unreachable) => true
  | _ => false

#guard match runInlined smirStore ⟨#[]⟩ with
  | some (.trap .outOfBounds) => true
  | _ => false

-- Both instruction destinations and return operands must fit the callee frame.
#guard (runInlined { smirStore with nVals := 11 } zeroWord).isNone
#guard (runInlined { smirStore with blocks := #[⟨[], #[], .ret [12]⟩] } zeroWord).isNone
#guard (Fmir.InlineLeaf.lower #[smirCaller] 0).isNone
/-- The second invocation must see the first store, but not the first
invocation's local slot 3, which must start at zero again. -/
private def twiceLeaf : Smir.Func :=
  { smirStore with
    nVals := 4
    blocks := #[⟨[], leafOps ++ #[.bin .add 1 3 1, .const32 10 3], .ret [1]⟩] }

private def twiceCaller : Smir.Func :=
  { callTwice with
    signature := ⟨[], [.i32, .i32]⟩
    blocks := callTwice.blocks.set! 2 ⟨[], #[], .ret [0, 1]⟩ }

private def runTwiceLeaf (mem : ByteArray) : Option Smir.Res := do
  let p ← Fmir.InlineLeaf.lower #[twiceCaller, twiceLeaf] 0
  if p.arms.size != 5 || p.nVals != twiceCaller.nVals + 2 * twiceLeaf.nVals then none
  else some (Fmir.exec p p.arms.size [] mem)

#guard match runTwiceLeaf zeroWord with
  | some (.ret [.i32 1, .i32 2] mem) => mem.data == #[2, 0, 0, 0]
  | _ => false

#guard match runTwiceLeaf ⟨#[]⟩ with
  | some (.trap .outOfBounds) => true
  | _ => false

#guard (Fmir.InlineLeaf.lower #[callTwice, { smirStore with entry := 1 }] 0).isNone
#guard (Fmir.InlineLeaf.lower #[{ callTwice with
  blocks := callTwice.blocks.set! 0 ⟨[], #[], .call 1 [] [0] 2 []⟩ }, twiceLeaf] 0).isNone
#guard (Fmir.InlineLeaf.lower #[{ callTwice with
  blocks := callTwice.blocks.set! 0 ⟨[], #[], .call 0 [] [0] 1 []⟩ }, twiceLeaf] 0).isNone

-- Each call receives an argument freshly computed by its own caller block.
-- With divisor zero in the second block, the exact second trap survives.
private def runChainedArgs (second : UInt32) : Option Smir.Res := do
  let caller : Smir.Func := { twiceCaller with
    nVals := 4
    blocks := #[⟨[], #[.const32 4 2], .call 1 [2] [0] 1 []⟩,
                ⟨[], #[.const32 second 3, .bin .sub 0 3 2], .call 1 [2] [1] 2 []⟩,
                ⟨[], #[], .ret [0, 1]⟩] }
  let callee : Smir.Func := { twiceLeaf with
    signature := ⟨[.i32], [.i32]⟩
    nVals := 3
    blocks := #[⟨[], #[.const32 20 1, .bin (.divU true) 1 0 2], .ret [2]⟩] }
  let p ← Fmir.InlineLeaf.lower #[caller, callee] 0
  some (Fmir.exec p p.arms.size [] zeroWord)

#guard match runChainedArgs 1 with
  | some (.ret [.i32 5, .i32 5] mem) => mem == zeroWord
  | _ => false

#guard match runChainedArgs 5 with
  | some (.trap .divByZero) => true
  | _ => false

-- Typed call arguments can be reordered or repeated; unused callee slots
-- start at zero even when every caller slot is occupied.
private def runTypedLeaf (args : List Smir.Value) (callArgs : List Smir.ValId := [1, 0, 1]) :
    Option Smir.Res := do
  let caller : Smir.Func := { smirCaller with
    signature := ⟨[.i32, .i32], [.i32, .i32, .i32, .i32, .i32]⟩
    nVals := 5
    blocks := #[⟨[], #[], .call 1 callArgs [2, 3, 4] 1 []⟩,
                ⟨[], #[], .ret [0, 1, 2, 3, 4]⟩] }
  let callee : Smir.Func := { smirStore with
    signature := ⟨[.i32, .i32, .i32], [.i32, .i32, .i32]⟩
    nVals := 4
    blocks := #[⟨[], #[.bin .add 0 2 0], .ret [0, 1, 3]⟩] }
  let p ← Fmir.InlineLeaf.lower #[caller, callee] 0
  some (Fmir.exec p 3 args zeroWord)

#guard match runTypedLeaf [.i32 11, .i32 4, .i32 99, .i32 99, .i32 99] with
  | some (.ret [.i32 11, .i32 4, .i32 8, .i32 11, .i32 0] mem) => mem == zeroWord
  | _ => false

#guard match runTypedLeaf [.i32 11, .i64 4] with
  | some (.trap .unreachable) => true
  | _ => false

-- Slot 5 is valid in the combined frame but must not be read as a caller argument.
#guard (runTypedLeaf [] [5, 0, 1]).isNone
#guard (runTypedLeaf [] [1, 0]).isNone

-- Slot resolution has priority over reading arguments. Slot 0 takes a
-- typed edge; invalid slots trap even if the supplied argument is missing.
private def runResolvedEdge (selector : Smir.Value) (arg : Smir.ValId) : Smir.Res :=
  let transfer := Fmir.Indirect.lower #[smirStore, { smirStore with signature := ⟨[], [.i64]⟩ }]
    ⟨[], [.i32]⟩ #[some 0, none, some 1, some 99] 0 [arg] (fun _ => 1)
  let p : Fmir.Program := ⟨0, 3, #[⟨[], #[], transfer⟩, ⟨[(2, .i32)], #[], .ret [2]⟩]⟩
  Fmir.exec p 2 [selector, .i32 9] zeroWord

#guard match runResolvedEdge (.i32 0) 1 with
  | .ret [.i32 9] mem => mem == zeroWord
  | _ => false

#guard match runResolvedEdge (.i32 2) 99 with
  | .trap .indirectCallTypeMismatch => true
  | _ => false

private def undefinedEdge (slot : UInt32) : Bool :=
  match runResolvedEdge (.i32 slot) 99 with
  | .trap .undefinedElem => true
  | _ => false

#guard undefinedEdge 1 && undefinedEdge 3 && undefinedEdge 4

#guard match runResolvedEdge (.i64 0) 1 with
  | .trap .unreachable => true
  | _ => false

-- A one-tick return leaves the remaining scheduled rows inert.
private def paddingProgram : Fmir.Program :=
  ⟨0, 1, #[⟨[], #[.const32 9 0], .ret [0]⟩]⟩

#guard match Fmir.Schedule.rows paddingProgram 3 [] zeroWord with
  | [.ret [.i32 9] a, .ret [.i32 9] b, .ret [.i32 9] c] =>
    a == zeroWord && b == zeroWord && c == zeroWord
  | _ => false

-- Call-free callee splicing is certified by InlineFunc.lower_exec (at a
-- caller-supplied callee tick budget). These checks exercise the actual
-- recognizer/checker path against the SMIR executor. The callee has real
-- control flow (a `brIf` on its parameter), so the relocated arms must reach
-- the right block on each path.
private def calleeBranch : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 2, entry := 0
    blocks := #[⟨[(0, .i32)], #[], .brIf 0 1 [] 2 []⟩,
                ⟨[], #[.const32 100 1], .ret [1]⟩,
                ⟨[], #[.const32 7 1], .ret [1]⟩]
    loopBounds := [] }

private def callerOfLeaf : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 2, entry := 0
    blocks := #[⟨[], #[], .call 1 [0] [1] 1 []⟩,
                ⟨[], #[], .ret [1]⟩]
    loopBounds := [] }

/-- Compare the spliced dispatcher with the SMIR executor on the same input. -/
private def spliceAgrees (arg : Smir.Value) : Bool :=
  match Fmir.InlineFunc.lower #[callerOfLeaf, calleeBranch] 0 with
  | none => false
  | some p =>
    reprStr (Smir.execFunc #[callerOfLeaf, calleeBranch] 0 (p.arms.size + 1) [arg] ByteArray.empty) ==
      reprStr (Fmir.exec p p.arms.size [arg] ByteArray.empty)

#guard spliceAgrees (.i32 5)
#guard spliceAgrees (.i32 1)
#guard spliceAgrees (.i32 0)

-- Probe: a callee whose jump targets a block index at the end of its block
-- array. SMIR has no such block and traps; the splice shifts the target by
-- one, which would land on the landing arm instead.
private def oobCallee : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 1, entry := 0
    blocks := #[⟨[], #[], .jmp 1 []⟩]
    loopBounds := [] }

private def oobProbe (v : Smir.Value) : Bool :=
  match Fmir.InlineFunc.lower #[callerOfLeaf, oobCallee] 0 with
  | none => true
  | some p =>
    reprStr (Smir.execFunc #[callerOfLeaf, oobCallee] 0 (p.arms.size + 1) [v] ByteArray.empty) ==
      reprStr (Fmir.exec p p.arms.size [v] ByteArray.empty)

#guard oobProbe (.i32 7)

-- Probe 2: arity matches the signature, so `Site.check` accepts, and the
-- callee's own jump target is out of range (block 1 of a one-block CFG).
-- SMIR traps; the splice shifts the target to `1 + 1`, which is exactly the
-- landing arm index. This is the case that would silently reinterpret a trap.
private def oobCallee3 : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 2, entry := 0
    blocks := #[⟨[(0, .i32)], #[], .jmp 1 [0]⟩]
    loopBounds := [] }

-- A callee whose jump targets a block past its own CFG is refused: SMIR traps
-- (`no such block`) while the splice would shift the target onto the landing
-- arm and return the caller's value, silently reinterpreting a trap.
private def oobProbe3 (v : Smir.Value) : Bool :=
  match Fmir.InlineFunc.lower #[callerOfLeaf, oobCallee3] 0 with
  | none => true
  | some p =>
    reprStr (Smir.execFunc #[callerOfLeaf, oobCallee3] 0 (p.arms.size + 1) [v] ByteArray.empty) ==
      reprStr (Fmir.exec p p.arms.size [v] ByteArray.empty)

#guard oobProbe3 (.i32 7)

-- The same hazard through a branch: an out-of-range `yes` edge must be refused
-- in both directions, not only on the taken path.
private def oobBranchCallee : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 2, entry := 0
    blocks := #[⟨[(0, .i32)], #[], .brIf 0 1 [] 0 []⟩]
    loopBounds := [] }

private def oobBranchProbe (v : Smir.Value) : Bool :=
  match Fmir.InlineFunc.lower #[callerOfLeaf, oobBranchCallee] 0 with
  | none => true
  | some p =>
    reprStr (Smir.execFunc #[callerOfLeaf, oobBranchCallee] 0 (p.arms.size + 1) [v] ByteArray.empty) ==
      reprStr (Fmir.exec p p.arms.size [v] ByteArray.empty)

#guard oobBranchProbe (.i32 7)





-- A callee returning a slot outside its own frame is refused: SMIR's read of
-- an absent slot defaults, whereas a relocated slot would fall out of the
-- private frame, so the splice must not silently reinterpret it.
private def badReturnCallee : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 1, entry := 0
    blocks := #[⟨[], #[], .ret [5]⟩]
    loopBounds := [] }

private def badReturnCaller : Smir.Func :=
  { signature := ⟨[], [.i32]⟩, nVals := 1, entry := 0
    blocks := #[⟨[], #[], .call 1 [] [0] 1 []⟩,
                ⟨[], #[], .ret [0]⟩]
    loopBounds := [] }

#guard (Fmir.InlineFunc.lower #[badReturnCaller, badReturnCallee] 0).isNone

-- The SMIR executor places call arguments in slots `0 ..< arity` (`mkFrame`)
-- and never binds the entry block's declared parameters. The splice binds the
-- entry arm's parameters, so a non-positional entry layout is refused: for
-- this callee SMIR returns the argument from slot 0 while a naive splice
-- would bind slot 1 and return slot 0's initial zero.
private def oddEntryCallee : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 2, entry := 0
    blocks := #[⟨[(1, .i32)], #[], .ret [0]⟩]
    loopBounds := [] }

private def oddEntryCaller : Smir.Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 1, entry := 0
    blocks := #[⟨[], #[], .call 1 [0] [0] 1 []⟩,
                ⟨[], #[], .ret [0]⟩]
    loopBounds := [] }

#guard (Fmir.InlineFunc.lower #[oddEntryCaller, oddEntryCallee] 0).isNone

-- Broader agreement sweep for the (uncertified) splicing pass: for each callee
-- shape below, lowering must either refuse it or agree with the SMIR executor.
private def shapeBlock (params : List (Smir.ValId × Smir.Ty)) (body : Array Smir.Instr)
    (term : Smir.Terminator) : Smir.Block := ⟨params, body, term⟩

private def shapeProbe (callee : Smir.Func) (vals : List Smir.Value) : Bool :=
  let args : List Smir.ValId := (List.range callee.signature.params.length).map id
  let caller : Smir.Func :=
    { signature := ⟨[], [.i32]⟩, nVals := 4, entry := 0
      blocks := #[shapeBlock [] #[] (.call 1 args [3] 1 []),
                  shapeBlock [] #[] (.ret [3])]
      loopBounds := [] }
  match Fmir.InlineFunc.lower #[caller, callee] 0 with
  | none => true
  | some p =>
    reprStr (Smir.execFunc #[caller, callee] 0 16 vals ByteArray.empty) ==
      reprStr (Fmir.exec p p.arms.size vals ByteArray.empty)

private def shapeFunc (entryParams : List (Smir.ValId × Smir.Ty)) (body : Array Smir.Instr)
    (term : Smir.Terminator) (nVals : Nat) (extra : List Smir.Block := [])
    (entry : Nat := 0) : Smir.Func :=
  { signature := ⟨entryParams.map Prod.snd, [.i32]⟩, nVals := nVals, entry := entry
    blocks := (#[shapeBlock entryParams body term] ++ extra.toArray), loopBounds := [] }

#guard shapeProbe (shapeFunc [(0, .i32)] #[.const32 5 0] (.ret [0]) 1) [.i32 9]
#guard shapeProbe (shapeFunc [(0, .i32), (1, .i32)] #[.bin .add 0 1 0] (.ret [0]) 2)
  [.i32 3, .i32 4]
#guard shapeProbe (shapeFunc [(0, .i32)] #[] (.jmp 1 [0]) 1
  [shapeBlock [(0, .i32)] #[.const32 8 0] (.ret [0])]) [.i32 1]
#guard shapeProbe (shapeFunc [(0, .i32)] #[] (.switch 0 #[1, 2] 1 []) 1
  [shapeBlock [] #[.const32 10 0] (.ret [0]), shapeBlock [] #[.const32 20 0] (.ret [0])])
  [.i32 1]
#guard shapeProbe (shapeFunc [(0, .i32)] #[.load 0 0 0] (.ret [0]) 1) [.i32 0]
#guard shapeProbe (shapeFunc [(0, .i32)] #[] (.ret [0]) 1
  [shapeBlock [(0, .i32)] #[.const32 11 0] (.ret [0])] 1) [.i32 2]
#guard shapeProbe (shapeFunc [(0, .i32)] #[.const32 6 0] (.ret [0]) 1) [.i32 5]
#guard shapeProbe (shapeFunc [(0, .i32)] #[.eqz 0 0] (.ret [0]) 1) [.i32 0]
#guard shapeProbe (shapeFunc [(0, .i32)] #[.bin .shrS 0 0 0] (.ret [0]) 1) [.i32 8]

-- Correct length and a correct final row are insufficient: the middle
-- row must also satisfy the local transition, even after a return.
example : ¬ Fmir.Schedule.Accepts paddingProgram 3 [] zeroWord
    [.ret [.i32 9] zeroWord, .trap .unreachable, .ret [.i32 9] zeroWord]
    (.ret [.i32 9] zeroWord) := by
  intro h
  unfold Fmir.Schedule.Accepts at h
  obtain ⟨_, _, _, trace, _⟩ := h
  cases trace with
  | tick _ rest =>
    cases rest with
    | tick impossible _ => cases impossible

/-- A checked call-free callee may contain a finite loop. Its execution
needs more FMIR ticks than the number of arms in the spliced program. -/
private def inlineLoopCallee : Smir.Func := {
  nVals := 2
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := [(1, 4)]
  blocks := #[
    { params := [], body := #[.const32 4 0], term := .jmp 1 [0] },
    { params := [(0, .i32)], body := #[.const32 1 1, .bin .sub 0 1 0],
      term := .brIf 0 1 [0] 2 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

private def badEntryCallee : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 1
  loopBounds := []
  blocks := #[{ params := [], body := #[], term := .ret [] }]
}

private def badEntryCaller : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [] [] 1 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

-- An absent entry arm must not be accepted: SMIR traps, while the splice
-- would dispatch to its landing arm and return the caller's result.
#guard Fmir.InlineFunc.lower #[badEntryCaller, badEntryCallee] 0 = none

-- A continuation operand outside the caller frame must be refused: SMIR
-- defaults that read to zero in the caller-sized env, while the splice's
-- landing arm reads it in the combined frame and would return a callee
-- private value instead.
private def oobRetCallee : Smir.Func := {
  nVals := 1
  signature := { params := [], results := [.i32] }
  entry := 0
  loopBounds := []
  blocks := #[{ params := [], body := #[.const32 42 0], term := .ret [0] }]
}

private def oobRetCaller : Smir.Func := {
  nVals := 1
  signature := { params := [], results := [.i32] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [] [0] 1 [] },
    { params := [], body := #[], term := .ret [1] }
  ]
}

#guard Fmir.InlineFunc.lower #[oobRetCaller, oobRetCallee] 0 = none

-- The recognizer now accepts callers with more than two blocks and a
-- continuation other than block 1, provided the call block is block 0 and the
-- continuation returns.
private def callViaCont2Caller : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [] [] 2 [] },
    { params := [], body := #[], term := .ret [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

-- A caller whose call block is not block 0 is still refused.
private def callFromBlock1Caller : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .ret [] },
    { params := [], body := #[], term := .call 1 [] [] 2 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

-- A caller whose callee itself contains a call (an unresolved call graph) is
-- refused by the recognizer: `FromSmir.lower` never accepts a call-containing
-- function, so the nested callee has no lowering and `lower` returns `none`.
private def nestedCallee : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 2 [] [] 1 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

private def nestedCaller : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [] [] 1 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

private def nestedLeaf : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[{ params := [], body := #[], term := .ret [] }]
}

#guard Fmir.InlineFunc.lower #[nestedCaller, nestedCallee, nestedLeaf] 0 = none

-- An untyped call site: the argument's runtime type need not match the callee
-- signature. Both SMIR's `execCall` guard and the spliced dispatch's `bindArgs`
-- trap `.unreachable`, so the recognizer still accepts the site and the
-- composition theorem needs no static typing hypothesis.
private def i64Callee : Smir.Func := {
  nVals := 1
  signature := { params := [.i64], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [(0, .i64)], body := #[], term := .ret [] }
  ]
}

private def i32ArgCaller : Smir.Func := {
  nVals := 1
  signature := { params := [.i32], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [0] [] 1 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

#guard (Fmir.InlineFunc.lower #[i32ArgCaller, i64Callee] 0).isSome
#guard match Fmir.InlineFunc.lower #[i32ArgCaller, i64Callee] 0 with
  | some p =>
    reprStr (Fmir.exec p 3 [.i32 7] ByteArray.empty) ==
      reprStr (Smir.execFunc #[i32ArgCaller, i64Callee] 0 6 [.i32 7] ByteArray.empty)
  | none => false

private def inlineLoopCaller : Smir.Func := {
  nVals := 0
  signature := { params := [], results := [] }
  entry := 0
  loopBounds := []
  blocks := #[
    { params := [], body := #[], term := .call 1 [] [] 1 [] },
    { params := [], body := #[], term := .ret [] }
  ]
}

#guard (Fmir.InlineFunc.lower #[callViaCont2Caller, inlineLoopCallee] 0).isSome
#guard Fmir.InlineFunc.lower #[callFromBlock1Caller, inlineLoopCallee] 0 = none

-- The unconditional acyclic path: `AcyclicFuel.infer` on the callee supplies
-- the tick budget `k = budget / 2`, discharging `lower_exec`'s `finishes`
-- side condition. The spliced dispatcher then agrees with SMIR at
-- `budget / 2 + 2` FMIR ticks against `2 * (budget / 2 + 2)` SMIR fuel.
private def acyclicBudgetProbe (arg : Smir.Value) : Bool :=
  match Fmir.InlineFunc.lower #[callerOfLeaf, calleeBranch] 0,
    Revold.Theorems.AcyclicFuel.infer calleeBranch with
  | some p, some budget =>
    let k := budget / 2
    reprStr (Smir.execFunc #[callerOfLeaf, calleeBranch] 0 (2 * (k + 2)) [arg] ByteArray.empty) ==
      reprStr (Fmir.exec p (k + 2) [arg] ByteArray.empty)
  | _, _ => false

#guard acyclicBudgetProbe (.i32 5)
#guard acyclicBudgetProbe (.i32 0)
#guard Revold.Theorems.AcyclicFuel.infer calleeBranch = some 4

-- Refutation of the former proposed `lower_exec` statement: no existential
-- SMIR fuel can turn this FMIR timeout into a return. The correct theorem
-- must quantify a callee tick budget; `arms.size + 1` is not one for loops.
#guard match Fmir.InlineFunc.lower #[inlineLoopCaller, inlineLoopCallee] 0 with
  | none => false
  | some p =>
    match Fmir.exec p (p.arms.size + 1) [] ByteArray.empty,
      Smir.execFunc #[inlineLoopCaller, inlineLoopCallee] 0 30 [] ByteArray.empty with
    | .timeout, .ret [] final => final.size == 0
    | _, _ => false

-- With the callee's settlement budget supplied (a loop that terminates), the
-- spliced program agrees with SMIR at exactly `k + 2` FMIR ticks against
-- `2 * k + 2` SMIR fuel — the shape of `InlineFunc.lower_exec_of_bounded`.
private def loopBudgetProbe (k : Nat) : Bool :=
  match Fmir.InlineFunc.lower #[inlineLoopCaller, inlineLoopCallee] 0 with
  | none => false
  | some p =>
    reprStr (Smir.execFunc #[inlineLoopCaller, inlineLoopCallee] 0 (2 * k + 2) [] ByteArray.empty) ==
      reprStr (Fmir.exec p (k + 2) [] ByteArray.empty)

#guard loopBudgetProbe 9
#guard loopBudgetProbe 20

end Revold.Theorems.CompilerRegression
