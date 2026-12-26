/-
Revold — a formally-verified compiler from WebAssembly to zk circuits.

Root module: re-exports the IR layers. Layer ladder (each edge gets a
preservation theorem):

- L0 `Revold.Wasm`  — trusted WebAssembly core-subset semantics
- L1 `Revold.Smir`  — Shared Module IR: typed SSA, blocks-with-parameters,
  calls-with-continuations, bounded back edges
- L2 `Revold.Fmir`  — Flattened Module IR: a call-free dispatcher; call
  elimination and checked loop lowering remain open
- L3 `Revold.Circuit` — Clean circuit lowering, starting with wrapping i32 addition
-/
module

public import Revold.Wasm.Values
public import Revold.Wasm.Instr
public import Revold.Wasm.State
public import Revold.Wasm.Module
public import Revold.Smir.Types
public import Revold.Smir.Exec
public import Revold.Smir.Run
public import Revold.Smir.Relocate
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine
public import Revold.Theorems.Memory
public import Revold.Theorems.Cfg
public import Revold.Theorems.Block
public import Revold.Theorems.Func
public import Revold.Theorems.Reachability
public import Revold.Theorems.Linear
public import Revold.Theorems.WasmControl
public import Revold.Theorems.WasmRank
public import Revold.Theorems.ControlCfg
public import Revold.Theorems.CompilerSites
public import Revold.Theorems.TargetFuel
public import Revold.Theorems.AcyclicFuel
public import Revold.Theorems.ModuleFuel
public import Revold.Theorems.SmirFuel
public import Revold.Theorems.CallAgreement
public import Revold.Theorems.Relocate
public import Revold.Theorems.PrefixStable
public import Revold.Theorems.RunLocality
public import Revold.Theorems.ArmShift
public import Revold.Theorems.Chain
public import Revold.Theorems.SegmentChain
public import Revold.Theorems.ChainSeg
public import Revold.Theorems.SpliceReach
public import Revold.Theorems.ExitClosed
public import Revold.Theorems.Reaches
public import Revold.Theorems.InlineLeaf
public import Revold.Theorems.InlineFunc
public import Revold.Theorems.Flatten
public import Revold.Fmir.Indirect
public import Revold.Theorems.AcyclicPipeline
public import Revold.Theorems.BoundedPipeline
public import Revold.Theorems.Countdown
public import Revold.Theorems.ScheduledPipeline
public import Revold.Circuit.Addition32
public import Revold.Circuit.ClosedAddition32
public import Revold.Circuit.Branch32
public import Revold.Circuit.WordStorage
public import Revold.Circuit.DenseBank
public import Revold.Circuit.DynamicLoad
public import Revold.Circuit.DynamicStore
public import Revold.Circuit.DynamicMemory
public import Revold.Circuit.GuardedBranch
public import Revold.Circuit.GuardedStore
public import Revold.Circuit.BankChannel
public import Revold.Circuit.StaticStores
public import Revold.Circuit.PrefixBank
public import Revold.Circuit.CompiledClock
