# SMIR — Shared Module IR (SPEC v0.1)

L1 in the revold IR ladder. A typed SSA module IR modeled on Volar IR /
Cranelift's shape: **blocks with parameters, not phis**.

Trust status: **trusted** (same tier as L0). The Rust decoder that produces
SMIR from real `.wasm` is untrusted and proven equivalent to the Lean L0→L1
translation via Hax (Phase 1 deliverable).

Source of truth: `lean/Revold/Smir/Types.lean` (definition) and
`lean/Revold/Smir/Exec.lean` (evaluator).

## Compartments

The `Revold.Smir` namespace imports nothing from `Revold.Wasm`. The L0→L1
translation lives in `Revold.Smir.FromWasm`. It and the cross-layer proofs
name both vocabularies.

## Vocabulary

### Identifiers

- `ValId`   — SSA value; a function's values are `0 ..< nVals`
- `BlockId` — index into `Func.blocks`
- `FuncId`  — index into `Module.funcs`
- `TypeId`  — index into `Module.types`

### Types

`Ty = i32 | i64 | funcref | externref` — the L0 scope, minus nothing.
No floats, no SIMD, ever (they cannot enter at L0, so no layer needs them).

`FuncType` = `params : List Ty`, `results : List Ty`.

### Instructions (`Instr`, pure)

| constructor | meaning |
|---|---|
| `const32 v dst` | bind `dst := v` |
| `const64 v dst` | bind `dst := v` |
| `bin` / `bin64` `op x y dst` | i32 / i64 arithmetic; trapping ops see below |
| `eqz` / `eqz64` `x dst` | i32 / i64 zero test; result is i32 |
| `load off addr dst` | `dst := u32le(mem[addr+off..])`, traps OOB |
| `store off addr src` | `mem[addr+off..] := u32le(src)`, traps OOB |

`BinOp` covers add/sub/mul, `divS/divU/remS/remU` **with a `check : Bool`
flag** (`true` = WASM trapping semantics; `false` = wrapping hardware
semantics, kept for circuit lowering where division-by-zero must not trap),
and bitwise/shift ops.

### Terminators (`Terminator`, one per block)

| constructor | meaning |
|---|---|
| `jmp target args` | jump, passing block parameters |
| `brIf cond target args elseT elseArgs` | conditional branch |
| `switch scrutinee targets default args` | multi-way branch on value |
| `call f fnArgs dsts cont contArgs` | direct call; results bound to `dsts`; continue at `cont` |
| `callIndirect ty table selector fnArgs dsts cont contArgs` | resolve the selector in an immutable table and check the callee signature |
| `ret vals` | return from function |

### Structure

- `Block` = `params : List (ValId × Ty)`, `body : Array Instr`, `term : Terminator`
- `Func` = `signature`, `nVals`, `entry : BlockId`, `blocks : Array Block`,
  `loopBounds : List (BlockId × Nat)`
- `Module` = `types`, `funcs`, `memoryPages : Nat`, `globals`

## Semantics (evaluator, `Exec.lean`)

- State: `St = ⟨env : Array Value, mem : ByteArray⟩`. Each edge reads its
  arguments before binding them to the destination block’s parameter slots.
  Missing values, arity or type mismatches, and duplicate or out-of-bounds
  parameter destinations trap. A loop can rebind its parameters on re-entry.
- Calls: the callee gets a fresh environment sized by `nVals` and the
  caller's memory. Return binds result values to `dsts` and passes final
  memory to `cont`. Callee fuel exhaustion propagates as a timeout.
- Traps: `divByZero`, `intOverflow` (signed `INT_MIN / -1`), `outOfBounds`,
  `undefinedElem`, `indirectCallTypeMismatch`, and `unreachable`.
- Fuel: evaluation is fuel-bounded (`.timeout` on exhaustion). `Run.lean`
  spends one unit on block entry and one on terminator dispatch; a
  call-free path visiting `N` blocks and ending in a return needs `2*N`
  units (including its final return dispatch). `ModuleFuel.infer` checks
  a module-wide rank over jumps, call entries, and continuations. This
  certifies a depth budget for acyclic combined graphs, not a total visit
  count. It checks every non-null indirect target that names a function,
  including signature mismatches, and does not infer cyclic bounds.
- Unchecked division by zero yields 0 (hardware wrapping semantics) — this
  is the form circuits need; the `check : Bool` flag keeps both meanings
  in one IR.

## Validation obligations (to be formalized in `Smir/Validate.lean`)

1. All `ValId`s referenced by a function are `< nVals`.
2. All `BlockId`s are `< blocks.size`; all `FuncId`s are `< funcs.size`.
3. Block parameter arity matches every jump into the block.
4. SSA: each `dst` is bound at most once per function.
5. Back edges (per the CFG) point at blocks with a `loopBounds` entry;
   the bound is an upper bound on iterations from any entry.
6. Types: every instruction's operands/results have the expected `Ty`.

## Spec predicate (`Smir/Spec.lean`, planned)

`Spec_smir m f input output` — function `f` of module `m`, invoked with
`input`, either traps, or produces `output` within the fuel bound implied
by `loopBounds`. The L0→L1 translation's preservation theorem is:

- **Soundness**: if WASM execution of `f` on `input` yields `output`, then
  SMIR execution of `translate f` on `input` yields the translated
  `output` (same trap or same result).
- **Completeness**: if SMIR execution of `translate f` yields `output`
  (within fuel), then WASM execution of `f` yields `output` too.

Together: `Spec_wasm f ⇔ Spec_smir (translate f)` for validated modules.

### Interpreter equivalence in Lean

`Theorems/CompilerSites.lean` proves `transFunc_complete` for every
successful `transFunc` translation. A non-timeout SMIR run from matching
memory and an empty source operand stack has a `Wasm.evalSeq` witness with
the same return values and final memory, or the same trap kind. The caller does not supply a
simulation, a certificate, or a validated loop bound.

The compiler proof derives the block-entry sites and checks bounds,
stack agreement, and lexical targets. `Theorems/ControlCfg.lean` replays
certified edges by induction on target fuel. This includes loop restarts
and branches through nested labels. `transFunc_preserves` proves the
forward direction: a source exit at fuel `s` is reproduced by SMIR at
fuel `2 * 3^s` or above. `transFunc_equiv` combines both directions when
each interpreter may use its own fuel.

`Theorems/TargetFuel.lean` proves that two fuel units per certified block
visit suffice. A decreasing rank on reachable states bounds the visit
count; loop declarations alone do not establish such a rank.
`Theorems/AcyclicFuel.lean` infers and checks a reverse topological rank
against every block and edge, including unselected switch destinations.
For accepted acyclic functions, `transModule_equiv_at_budget` proves both
directions of interpreter equivalence at one fixed target budget. The check
does not validate operand types or rule out runtime traps.

These results compare the implemented interpreters, not the WebAssembly
standard. The translator lowers `br_table` when all target labels agree
on the remaining operand IDs. It still refuses calls and joins that
require block parameters.
