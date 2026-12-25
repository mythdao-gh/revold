# Proof status tracker

Every layer edge and optimization gets a row. `lake build` is the CI that keeps
this table honest — a row is `proven` only when its theorem exists and compiles.

| Edge / pass | Layer | Statement | Status |
|---|---|---|---|
| L0 WASM semantics | L0 | trusted definition (`Revold/Wasm`) | subset evaluator implemented; spec conformance open |
| Straight-line pure fragment (const/bin/eqz) | L0→L1 | `transPure_sound` (Theorems/StraightLine) | **proven, sorry-free** |
| Memory fragment (load/store) | L0→L1 | `transPureM_sound` (Theorems/Memory) | **proven, sorry-free** |
| readU32Le/writeU32Le agreement | L0↔L1 | `readU32Le_agree`/`writeU32Le_agree` | **proven (rfl)** |
| WASM→SMIR translation (CFG, calls, traps) | L0→L1 | `Spec_wasm ⇔ Spec_smir` | both directions proven for accepted functions; deriving a static budget from loop declarations and supporting calls remain open |
| CFG terminator agreement (empty-parameter edges) | L0→L1 | `execTerm_jmp_nil`, `execTerm_brIf_nil`, `execTerm_switch_nil` (Theorems/Cfg) | **proven, sorry-free** |
| Typed block parameter binding | L1 | `bindParams_agree` (Theorems/CallAgreement) | **proven**: parallel argument reads, typed destinations, and preservation of unrelated live values and memory; Wasm lowering still emits empty parameters |
| Wasm branch tables | L0↔L1 | `lowerTable_select`, `transFunc_equiv` | **proven** for accepted targets, including defaults and loop backedges |
| Initial table snapshots | L0→L1 | `Module.instantiate_indices`, `transModule_resolveIndirect` | **proven**: a snapshot from the source AST preserves dispatch against translated function indices |
| Local call execution | L0↔L1 | `execDirect_agrees`, `execIndirect_agrees`, `execIndirect_trap_agrees` (Theorems/CallAgreement) | **proven** under callee and continuation agreement; lowering still refuses calls |
| Executor bridge (array↔list suffix) | L0→L1 | `runInstrsFrom_eq_execFrom` (Theorems/Cfg) | **proven, sorry-free** |
| Block-local preservation (body+terminator) | L0→L1 | `block_preserve` (Theorems/Block) | **proven, sorry-free** |
| ret agreement + pointwise value correspondence | L0→L1 | `execTerm_ret_nil`, `corr_map`, `ret_list_eq` (Theorems/Cfg) | **proven, sorry-free** |
| Chain composition (jmp→ret, fuel accounting) | L0→L1 | `chain_two` (Theorems/Cfg) | **proven, sorry-free** |
| Function-level: straight-line fragment | L0→L1 | `func_preserve_straight` (Theorems/Func), relative to `evalPureM` and a matching single-block body | **proven, sorry-free** |
| CFG backward reachability | L1→L0 | `execBlock_complete`, `execFunc_complete` (Theorems/Reachability) | **proven under `BackwardSimulation` and entry correspondence**; the compiler-specific theorem below instead derives a static certificate |
| Straight-line compiler completeness (returns and traps) | L1→L0 | `transFunc_linear_complete` (Theorems/Linear) | **proven, sorry-free** for actual `transFunc` output, with an empty source operand stack |
| Source control replay | L0 | `evalSeq_of_le`, `Resumes.enterBlock`, `Resumes.enterLoop`, `Resumes.enterIf`, `Resumes.branch` (Theorems/WasmControl) | **proven, sorry-free**; used by `ControlCfg` to replay structured execution |
| Source resumption rank | L0 | `ResumesAt` (Theorems/WasmRank) | **proven, sorry-free**; strict decrease at structured entry, branches, and fallthrough |
| Compiler backward completeness (all accepted functions) | L1→L0 | `transFunc_certified`, `transFunc_complete` (Theorems/CompilerSites) | **proven, sorry-free**; matching values and final memory, or exact trap, for each non-timeout execution, from an empty source stack. No assumed simulation or loop bound. |
| Compiler forward preservation and equivalence | L0↔L1 | `transFunc_preserves`, `transFunc_equiv` (Theorems/CompilerSites) | **proven, sorry-free**; for a source exit at fuel `s`, target fuel `2 * 3^s` suffices |
| Indexed module translation equivalence | L0↔L1 | `transModule_lookup`, `transModule_equiv` | **proven** for indexed functions in accepted modules |
| Call-free target fuel accounting | L1 | `Trace.exec`, `Ranked.execFunc` (Theorems/TargetFuel) | **proven, sorry-free**; a certified decreasing rank bounds visits, not inferred from loop metadata |
| Acyclic target fuel | L1 | `AcyclicFuel.transModule_equiv_at_budget` | **proven**: a checked, inferred budget realizes both directions of interpreter equivalence for accepted acyclic functions |
| Acyclic SMIR with calls | L1 | `ModuleFuel.infer_sound` | **proven**: checked dependency depths bound the actual evaluator through both call kinds and continuations; not an inliner or total visit bound |
| Translated empty Wasm block | L1→L0 | `transFunc_empty_block_complete`, `transFunc_empty_block_runs` (Theorems/Reachability) | **proven, sorry-free**; entry jumps to a distinct join block, returning at fuel 4 |
| SMIR passes (fold/DCE/CSE) | L1 | per-pass preservation | not started |
| SMIR→FMIR call-free dispatcher | L1→L2 | `Flatten.lower_exec` | **proven**: exact SMIR result at two fuel units per tick; inlining, checked loop bounds, and concrete-loop unrolling are open |
| Relocated SMIR callee body and landing edge | L1→L2 | `Relocate.runInstrs`, `bindResults`, `jumpStep` | **proven**: private slots, shared memory, exact body traps, and typed result transfer; frame initialization and inlining still open |
| Relocated argument binding | L1→L2 | `Relocate.bindArgsFrame`, `readsFrame`, `readsSelf`, `allInBounds` | **proven**: binding relocated parameters into an embedded frame writes only the private callee slots, and a successful argument read implies every slot is in bounds; axioms `[propext, Quot.sound]` |
| Linear direct leaf call chains | L1→L2 | `InlineLeaf.lower_exec` | **proven** for sequential calls with typed arguments, disjoint frames, and shared memory; exact return values, final memory, and traps at `p.arms.size` FMIR ticks versus `p.arms.size + 1` SMIR fuel |
| Call-free callee splicing | L1→L2 | `InlineFunc.lower_exec`, `dispatchStep`, `calleeAgrees`, `splicedAgrees`, `run_sticky`, `Relocate.bindArgsFrame`, `stepShiftError`/`Jump`/`Ret`/`Branch`/`Switch` | **proven** at a caller-supplied callee tick budget: `InlineFunc.lower_exec` composes the dispatch tick, the spliced callee run, and the SMIR `execCall` boundary — a checked single-call site splices into a program with `Fmir.exec site.program (k + 2) args mem = Smir.execFunc funcs fid (2 * (k + 2)) args mem` whenever the callee settles within budget `k` (`finishes`, ruling out the timeout-at-budget boundary), with axioms `[propext, Classical.choice, Quot.sound]`. The recognizer-level capstone `lower_exec_of_lower` extracts every structural hypothesis from `inspect_full` and the checker, leaving only the two semantic side conditions (argument typing and the callee settling within budget). For an acyclic callee certified by `AcyclicFuel.infer`, `lower_exec_of_acyclic` discharges the settlement condition entirely, giving `Fmir.exec p (budget / 2 + 2)` equal to SMIR at the inferred axis; `entryEnv_mkFrame` identifies the caller entry environment with the `mkFrame` frame. `lower_inspect` exposes the recognizer-plus-checker success as a `Site`. Supporting results: `lower_shape` (lowered program is the block-to-arm image), `calleeAgrees` (callee FMIR run = SMIR `execBlock` at `2k` fuel), `dispatchStep` (entry tick binds positional args into the fresh frame), `run_sticky` (finished FMIR runs are sticky, axioms `[propext, Quot.sound]`), and `InlineLeaf.mapM_getD`. The whole-run correspondence `splicedAgrees` shows that a `Good` callee whose edges stay inside its own CFG splices into the caller: a callee timeout or trap is reproduced at the same tick count, and a callee return becomes the caller's continuation result one tick later, for the landing arm. `splicedAgrees` shows that a `Good` callee whose edges stay inside its own CFG splices into the caller: a callee timeout or trap is reproduced at the same tick count, and a callee return becomes the caller's continuation result one tick later, for the landing arm. The remaining piece is composing the dispatch-arm entry with `splicedAgrees` and the SMIR `execCall` boundary to obtain `InlineFunc.lower_exec`. `Site.check` refuses callees naming out-of-frame transfer operands (otherwise SMIR defaults an absent slot while the splice traps) callees whose entry parameters are not positional (otherwise the splice binds the entry arm where SMIR binds `mkFrame` slots), callees naming a block target outside their own CFG (otherwise a shifted edge aliases the landing arm and a trap becomes a return), and callees whose `entry` index is outside their own arm array (otherwise SMIR traps `unreachable` while the splice dispatches to its landing arm and returns; guarded by `badEntryCallee`). The fixed-fuel composition `Fmir.exec p (p.arms.size + 1)` is **refuted**: a checked callee with a finite countdown loop returns under SMIR but times out at the fixed tick count, so the final theorem must quantify a callee tick budget (the `inlineLoop` regression records this); the remaining open work is composing the dispatch-arm entry with `splicedAgrees` and the SMIR `execCall` boundary at a caller-supplied tick bound |
| Wasm→FMIR at fixed ticks | L0↔L2 | `AcyclicPipeline.compile_equiv` | **proven** for accepted acyclic functions in initialized modules |
| Wasm→FMIR with a cyclic budget certificate | L0↔L2 | `BoundedPipeline.lower_equiv` | **proven** with a supplied rank and entry bound; `Countdown.budget` constructs an example for a typed back edge |
| Fixed FMIR row schedule | L0↔L2 | `ScheduledPipeline.acyclic_equiv`, `bounded_equiv` | **proven** for accepted inputs; every row is fixed, including padding; Clean constraints remain open |
| FMIR passes (guard/state simplification) | L2 | per-pass preservation | not started |
| FMIR→Clean wrapping i32 addition | L2↔L3 | `CleanLowering.Addition32.lower_spec` | **proven** for the exact one-arm addition program; guarded control and storage lowering remain open |
| FMIR→Clean constant-return branch | L2↔L3 | `CleanLowering.Branch32.lower_spec` | **proven** for a normalized i32 selector and two constant arms; arbitrary arm effects remain open |
| FMIR→Clean guarded clock | L2→L3 | `Clock.unroll`, `GuardedBranch.scheduled_accepts` | **proven** composition for certified ticks, instantiated for a return-or-trap dispatcher with inert padding; general arm lowering open |
| FMIR→Clean guarded store | L2↔L3 | `GuardedStore.published_exec`, `packed_witness` | **proven** for one in-bounds static store; sound channel claims and a matching Clean witness |
| FMIR→Clean single-word bank | L2↔L3 | `CleanLowering.WordStorage.lower_spec` | **proven** for an exact four-byte overwrite and readback; general memory channels remain open |
| FMIR→Clean dense bank | L2↔L3 | `DenseBank.lower_exec` | **proven** for in-bounds static store/readback with the entire bank exposed; no memory channel yet |
| FMIR→Clean runtime i32 load | L2↔L3 | `DynamicLoad.lower_exec` | **proven** for one dense-bank load, including the exact out-of-bounds trap |
| FMIR→Clean runtime i32 store | L2↔L3 | `DynamicStore.lower_exec` | **proven** for one dense-bank store, including the bounds trap and no partial write |
| Runtime store followed by load | L2↔L3 | `DynamicMemory.lower_exec`, `packed_witness` | **proven** for a checked FMIR arm; preserves trap precedence and certifies Clean witnesses from typed inputs |
| Dense-bank channel balance | L2↔L3 | `BankChannel.timeline_iff`, `timeline_memory`, `timeline_load` | **proven** for finite static store sequences and in-bounds reads from any snapshot |
| Checked static store sequences | L2↔L3 | `StaticStores.lowerProgram_correct` | **proven** for constant stores with checked capacity; general runtime memory traces and page tables remain open |
| Wasm→Clean closed constant stores | L0↔L3 | `ResolveStores.compile_correct` | **proven** for accepted closed store-only functions, with instantiated memory and balanced channels |
| Range-sized bank for closed Wasm stores | L0↔L3 | `PrefixBank.compile_correct` | **proven** for static store ranges; preserves the entire untouched suffix |
| Wasm→Clean closed i32 addition | L0↔L3 | `ClosedAddition32.compile_spec` | **proven** for a checked two-constant addition lowered through the actual frontend |
| Rust arithmetic ≡ Lean arithmetic (Hax) | L1 | `hax/Arithmetic.lean` | **proven** at both widths for wrapping add/sub/mul, AND/OR/XOR, signed and unsigned division, and unsigned remainder; i64 erases trap kinds |
| Wasm→Clean scheduled circuit | L0↔L3 | `CompiledClock.constraints_sound`, `witness_of_source` and bounded variants | **proven** with certified entry and tick circuits and an inferred acyclic or supplied state-rank budget |
| Witness generator satisfies Completeness | L3 | `CompiledClock.witness_correct` | **proven** for Clean’s interpreter given well-founded wire reads and bound inputs; Hax-extracted Rust generator not started |
| Backend inheritance (Plonky3, R1CS) | L3→L4 | Clean's existing theorems | inherited |

## Environment pins (Phase 0)

- Clean: `v4.35.0` (git tag), Lean toolchain `v4.35.0`
- hax: `cargo-hax 0.5.0`, `hax-lib 0.5.0`
- Rust: stable (1.99.0 at Phase 0), total-Rust subset per PLAN.md §3.6.5
