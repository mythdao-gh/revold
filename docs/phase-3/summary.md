# Phase 3 — Clean circuit lowering: progress checkpoint

2026-12-17 · v4 · Baseline: Phase 3 in `PLAN.md`

## 1. Headline

**Closed Wasm addition and constant stores now compile to verified Clean circuits.**
General FMIR lowering and Rust equivalence remain open.

| Brief | State | What the proof covers |
|---|---|---|
| P3-1 Lower and verify word arithmetic | In progress | Wrapping i32 addition through the actual frontend |
| P3-2 Constrain guarded dispatcher rows | In progress | Return-or-trap branches and inert padding |
| P3-3 Interpret storage in Clean | In progress | Range-sized banks and versioned reads |
| P3-4 Compose Wasm and circuit specifications | In progress | Constraint and witness proofs for certified clocks |

## 2. What it means

`ResolveStores.compile_correct` binds the dense bank to the Wasm instance, including active data segments.
It proves that the emitted channel messages balance and the final bank matches Wasm execution.
An out-of-bounds store is refused, not compiled into a partial write.
`PrefixBank.compile_correct` limits channel messages to the written prefix and reconstructs the full final memory.

`CompiledClock` composes certified entry and tick circuits with either an inferred acyclic budget or a supplied rank.
The proof works for arbitrary satisfying assignments. The converse uses Clean’s executable witness interpreter.
`GuardedStore.published_exec` connects one checked FMIR store diamond to versioned bank claims.

## 3. Still open

- Parameter reads and calls in the Wasm frontend still limit which programs reach circuit lowering.
- Runtime i32 accesses are proven for checked FMIR shapes. General tick emission is open.
- Range sizing covers static stores. Page tables and clock integration are open.
- The production Rust circuit emitter and witness generator are not yet covered by Hax equivalence.

## Changelog

- v4: Record runtime i32 loads and stores and their versioned channel composition.
- v3: Record versioned reads and guarded-store channel soundness.
- v2: Record range-sized storage and full-memory reconstruction.
- v1: Record the verified arithmetic, storage, and clock paths against the Phase 3 briefs.
