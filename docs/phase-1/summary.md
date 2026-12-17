# Wasm→SMIR interpreter equivalence

2026-12-16 · v1 · Baseline: `ec7ff26` (conditional CFG reachability)

## 1. Headline

**Lean proves both directions of interpreter equivalence for the current accepted fragment.**

| Change | Where | State | What it means |
|---|---|---|---|
| Replay structured labels | `WasmControl.lean` | Done | A branch can exit nested blocks or restart a loop. |
| Certify emitted blocks | `CompilerSites.lean` | Done | Successful translation establishes the certificate. |
| Match returns and traps | `ControlCfg.lean` and `CompilerSites.lean` | Done | Target outcomes have source witnesses. |
| Prove forward preservation | `CompilerSites.lean` | Done | A source exit fixes a sufficient target budget. |
| Lower branch tables | `FromWasm.lean` | Done | Indexed and default edges have checked destinations. |
| Lift to translated modules | `CompilerSites.lean` | Done | Function indices select corresponding bodies. |
| Infer fixed acyclic fuel | `AcyclicFuel.lean` | Done | One checked budget realizes the same results as existential fuel. |
| Check Rust arithmetic | `hax/Arithmetic.lean` | Done | Hax connects extracted wrapping arithmetic to SMIR. |
| Run both interpreters in CI | `CompilerRegression.lean` | Done | Regressions exercise loop restart, joins, and traps. |

## 2. What it means

The theorem starts from the actual `transFunc` result and a non-timeout `execFunc` execution.
It derives a `Wasm.evalSeq` execution without assuming a simulation or validating a loop bound.
`#print axioms` confirms there are no admitted proofs in the theorem's dependencies.

## 3. Still open

- Acyclic functions have checked fuel inference. Cyclic functions still need a certified decreasing rank; loop declarations alone do not supply one.
- Both evaluators check indirect calls. Local call agreement is proven; lowering still refuses calls and value-carrying joins.
- Wasm spec conformance, verified Rust decoder equivalence, and the later IR and circuit stages remain open.

## Changelog

- 2026-12-16: Summarize backward completeness, then add forward preservation, module equivalence, and fuel accounting.
