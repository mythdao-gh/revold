# Wasm→SMIR backward completeness

2026-12-16 · v1 · Baseline: `ec7ff26` (conditional CFG reachability)

## 1. Headline

**Lean proves backward completeness for every function the current translator accepts.**

| Change | Where | State | What it means |
|---|---|---|---|
| Replay structured labels | `WasmControl.lean` | Done | A branch can exit nested blocks or restart a loop. |
| Certify emitted blocks | `CompilerSites.lean` | Done | Successful translation establishes the certificate. |
| Match returns and traps | `ControlCfg.lean` and `CompilerSites.lean` | Done | Target outcomes have source witnesses. |
| Run both interpreters in CI | `CompilerRegression.lean` | Done | Regressions exercise loop restart, joins, and traps. |

## 2. What it means

The theorem starts from the actual `transFunc` result and a non-timeout `execFunc` execution.
It derives a `Wasm.evalSeq` execution without assuming a simulation or validating a loop bound.
`#print axioms` confirms there are no admitted proofs in the theorem's dependencies.

## 3. Still open

- The forward direction and a validated fuel bound are separate from backward completeness.
- The translator still refuses calls, `br_table`, and joins that require block parameters.
- Wasm spec conformance, Rust/Hax equivalence, and the later IR and circuit stages remain open.

## Changelog

- 2026-12-16: Summarize commits `6750044`, `4afc161`, and `038c4e0`.
