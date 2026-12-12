# Proof status tracker

Every layer edge and optimization gets a row. `lake build` is the CI that keeps
this table honest — a row is `proven` only when its theorem exists and compiles.

| Edge / pass | Layer | Statement | Status |
|---|---|---|---|
| L0 WASM semantics | L0 | trusted definition (`Revold/Wasm`) | seeded (types only) |
| WASD→SMIR translation | L0→L1 | `Spec_wasm ⇒ Spec_smir` | not started |
| SMIR passes (fold/DCE/CSE) | L1 | per-pass preservation | not started |
| SMIR→FMIR (inline, mux-loop, unroll) | L1→L2 | composite equivalence | not started |
| FMIR passes (guard/state simplification) | L2 | per-pass preservation | not started |
| FMIR→Clean circuit (incl. storage interpretation) | L2→L3 | `Spec_fmir ⇒ FormalCircuit.Spec` | not started |
| Rust passes ≡ Lean passes (hax) | all | per-pass equivalence | not started |
| Witness generator satisfies Completeness | L3 | hax-extracted generator | not started |
| Backend inheritance (Plonky3, R1CS) | L3→L4 | Clean's existing theorems | inherited |

## Environment pins (Phase 0)

- Clean: `v4.35.0` (git tag), Lean toolchain `v4.35.0`
- hax: `cargo-hax 0.5.0`, `hax-lib 0.5.0`
- Rust: stable (1.99.0 at Phase 0), total-Rust subset per PLAN.md §3.6.5
