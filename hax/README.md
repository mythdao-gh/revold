# hax integration

The Rust crates under `rust/` are the *untrusted but checked* production
implementation (PLAN.md §3.4). hax (`cargo hax into lean`) extracts each crate
into a Lean package under `rust/<crate>/proofs/lean/`, which is built in CI
(`.github/workflows/ci.yml`, job `hax`).

## Rules

1. Only the total-Rust subset is allowed (PLAN.md §3.6.5): no `&mut` aliasing,
   no `impl Trait`, no unbounded loops. If hax rejects it, simplify the Rust —
   do not work around hax.
2. The generated `proofs/lean/` directories are build artifacts: gitignored,
   regenerated in CI. Cross-package equivalence proofs live here, outside the
   generated tree. Reference-only proofs live in `lean/Revold/Theorems/`.
3. `hax-lib 0.5.0` is pinned in `rust/Cargo.toml`; bump deliberately alongside
   `cargo-hax` (see `docs/proof-status.md` for pins).

## Run the arithmetic equivalence check

From the repository root:

```sh
(cd rust/revold-compiler && cargo hax into lean)
sh hax/check.sh
```

`Arithmetic.lean` checks extracted wrapping addition, subtraction, and
multiplication; bitwise AND, OR, and XOR; signed and unsigned division;
and unsigned remainder at both widths against `Smir.evalBin`. The i32
proofs distinguish a zero divisor from signed overflow. The i64 API
reports both as `None`. These proofs do not yet cover the whole evaluator
or any Wasm decoder.
