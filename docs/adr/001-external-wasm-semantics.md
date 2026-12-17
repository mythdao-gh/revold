# ADR 001: Use an external Lean Wasm semantics as the L0 adapter

- Status: accepted
- Date: 2026-12-17

## Decision

Revold should stop extending its hand-written `Revold.Wasm` evaluator as the
long-term semantic authority. The intended L0 interface is an adapter over an external, independently maintained Lean WebAssembly semantics. **Talos is the selected external oracle**, not a Revold dependency or trusted-computing-base component. A static Revold subset predicate selects the supported instructions, and an out-of-process differential harness compares observable outcomes.

The first implementation should be an explicit adapter seam, not an immediate
rewrite of every downstream theorem:

```lean
structure ExternalWasmSemantics where
  Program : Type
  Input : Type
  Outcome : Type
  run : Program → Input → Outcome
  -- theorem-level interface for the selected subset
  subset_agrees : ...
```

Revold's SMIR translation and circuit proofs should consume the adapter's
`Spec`/`Outcome` interface. During migration, the current evaluator may remain
as a reference adapter, but it must not silently be called the external model.

## Candidate assessment

Talos is written in Lean 4, exposes an interpreter-only package, and explicitly
states that its executable definitions are also the definitions used for
reasoning. It has the required explicit small-step outcomes, validation seam,
trap taxonomy, deterministic stepping theorems, and existing signed arithmetic
regressions. It is optimized for reasoning clarity rather than speed, which
fits Revold's security-over-throughput goal. Talos is AGPL-3.0 and work in
progress, so it is kept outside the Revold checkout and invoked only as an
oracle by `oracle/talos/check.sh`.

`Wasm.lean` was rejected as the oracle after its current engine exposed
`div_s`/`rem_s` as unchecked host integer operations and explicitly marked
bit-size/overflow checking as TODO. WasmLean remains a possible independent
cross-check but is GPL-3.0.

For a permissive-language end state, WasmCert-Rocq is a useful external oracle:
it is MIT for its main theories and has mature Wasm numeric, instantiation,
type-safety, and conformance work. It is not a direct Lean dependency because
porting Rocq definitions/proofs would itself be a substantial trust bridge.

WasmCert-Rocq and WasmCert-Isabelle are stronger independent reference models
for cross-checking and conformance, but importing their theorem artifacts into
Lean would require a separate proof/export bridge. They remain differential
oracles rather than direct L0 dependencies for this ADR.

## Static subset condition

Define a decidable `Revold.WasmSubset` predicate over the external AST. It must
reject before semantics any program using features not represented by Revold:

- floats, SIMD, reference values, globals, memory growth, bulk memory,
  exceptions, threads, tail calls, and unsupported locals;
- calls until the call-elimination seam is ready;
- memory instructions except the currently supported i32 little-endian shapes;
- any malformed or unvalidated control-flow/stack typing.

The predicate should be conservative: acceptance is required for the existing
regression programs, but rejecting a valid Wasm program is a compiler coverage
gap, not a soundness gap.

## Semantic compatibility obligation

The claim that “Wasm has the same semantics as Rust” is not itself a proof.
Rust's wrapping integer operations coincide with Wasm for the relevant unsigned
and bitwise operations, but signed division/remainder have trap and overflow
edge cases. The adapter must prove, for the selected subset, an explicit
numeric correspondence theorem against `Smir.evalBin`/Rust extraction. In
particular:

- `i32.div_s` and `i64.div_s`: zero divisor and `MIN / -1` trap;
- `i32.rem_s` and `i64.rem_s`: zero divisor traps, but `MIN rem -1 = 0`;
- unsigned division/remainder: zero divisor traps;
- shifts mask the count to the lane width;
- memory addresses and bounds use Wasm's 32-bit address semantics.

This is precisely where an external model earns its keep: Revold proves the
adapter theorem once rather than maintaining a parallel hand-written numeric
semantics.

## Migration plan

1. Pin Talos revision `33d92eb2ce0c90786dfc58ee9e590e3c74079024` and record its
   license/API compatibility.
2. Keep Talos outside Revold and run `oracle/talos/check.sh` against the pinned
   checkout and shared WAT fixtures.
3. Define the static subset predicate in Revold and a differential outcome
   format; do not import Talos modules into Revold's Lake workspace.
4. Compare arithmetic and trap outcomes first, including signed remainder.
5. Add memory/control fixtures and compare them at the same observable seam.
6. Use mismatches to repair Revold's own L0 semantics and proofs; Talos oracle
   agreement is evidence and regression protection, not a Lean theorem.
7. Keep the hand-written evaluator as the trusted formal model until a future
   decision replaces it with a separately licensed, directly integrated model.

## Alternatives rejected

- **Continue extending `Revold.Wasm`**: lowest immediate cost, but perpetuates
  the exact semantic drift and edge-case proof burden motivating this change.
- **Use WasmCert-Rocq directly**: excellent mature semantics and proofs, but a
  Rocq-to-Lean import would create a larger trust/translation problem than the
  current numeric issue.
- **Use WasmCert-Isabelle directly**: same cross-prover bridge problem.
- **Use a runtime (Wasmtime/Wasmer) as the model**: executable differential
  oracle only; not a Lean theorem source.

## Consequences

Positive: an independent, high-quality semantic oracle catches exactly the
numeric and trap drift that motivated this decision, while preserving Revold's
small trusted Lean core and avoiding an AGPL dependency. Negative: oracle
agreement is not a machine-checked proof inside Revold; the fixture harness
must be maintained, and Talos's AGPL license/work-in-progress API remain
relevant to anyone obtaining or running the oracle.
