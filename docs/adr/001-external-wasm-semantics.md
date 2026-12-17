# ADR 001: Use an external Lean Wasm semantics as the L0 adapter

- Status: proposed
- Date: 2026-12-17

## Decision

Revold should stop extending its hand-written `Revold.Wasm` evaluator as the
long-term semantic authority. The intended L0 interface is an adapter over an
external, independently maintained Lean WebAssembly semantics. The preferred
candidate is [Wasm.lean](https://github.com/argumentcomputer/Wasm.lean) (MIT),
with [WasmLean](https://github.com/T-Brick/lean-wasm) (GPL-3.0) and [Talos](https://github.com/cajal-technologies/talos) (AGPL-3.0, work in progress) as alternatives. A static Revold subset predicate selects the supported instructions.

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

`Wasm.lean` is the first candidate for an integration spike because it is
MIT-licensed, implemented in Lean 4, and supplies a Wasm runtime plus WAST/
binary tooling. Its public README describes it as a Wasm implementation rather
than a complete mechanization, so the spike must verify that the required
numeric and trap definitions are exposed and sufficiently theorem-friendly.

WasmLean is a more specification-shaped alternative: its repository is
organized like the official Wasm specification, with syntax, validation,
dynamics, binary, and text modules. It is GPL-3.0, which may be incompatible
with Revold distribution and therefore needs legal review before reuse.

Talos is written in Lean 4, exposes an interpreter-only package, and explicitly
states that its executable definitions are also the definitions used for
reasoning. It is optimized for reasoning clarity rather than speed, which fits
Revold's security-over-throughput goal. Its README documents instruction-level
proofs, a WP layer, a Wasm test-suite runner, and an interpreter dependency
seam. It is currently AGPL-3.0 and work in progress, so license and API review
are release blockers.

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

1. Pin a Talos revision and record license/API compatibility.
2. Add a small `Revold/Wasm/External` adapter package or sibling checkout.
3. Define the static subset predicate and a translation from the external AST
   into the existing Revold AST/SMIR input shape.
4. Prove arithmetic and trap correspondence first, including signed remainder.
5. Replace the L0 premise in one downstream theorem (the straight-line numeric
   fragment), keeping the current evaluator as a differential reference.
6. Migrate memory and control-flow theorems in separate commits.
7. Remove or demote the hand-written evaluator only after all downstream seams
   use the external adapter and the Wasm conformance regressions pass.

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

Positive: a deeper L0 module with a small stable interface, independent semantic
maintenance, and a natural place for static feature rejection. Negative: the
adapter and compatibility proofs are a real detour; Talos's AGPL license and
work-in-progress API must be resolved before vendoring or linking it into a
distributable Revold artifact. Until then this ADR is proposed, not a completed
implementation.
