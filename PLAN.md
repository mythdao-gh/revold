# Revold: A Formally-Verified Compiler from WebAssembly to zk Circuits

*Status: draft for review — nothing here is committed to yet. Comment freely.*

## 1. Goal

Build a compiler pipeline:

```
WebAssembly  →  Shared Module IR  →  Flattened Module IR  →  Clean circuit  →  backend (AIR / R1CS)
```

where **every transformation is proven in Lean to preserve semantics**, specifically
preserving **soundness** (the circuit's constraints hold iff the source program's
execution satisfies its spec) and **completeness** (an honest witness always
satisfies them). The result: anything circuit-dependent can be compiled from WASM
to a circuit with a machine-checked guarantee, instead of trusting hand-written
circom/halo2 code or an unaudited zkVM.

Deliberate trade-off: **we do not need to match volar's performance.** We need to
match its *semantics* while being provably secure. Speed is a nice-to-have;
the guarantee is the product.

## 2. What the source projects give us (research findings)

### 2.1 Clean (`Verified-zkEVM/clean`) — the verified circuit layer

Clean is an embedded Lean DSL for zk circuits targeting AIR, PLONK, and R1CS,
developed by zkSecurity under the Verified-zkEVM grant. Directly relevant assets:

- **`FormalCircuit`** (`Clean/Circuit/Formal.lean`): the exact contract we want to
  preserve end-to-end. A circuit is a Lean function `main : Var Input F → Circuit F (Var Output F)`
  bundled with `Assumptions`, `Spec`, and machine-checked **`soundness`** and
  **`completeness`** fields. Composition (`SubCircuit`) propagates both. This is
  our terminal IR's semantics, already formalized.
- **`Clean.Air` flat ensemble layer**: `Flat.Component` (one-row AIR components),
  `Flat.Ensemble`, channel-based communication with a proven channel-balance
  theory (`Balance.lean`, `OrderedChannel.lean`, `Vm.lean`). This gives us a
  modern lookup/channel arithmetization with ensemble-level soundness already
  proven — the right target shape for compiled programs (memory = preallocated
  table with a read/write channel, ALU ops = chips, etc.).
- **Verified optimizations, precedent**: `Clean/Backends/Circom/Optimize.lean`
  implements circom-style `--O0/O1/O2` constraint optimization and wire compaction,
  **proved equisatisfiable** in Lean. So "optimization passes with preservation
  proofs" is established practice in this codebase, not a research question.
- **Witness IR** (`Clean/Circuit/WitnessIR.lean`): compilation of witness
  generation to a fast IR — answers the "who runs the witness generator" question.
- **VM precedents**: `FemtoCairo` (a full minimal ISA with AIR verification),
  `FibonacciVm`, `OpcodeVm` (demand-driven components sharing a state channel).
- **Backends**: Plonky3 (constraint-evaluation Rust codegen in progress) and
  Circom/R1CS (with verified R1CS soundness + optimization).

Gaps we fill: Clean has no compiler *from a general-purpose language* into its
circuits. WASM→Clean-circuit with preservation proofs is exactly the missing piece.

### 2.2 volar / volar-ir / cirrus (`portal-co`) — the predecessor design

volar is a Rust toolchain for program-related cryptography (VOLE-in-the-head ZK,
garbled circuits, MPC). **These are the author's own projects; revold is their
sequel.** They are treated as a design reference and differential oracle — and,
per the sequel rule: *where revold's approach proves better and the proof exists,
it supersedes, and proven improvements feed back upstream.* Their compiler stack
is the best available blueprint for "general code → circuit":

- **waffle-** (WAFFLE fork): WASM → SSA IR → WASM, `#![forbid(unsafe_code)]`,
  supports Wasm MVP + multivalue + SIMD + reference types. Proven-in-practice
  WASM frontend.
- **volar-ir**: two IRs — **Volar IR** (SSA, field-aware: polynomial statements,
  rotations, merges, storage reads/writes) and **Boolar** (boolean AND/XOR/NOT
  circuits). Both carry `is_circuit()` predicates — i.e. volar has already drawn
  the module-IR / flattened-circuit-IR line we need.
- **volar-compiler**: parses the *total-Rust subset* of volar-spec via `syn` into
  an `IrModule`; bounded loops only; specialized array ops (`map/zip/fold/generate`).
- **cirrus**: the "compile to everywhere" engine. Its documented ingest path is
  literally our target pipeline, in Rust:

  ```
  WASM → VAFFLE (volar-ir/waffle) → Volar IR → movfuscate or unroll
       → Boolar → serialize/fuse → Cirrus execute
  ```

  Key documented techniques: data-dependent CFG becomes a self-loop or both-arm
  execution with muxes (symbolic branches); concrete control flow is unrolled;
  linear memory stays a 32-bit-addressed bank (2^n cells) unless using native
  VOLE storage; call boundaries are observable and replaceable.
- Maturity: early-stage, "Unpinned / very unstable" by the project's own
  admission, no formal guarantees — which is precisely the gap we fill.

### 2.3 Hax (`pereq-dev/hax`) — the Rust↔Lean bridge

Hax translates a large subset of Rust into Lean (via Charon + Aeneas), F*, and
Rocq. The Lean backend is actively developed. Crucial properties for us:

- It handles the **total, functional Rust subset** — exactly what compiler passes
  (parsers, optimizers, lowerings) are written in. `&mut` aliasing restrictions
  are a feature for us: they force the style our proofs want.
- It gives us **`cargo hax into lean`** over the *actual* Rust implementation.
  The plan of record in the Hax ecosystem (hacspec-style): extract the
  implementation, prove it equivalent to a specification in the proof assistant.

### 2.4 How the three fit together

The architecture is a three-partite split:

| Layer | Language | Trusted? | Role |
|---|---|---|---|
| IR definitions, semantics, all transformation proofs | Lean + Clean | **TCB** (Lean kernel + proof scripts) | The specification |
| Production compiler passes (parse, inline, movfuscate, lower, optimize) | Rust | Untrusted, **checked** | The fast implementation |
| volar/cirrus/waffle | Rust | Untrusted, **oracle only** | Reference behavior + differential testing |

## 3. Target architecture

### 3.1 The IR ladder (all defined in Lean)

**L0 — WebAssembly (scoped: everything except floats and SIMD).** A Lean
formalization of the WASM core spec minus floating point and SIMD: all integer
types and ops, locals, blocks/loops/br/br_if, direct calls, **`call_indirect`
stays in** (tables, type checks, and trap semantics are part of the trusted
semantic definition), and linear memory with concrete-or-symbolic addressing.
This is *our* trusted semantic definition; w2c2/waffle handle binary decoding
robustness in the untrusted path.

**L1 — Shared Module IR (SMIR).** The "shared module type": a typed SSA module
IR in Lean, modeled on Volar IR's shape (blocks with parameters, not phis — same
as WAFFLE and Cranelift). Contains: functions with typed signatures, calls,
memories/globals as first-class storage ops, bounded loops, and the specialized
array operations (`map/zip/fold/generate`) that make total loops easy to reason
about. Function calls are *symbolic* here — still a real module.

**L2 — Flattened Module IR (FMIR).** No function calls (all inlined, indirect
calls resolved to muxed dispatch over the table). Control flow: (a) concrete
loops fully unrolled; (b) **symbolic branches compiled to guarded mux diamonds
that feed a self-loop over muxed state** — the volar/cirrus technique of looping
a MUXed circuit, so per-iteration cost stays bounded by state width instead of
exploding with branch count; (c) `call_indirect` with a symbolic index becomes a
mux over type-matching table entries. **Storage keeps the volar model
unchanged**: 32-bit pointers, storage ops, banks — memory is *not* lowered here.
This is the "no function calls" layer the goal asks for; it corresponds
semantically to volar's movfuscated Volar IR.

**L3 — Clean circuit.** FMIR lowers to a `Clean.Circuit` program /
`Flat.Component` ensemble: field expressions, witness cells, byte/limb lookups
(Clean's `ByteLookup`, `Addition32`, bit gadgets). **This is where storage is
finally interpreted**: memory banks become a preallocated memory component on a
read/write channel, with bank sizing (dense 2^n cells vs. page-table mode)
chosen per module from SMIR-level static address-range analysis. The muxed
self-loops of L2 become VM components whose soundness is covered by the
already-proven `Clean.Air.Vm` channel theory — the loop circuit's per-iteration
state is a channel message. Output type: a `FormalCircuit` whose `Spec` is
*derived*, by theorem, from the WASM semantics of L0.

**L4 — Backends (existing Clean).** Plonky3 AIR and Circom R1CS, with Clean's
already-verified optimization passes. Nothing new to prove here — we inherit.

### 3.2 The theorem shape at every edge

Each transformation is a Lean function together with a preservation theorem:

```
def lower_X_to_Y : X → Y

theorem lower_X_to_Y_preserves :
  ∀ (p : X) (inp out), Spec_X p inp out → Spec_Y (lower_X_to_Y p) inp out   -- soundness direction
∀ (p : X) inp, Assumptions_Y (lower_X_to_Y p) inp → ∃ out, Spec_X p inp out -- completeness direction
```

In practice, per Clean's existing patterns, the pair of directions factors into
Clean's `Soundness`/`Completeness` obligations, and the composite end-to-end
theorem composes them:

```
theorem wasm_to_circuit_spec :
  Spec_wasm prog input output → Spec_circuit (compile prog) input output   -- and converse
```

with the converse direction giving the actual security property (verifier only
accepts real executions). Because Lean is total and functional, every pass is a
pure function over inductive IRs — no Hoare-logic machinery needed, just
induction over the IR structure. This is the "easily done because Lean is
functional" point in the goal statement, and it holds: the hard work is per-pass
inductive reasoning, not semantic framework-building.

### 3.3 Where optimizations live, and how they stay safe

Optimizations are added **at each layer as pure IR-to-IR functions with
preserve-theorems**:

- **SMIR level**: constant folding, dead code elimination, common subexpression
  elimination, loop-invariant hoisting — classic SSA passes, each proven by
  induction on evaluation.
- **FMIR level**: mux tree simplification, redundant-guard elimination,
  memory-cell coalescing.
- **Circuit level**: reuse Clean's verified `Optimize.lean` (R1CS
  equisatisfiability) and `Simplify.lean` machinery as-is.

Because every pass carries its preservation proof, adding optimization *N* never
weakens the end-to-end theorem — the composite theorem is re-derived by
composition, mechanically, on every build (`lake build` is the proof CI).

### 3.4 The Rust execution path (Hax)

Two distinct Rust artifacts need verification, both extracted with Hax:

1. **The compiler passes themselves** (`revold-compiler` in Rust): parser (WASM
   binary decode), SSA construction, inliner, movfuscator, circuit emitter.
   These are written in the total-Rust subset; `cargo hax into lean` produces
   Lean definitions; we prove `Hax_extracted_pass ≡ trusted_lean_pass` for each.
   This is a *smart-constructor* discipline: the Lean pass is the definition of
   correctness; the Rust one is proven to compute it.

2. **The witness generator runtime**: the compiled circuit must come with a
   working witness generator (Clean's `WitnessIR` already targets fast
   generation code). Completeness is only useful if the prover can actually
   produce witnesses; the generator is also extracted and proven to satisfy the
   circuit's `Completeness` obligation.

Untrusted and unchecked by design: the WASM parser's *grammar* (we validate by
differential testing against waffle), the backends' proving systems (Clean's
existing statements), and anything in volar/cirrus we read but don't reuse.

### 3.5 Relationship to volar/cirrus (sequel status)

Both are the author's projects; revold is the sequel, not a fork. The working
relationship:

- **Design reference + differential oracle** at every stage boundary (random
  programs, check `revold_pipeline(p) ≡ volar_pipeline(p)` on concrete inputs).
- **Supersession rule**: wherever revold's formally-verified approach is better
  *and the proof exists*, it wins — including replacing volar techniques (e.g. a
  Lean-proven flattening strategy replacing movfuscation heuristics).
- **Upstream feedback**: proofs and techniques that strengthen volar/cirrus
  (e.g. verified versions of their passes) are contributed back; the sequel
  should raise the predecessor's floor, not just diverge from it.
- **Potentially, a companion deployment**: prove with revold, or accept volar's
  risk profile when VOLE-proof speed matters.

### 3.6 Design principles — explicit lessons from volar/cirrus

The predecessor projects' struggles (experimental status aside) were social and
structural, and they shaped correctness as much as engineering. These are
binding constraints on revold:

1. **Plain terminology, no puns.** Volar's pun density (WAFFLE, VAFFLE, Boolar,
   weaving, movfuscation) distracts agents and humans and, per the author's own
   observation, has leaked into correctness/soundness reasoning. Revold uses
   boring, standard compiler vocabulary: SSA, block parameters, inlining,
   muxing, lowering. Names must be agent-legible.
2. **Single-track design.** One pipeline, one path per layer. No sibling
   experimental routes bolted on later (the LLVM ingest, WARP, and multi-backend
   additions are exactly what confused both agents and the author in volar). New
   capability = replacing a stage behind the same interface, never a fork of the
   pipeline.
3. **The IR ladder is fixed upfront and small.** Four IRs (L0–L3), each with a
   SPEC.md, designed together — no retroactive splits like `volar-ir`'s, which
   still require every change to keep the rest of the workspace in mind.
4. **Lean-first, one source of truth.** IRs, semantics, and passes are *defined*
   in Lean; Rust mirrors are extracted (Hax) and proven equivalent. This avoids
   volar's compounding stack: complicated Rust subset + multiple IRs + lowerable
   spec + in-progress Lean support, each layer fighting the others.
5. **Minimal Rust subset.** One total-Rust ruleset, stricter than volar's: no
   `impl Trait`/existentials, no lifetimes-as-IR-concepts in v1. Extraction
   friction is accepted (see §6.5) — it forces simplification.
6. **Ecosystem compatibility by default.** Standard Rust tooling and crate
   naming, standard WASM tooling (wabt/wasm-tools as validation fixtures),
   Mathlib/Lean conventions, published versions that follow normal SemVer — the
   opposite of volar's bespoke-everything interop story.

## 4. Build plan

### Phase 0 — Foundations (week 1–2)
- Decide repo layout (below), pin Clean as a dependency (`require Clean from git ... @ "v4.x.y"`), pin Hax version.
- Stand up `lake build` CI + `cargo hax` smoke test on a toy total-Rust crate.
- Write `SPEC.md` for the WASM subset (the contract everything downstream trusts).

### Phase 1 — L0/L1: WASM semantics + Shared Module IR (weeks 2–6)
- Lean: WASM core-subset semantics (small-step or big-step over a module store).
- Lean: SMIR definition + evaluator + `Spec` predicate.
- Lean: WASM→SMIR translation + preservation theorem. *Deliverable: proven
  equivalence for straight-line and bounded-loop WASM.*
- Rust: `waffle`-based WASM decoder producing the same SMIR (via a serialization
  format), Hax-extracted and proven equivalent.

### Phase 2 — L2: Flattening (weeks 6–12)
- Lean: FMIR definition; inlining (call graph → topological splice); symbolic
  control flow → guarded mux diamonds feeding a muxed self-loop (volar-style
  looped circuit); concrete-loop unrolling; `call_indirect` → muxed dispatch.
- Lean: preservation theorems per pass, then composed FMIR-equivalence.
- Rust: same passes for real; differential tests vs. Lean reference on random modules.
- *Deliverable: WASM → call-free FMIR, proven.*

### Phase 3 — L3: Circuit lowering (weeks 12–20)
- Lean: FMIR → `Clean.Circuit` lowering; storage cells → preallocated memory
  component; arithmetic → field ops with byte/limb decomposition via Clean
  gadgets; derive `FormalCircuit` with `Spec` = WASM semantics by theorem.
- Ensemble-level wiring via `Clean.Air` (channels, demand-driven witness
  generation) when needed.
- Rust: circuit emitter + witness generator, Hax-equivalent to the Lean ones.
- *Deliverable: WASM program → sound+complete `FormalCircuit`, end-to-end theorem.*

### Phase 4 — Optimizations (weeks 20+)
- SMIR passes first (cheap to prove), then FMIR, then adopt/extend Clean's
  circuit-level `Optimize`. Each lands with its preservation proof and the
  composite theorem re-verified in CI.

### Phase 5 — Hardening & ecosystem
- Differential fuzzing vs volar/cirrus at every stage boundary.
- Benchmark against volar (document, don't chase).
- Example applications: a real hash (SHA-256/Keccak via Clean's existing gadgets
  called from compiled WASM), then a signature verification flow.

## 5. Repository layout (proposal)

```
revold/
  spec/            # SPEC.md per layer: L0 wasm subset, SMIR, FMIR, circuit contract
  lean/            # the verified core (single Lake workspace)
    Revold/Wasm/       # L0 semantics
    Revold/Smir/       # L1 + translations + passes
    Revold/Fmir/       # L2 + translations + passes
    Revold/Circuit/    # L3 lowering into Clean
    Revold/Theorems/   # composite end-to-end statements
  rust/
    revold-compiler/   # production passes (total-Rust subset, hax-clean)
    revold-witness/    # witness generator
    differential/      # volar/cirrus oracle harnesses
  hax/             # extraction configs + per-pass equivalence proof glue
  docs/            # this plan, ADRs, proof-status tracker
```

Note on compartmentalization: `lean/Revold/Smir` etc. are designed as
breakaway compartments — each layer depends only on its own package + declared
deps (Mathlib/Clean), so any layer can be split into its own repo or replaced by
a diverse reimplementation that meets the same SPEC.md.

## 6. Risks & open questions (please comment)

1. **WASM surface area.** Scope is fixed: everything except floats and SIMD,
   with `call_indirect` (tables, type checks, traps) inside the trusted L0
   formalization. That is a large but enumerable formalization; freeze it in
   SPEC.md and add features only via ADR.
2. **Hax extraction friction.** Aeneas-based Lean extraction of loops/passes
   produces functional-style output that can be awkward. Accepted as a
   constraint, per decision: extraction failures force simplification rather
   than workarounds — and the Lean-first discipline (§3.6.4) means Rust mirrors
   are never hand-maintained parallel sources of truth. A syn-based parser is
   the fallback, at the cost of a parser we'd then need to trust/verify.
3. **Symbolic branching blowup.** Mitigated the volar way (per decision):
   symbolic control flow collapses into a self-loop over muxed state — looping
   the MUXed circuit — so cost scales with state width × iterations, not with
   branch count. Remaining risk is state-width growth across merges; guarded by
   FMIR-layer guard/state simplification passes, each with a preservation proof.
4. **Memory model.** Per decision: SMIR/FMIR keep the volar storage model
   unchanged (32-bit pointers, banks, storage ops); interpretation happens only
   at the L3 lowering, where banks become a preallocated Clean memory component
   on a read/write channel. Bank sizing (dense 2^n vs. page-table mode) becomes
   a per-module parameter chosen from SMIR-level static address-range analysis —
   a provable lowering choice, not part of the TCB, and the pointer-width/
   storage-cost trade-offs volar documents simply move to this one boundary.
5. **Completeness under optimization.** Soundness-preserving optimizations can
   still break completeness (e.g. an optimization whose derived witness is hard
   to compute). Discipline: every optimization must ship both directions of the
   preservation theorem *and* an updated witness derivation — Clean's
   `FormalCircuit` shape enforces this by construction.
6. **Lean/Clean version churn.** Clean releases per toolchain version; pin and
   bump deliberately.
7. **Effort realism.** Phases 1–3 are the honest core (≈5 months of focused
   work by one strong agent/team, per comparable projects like CirC, zkLLVM,
   and Clean's own FemtoCairo); everything before Phase 4 is prerequisite
   infrastructure, and Phase 4 optimizations are open-ended.

## 7. Summary of what's genuinely new here

- A WASM→circuit pipeline where **each edge is a Lean theorem**, not a test suite.
- Reuse of Clean's existing `FormalCircuit` soundness/completeness contract and
  its verified backends — we build the verified *front half* of a compiler that
  Clean's ecosystem already proved the *back half* of.
- Hax as the trust bridge: production Rust stays fast, but every pass is proven
  to implement its Lean specification (hacspec discipline applied to a compiler).
- A Lean-first, single-track design that fixes the structural problems of the
  predecessor projects (terminology, IR sprawl, one-source-of-truth, ecosystem
  compatibility) by construction rather than by discipline.
- The predecessor projects (volar/cirrus, same author) demoted from trusted
  dependency to design reference + differential oracle — with a supersession
  rule: proven-better revold techniques replace volar ones, and feed back
  upstream.

## Appendix A — Key primary sources consulted

- `Verified-zkEVM/clean`: `Clean/Circuit/Formal.lean` (`FormalCircuit`, `Soundness`,
  `Completeness`), `Clean/Air/README.md` (flat ensembles, channel balance, demand
  generation), `Clean/Backends/Circom/Optimize.lean` (verified equisatisfiable
  optimization), `Clean/Examples/FemtoCairo` (ISA-in-Clean precedent),
  `Clean/Circuit/WitnessIR.lean` (witness-generation IR).
- `portal-co/volar`: README (two-IR architecture, total-Rust subset, compiler
  design), `crates/compiler/volar-compiler/docs/IR_DOCUMENTATION.md` (totality,
  bounded loops, specialized array ops), `PROGRESS.md` (engineering discipline).
- `portal-co/cirrus`: README + `crates/ert/frontend-choice.md` (WASM → VAFFLE →
  Volar IR → movfuscate → Boolar → execute pipeline; both-arm/mux symbolic
  branching; memory-bank tradeoffs).
- `pereq-dev/hax`: README (Lean backend via Charon+Aeneas, total-Rust subset,
  hacspec-style usage).
