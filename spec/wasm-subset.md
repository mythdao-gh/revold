# SPEC — L0: WebAssembly (revold scope)

*Status: v0.1 draft (Phase 0). This file is the contract everything downstream
trusts. Changes require an ADR in `docs/adr/`.*

## Scope

revold's trusted L0 semantics covers **the WebAssembly core spec minus floating
point and SIMD**. Everything else is in scope, including:

- integer value types `i32`, `i64`; reference types `funcref`, `externref`
- locals, blocks, loops, `br`, `br_if`, `br_table`, `return`, `unreachable`
- direct calls and **`call_indirect`** (tables, type checks, trap semantics)
- linear memory (32-bit addresses), `memory.grow`, data segments
- globals, element segments, start function
- traps: division by zero, integer overflow, invalid conversion, out-of-bounds
  memory access, indirect call type mismatch, undefined element, stack overflow

## Explicitly out of scope (rejected at decode, before semantics)

- floating point: `f32`, `f64` and all float opcodes
- SIMD: the `simd128` proposal and `v128`
- extended const expressions, threads, exceptions (post-MVP proposals) — revisit
  via ADR only

## Semantics shape (L0 formalization, Lean)

- A small-step or big-step relation over a module store `(funcs, tables, mems,
  globals)` and a configuration `(frame stack, instruction sequence, value stack)`.
- Trap is an explicit outcome, not an exception: `Step : Config → Out` with
  `Out ::= Step Config | Trap | Halt`.
- `call_indirect` resolves through the table; a type mismatch or undefined
  element is a trap — the verifier-facing property (`Spec_circuit` implies the
  honest execution never traps) is derived downstream, not assumed here.
- Memory is byte-addressed with little-endian load/store; bounds are part of
  the store (see PLAN.md §6.4: the volar storage model survives unchanged
  through SMIR/FMIR; interpretation happens at L3).

### Implemented call semantics

`Wasm.evalSeq` resolves `call_indirect` in `ModuleInst.tables` and checks the
callee signature against the expected type. A missing table entry and a
signature mismatch produce distinct traps. Calls bind arguments in fresh
callee locals and preserve memory changes on return. SMIR lowering still
refuses calls.

### Initial store for the current AST

`Module.instantiate` constructs the store from declared functions, types,
and global values. It allocates null function-table slots and zero-filled
linear memory. Active element and data segments overwrite slots and bytes
in section order. The AST stores evaluated 32-bit offsets. Invalid limits
or indices, out-of-bounds segments, and passive segments return `none`.

This does not evaluate constant expressions, run a start function, or
validate function bodies. Declared non-parameter locals remain unimplemented.

## Non-goals at this layer

- Binary decode robustness: waffle (untrusted path) decodes; differential
  testing against wabt/wasm-tools validates our parser's acceptance boundary.
- Performance of the interpreter: L0 is a *specification*, executed only inside
  proofs and tests.

## Verification contract

The end-to-end theorem chain starts here:

```
Spec_wasm (L0 semantics)  ⇒  Spec_smir (L1)  ⇒  Spec_fmir (L2)  ⇒  Spec_circuit (L3)
```

`Spec_wasm prog input output` asserts: executing `prog` on `input` either traps
(excluded by assumptions) or produces `output`. Every downstream preservation
theorem composes against this definition; nothing downstream may weaken it.
