# P1-3 Prove compiler completeness

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence needs a general backward theorem.
- P1-3 Prove compiler completeness composes the emitter proof with target execution.
- Starts after P1-2 Connect emitted blocks to source points. Forward preservation is separate.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Theorems/Reachability.lean` — how does target fuel justify the induction?
- `lean/Revold/Theorems/Func.lean` — how is the actual entry environment built?
- `docs/proof-status.md` — which claims already hold and under what premises?

**Settled**

- The theorem starts from a successful `transFunc` and a non-timeout `execFunc` result.
- No caller-supplied simulation or Wasm execution witness is allowed.

**Edges and seam**

- Expose the general theorem against the executable `transFunc` and `Wasm.evalSeq` interfaces.

**Run**

- `cd lean && lake build`. Audit the general theorem with `#print axioms`.

**Unknowns**

- Translation refusal does not confer compiler support. List refused features in the tracker.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. Prove the entry correspondence from compiler initialization.
3. Compose replay obligations by induction on target execution fuel.
4. Instantiate the theorem on a returning conditional and a loop with a taken backedge.
5. Audit dependencies and update the proof tracker.
6. Commit.

## 4. The test cases

| Case | Input | Expected | Seam |
|---|---|---|---|
| Return | accepted conditional | Exact source return | execFunc |
| Backedge | accepted loop then exit | Same result after restart | execFunc |
| Trap | divide by zero in a taken arm | Exact source divByZero | execFunc |
