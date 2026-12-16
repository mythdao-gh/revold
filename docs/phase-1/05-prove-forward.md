# P1-5 Prove forward preservation

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence also needs forward preservation and fuel accounting.
- P1-5 Prove forward preservation: Use the rank to construct an actual SMIR execution.
- Starts after the preceding proof task in this batch.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Theorems/ControlCfg.lean` — how does a certified body align the two states?
- `lean/Revold/Theorems/CompilerSites.lean` — how does successful translation supply a certificate?
- `lean/Revold/Theorems/WasmControl.lean` — how does a finished run provide a rank?

**Settled**

- Prove existence of target fuel first. Do not assume the declared loop bounds are valid.

**Edges and seam**

- Work against the actual Wasm and SMIR evaluators.

**Run**

- `cd lean && lake build && lake env lean Revold/Theorems/CompilerRegression.lean`.

**Unknowns**

- Revisiting a CFG block must not invalidate the induction.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. State the claim against the current evaluator.
3. Compose source rank, exact body agreement, and target dispatch.
4. Run the build, regressions, and axiom audit.
5. Update the proof tracker and commit.

## 4. The test cases

| Input | Expected | Seam |
|---|---|---|
| taken loop backedge | Return at some target fuel | Compiler and interpreters |
