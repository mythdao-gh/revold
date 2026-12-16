# P1-4 Count source resumptions

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence also needs forward preservation and fuel accounting.
- P1-4 Count source resumptions: Prove a finite rank for a finished source run.
- Starts after the preceding proof task in this batch.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Theorems/WasmControl.lean` — how does a residual program resume?
- `lean/Revold/Wasm/Exec.lean` — how are body and continuation fuel related?
- `lean/Revold/Theorems/ControlCfg.lean` — which transitions enter a new target block?

**Settled**

- Do not change either interpreter. Count continuations in the proof.

**Edges and seam**

- Work against the actual Wasm and SMIR evaluators.

**Run**

- `cd lean && lake build && lake env lean Revold/Theorems/CompilerRegression.lean`.

**Unknowns**

- A loop restart must decrease the rank even when it revisits a block.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. State the claim against the current evaluator.
3. Define a rank and prove it decreases across each source transition.
4. Run the build, regressions, and axiom audit.
5. Update the proof tracker and commit.

## 4. The test cases

| Input | Expected | Seam |
|---|---|---|
| block/loop entry | Split one budget into body and continuation | Compiler and interpreters |
