# P1-2 Connect emitted blocks to source points

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence needs the actual lowering, not an assumed simulation.
- P1-2 Connect emitted blocks to source points links each emitted block to its stack and continuation.
- Starts after P1-1 Prove source resumption. The general theorem waits on it.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Smir/FromWasm.lean` — where does the compiler reserve and close blocks?
- `lean/Revold/Theorems/Linear.lean` — which exact stack invariants survive a linear step?
- `lean/Revold/Theorems/Cfg.lean` — what happens on a malformed branch condition?

**Settled**

- Preserve the existing accepted control fragment, including empty-parameter joins.
- Keep distinct SSA IDs for the two arms. Treat a closed arm as no fallthrough edge.

**Edges and seam**

- Tie proof evidence to `transFunc`. Do not replace the real lowering with a test-only model.

**Run**

- `cd lean && lake build`. Check public proof dependencies with `#print axioms`.

**Unknowns**

- A non-i32 condition currently traps. Prove that case or prove a validator rules it out.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. Write a regression for an else arm after a then arm that returns.
3. Track block-entry code, enclosing frames, and live IDs.
4. Prove block allocation, assembly lookup, and exact body agreement.
5. Prove edges establish successor correspondence and source replay.
6. Build, audit, and commit.

## 4. The test cases

| Case | Input | Expected | Seam |
|---|---|---|---|
| Closed then arm | false if; then pushes and returns | Else starts unchanged | transFunc |
| Matching IDs | branch back to loop | Header stack agrees | transFunc |
| Different IDs | two arms push distinct results | Refusal | transFunc |
| Bad condition | i64 on top | unreachable | execFunc |
