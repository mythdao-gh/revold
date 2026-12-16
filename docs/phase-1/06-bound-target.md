# P1-6 Bound target execution

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence also needs forward preservation and fuel accounting.
- P1-6 Bound target execution: Separate semantics preservation from the validated fuel policy.
- Starts after the preceding proof task in this batch.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Smir/Run.lean` — where does the target charge fuel?
- `spec/smir.md` — what is the current loop-bound contract?
- `lean/Revold/Theorems/CompilerSites.lean` — which emitted edges can be certified?

**Settled**

- A declared trip bound is not evidence that the loop obeys it.

**Edges and seam**

- Work against the actual Wasm and SMIR evaluators.

**Run**

- `cd lean && lake build && lake env lean Revold/Theorems/CompilerRegression.lean`.

**Unknowns**

- Nested loops require visit counts; summing local bounds is insufficient.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. State the claim against the current evaluator.
3. Prove a bound from justified visit counts and record remaining validation obligations.
4. Run the build, regressions, and axiom audit.
5. Update the proof tracker and commit.

## 4. The test cases

| Input | Expected | Seam |
|---|---|---|
| two nested loops | Charge for all visits | Compiler and interpreters |
