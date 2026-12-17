# P2-3 Prove bounded control lowering

## 1. Where this task sits

Phase 2 Prove call-free FMIR. Use checked loop bounds to prove bounded execution. Unroll concrete loops and keep symbolic loops as guarded state transitions.
Starts after P2-2 Eliminate calls.

## 2. What the developer needs to know

**Read first**

- `PLAN.md` — which Phase 2 deliverable does this task support?
- `spec/smir.md` — what runtime observations must remain unchanged?
- `lean/Revold/Theorems/TargetFuel.lean` — how does a block visit charge fuel?

**Settled**

- Leave storage operations unlowered until Clean.
- Runtime traps and compiler refusals are distinct.

**Edges and seam**

- Compare against FMIR transitions; leave Clean out of this task.

**Run**

- `cd lean && lake build --wfail && lake env lean Revold/Theorems/CompilerRegression.lean`.

**Unknowns**

- A loop annotation alone does not justify bounded execution.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. Add the regression case at the seam.
3. Implement the transformation and prove preservation in both directions.
4. Run the build and regressions, then commit.

## 4. The test cases

| Input | Expected | Seam |
|---|---|---|
| Nested loops and a trapped arm | Preserve every visit and ignore the untaken arm | FMIR transitions |
