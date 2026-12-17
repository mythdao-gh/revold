# P2-1 Define call-free execution

## 1. Where this task sits

Phase 2 Prove call-free FMIR. Represent one guarded dispatch step per clock tick, with typed edge binding and storage operations unchanged.
Starts with the checked call-free SMIR results. It does not close Phase 1.

## 2. What the developer needs to know

**Read first**

- `PLAN.md` — which Phase 2 deliverable does this task support?
- `spec/smir.md` — what runtime observations must remain unchanged?
- `lean/Revold/Theorems/TargetFuel.lean` — how does a block visit charge fuel?

**Settled**

- Leave storage operations unlowered until Clean.
- Runtime traps and compiler refusals are distinct.

**Edges and seam**

- Compare against SMIR block execution; leave Clean out of this task.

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
| A branch with a trapping untaken arm | Return from the selected arm without trapping | SMIR block execution |
