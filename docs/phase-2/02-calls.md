# P2-2 Eliminate calls

## 1. Where this task sits

Phase 2 Prove call-free FMIR. Splice callees in dependency order and lower indirect calls to checked dispatch. Reject unresolved call graphs.
Starts after P2-1 Define call-free execution.

## 2. What the developer needs to know

**Read first**

- `PLAN.md` — which Phase 2 deliverable does this task support?
- `spec/smir.md` — what runtime observations must remain unchanged?
- `lean/Revold/Theorems/TargetFuel.lean` — how does a block visit charge fuel?

**Settled**

- Leave storage operations unlowered until Clean.
- Runtime traps and compiler refusals are distinct.

**Edges and seam**

- Compare against SMIR module functions; leave Clean out of this task.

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
| Two call sites target one callee | Independent frames share the same memory | SMIR module functions |
