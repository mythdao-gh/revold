# P3-2 Constrain guarded transitions

## 1. Where this task sits

Phase 3 Prove Clean circuit lowering. Encode active arm selection and finished-state padding. Derive the row contract from arbitrary satisfying assignments.

## 2. What the developer needs to know

**Read first**

- `PLAN.md` — what is the end-to-end deliverable?
- `spec/fmir.md` — which observations must survive lowering?
- `lean/Revold/Fmir/Schedule.lean` — what does a valid row sequence establish?

**Settled**

- A satisfying assignment must imply the source result; honest witnesses alone are not enough.
- Keep the prior interpreter proofs unchanged. Phase 2 call elimination remains open.

**Edges and seam**

- Compare at the Clean circuit specification and the FMIR execution interface.

**Run**

- `cd lean && lake build --wfail && lake env lean Revold/Theorems/CompilerRegression.lean`.

**Unknowns**

- Every field encoding needs an explicit range or normalization argument.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. Add the regression at the stated interface.
3. Implement the lowering and check soundness and completeness.
4. Run the build and regressions, then commit.

## 4. The test cases

| Input | Expected | Seam |
|---|---|---|
| A trap in an untaken arm | Does not change the selected result | Circuit specification |
