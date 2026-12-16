# P1-1 Prove source resumption

## 1. Where this task sits

- Phase 1 Prove Wasm→SMIR equivalence starts with exact source outcomes.
- P1-1 Prove source resumption models what happens after entering or leaving a label.
- Starts after the linear proof. The CFG correspondence waits on it.

## 2. What the developer needs to know

**Read first**

- `lean/Revold/Wasm/Exec.lean` — what consumes source fuel?
- `lean/Revold/Theorems/WasmControl.lean` — which outcomes persist at greater fuel?
- `lean/Revold/Theorems/Reachability.lean` — what does a backward edge need to prove?

**Settled**

- The project proves correspondence to `Wasm.evalSeq`, not to a new unrelated evaluator.
- Exact return values and trap kinds matter. Timeout is not a function exit.

**Edges and seam**

- Add source continuations around `evalSeq`. Leave SMIR execution unchanged.

**Run**

- `cd lean && lake build`. Check public proof dependencies with `#print axioms`.

**Unknowns**

- A loop branch resumes the original loop, not the residual body. Prove this case separately.

## 3. The workflow

1. Read part 2 and restate the task in one line.
2. State loop and exit-frame cases against `evalSeq`.
3. Define resumption over explicit frames.
4. Prove replay for each source transition.
5. Run the full Lean build and audit theorem dependencies.
6. Commit.

## 4. The test cases

| Case | Input | Expected | Seam |
|---|---|---|---|
| Empty block | block {}; const 9 | Return [9] | evalSeq |
| Nonlocal branch | br 1 in two blocks | Skip both suffixes as specified | evalSeq |
| Loop backedge | br 0 inside loop | Restart original loop | evalSeq |
| Trap | divide by zero under a label | divByZero | evalSeq |
