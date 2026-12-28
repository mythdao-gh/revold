# FMIR — Flattened Module IR

The current Lean implementation represents one call-free dispatcher per
function. Each tick enters one arm, runs its body, and dispatches its transfer.

## Program and state

A program contains an entry arm index, a slot count, and an array of arms.
Each arm contains typed parameter destinations, SMIR instructions, and a
transfer. The machine state is the current arm index, value slots, and memory.
Slot initialization matches [SMIR](smir.md): zero-fill with i32 zero, then
copy argument values into the initial slots.

## Tick

Only the indexed arm executes. A missing arm or invalid branch selector traps.
A conditional requires an i32 selector: nonzero selects the first edge. A
switch uses the unsigned selector as an index and takes the default when it
is out of range. An edge binds arguments to destination slots in parallel,
using the same checks as SMIR. Return and trap stop execution immediately.
Zero remaining ticks produces timeout, distinct from a trap.

FMIR does not allocate circuit memory or translate storage operations into
constraints. The current implementation shares SMIR instruction and storage
semantics rather than defining a second interpreter for those operations.

## Lowering contract

A successful `Fmir.FromSmir.lower` preserves block indices, parameter slots,
and instruction bodies. It refuses all call terminators, even unreachable
ones. `Flatten.lower_exec` proves exact execution equality with SMIR at two
fuel units per FMIR tick, including timeout, trap kind, and returned values
with final memory. The theorem does not justify a termination bound.

For an accepted acyclic Wasm function, `AcyclicPipeline.compile` returns a
dispatcher and a checked tick budget. `AcyclicPipeline.compile_equiv` proves
both directions of interpreter equivalence at that budget, using initialized
memory from the same Wasm module. This is not a WebAssembly conformance
claim or a proof about circuit constraints.

For cyclic functions, `BoundedPipeline.lower_equiv` instead requires a Lean
certificate: an invariant, a decreasing state-dependent rank, and a uniform
entry bound over admitted inputs. `Countdown.budget` constructs one for a
typed back edge that decrements a nonzero counter. General loop bounds are
not inferred by this theorem.

`Fmir.Indirect.lower` pre-resolves immutable slots to edge destinations or
trap reasons. `step_lower` proves that the dispatcher preserves exact
resolution, including failed slots before argument binding. It does not
allocate callee frames or splice continuations.

`Relocate.jumpStep` proves the local return edge for a relocated callee body.
Checked slots confine the body to its private frame; a typed landing arm binds
results in the caller prefix and carries forward the callee’s final memory. A
body trap takes precedence over result validation. This lemma does not yet
initialize frames or emit the full call-site rewrite.

`Fmir.InlineLeaf.lower` handles a linear chain of direct calls to single-block
leaf functions. Each call site gets a distinct frame, even when several sites
target the same function. Calls share linear memory. A caller block runs
before its typed argument edge; the leaf’s return edge binds results before
the next caller block runs. The pass checks slot bounds and refuses
non-sequential continuations, continuation parameters, and non-leaf callees.
`InlineLeaf.lower_exec` proves exact agreement when entry arguments fit the
caller frame: for `k` calls, `2*k + 1` FMIR ticks (the number of emitted arms)
match `2*k + 2` SMIR depth-fuel units.

`Fmir.InlineFunc` generalizes the splice to a callee with arbitrary
call-free control flow. `Smir.Relocate.term` and `block` relocate terminators
and whole blocks, and `Fmir.InlineFunc.emit` places the relocated callee arms
between a dispatch arm and a landing arm; every callee return becomes a jump
to the landing arm. `armAt`, `emit_entry`, and `emit_landing` prove that
layout, and `Relocate.bindArgsFrame` proves relocated argument binding stays
inside the private frame. `InlineFunc.lower_exec` is the execution-preservation
theorem for one checked call site: at a caller-supplied callee tick budget `k`
(on which the callee settles), the spliced dispatcher runs in `k + 2` FMIR ticks
and agrees with SMIR's `execCall` at `2 * (k + 2)` fuel. `lower_exec_of_lower`
extracts every structural hypothesis of `lower_exec` from the actual recognizer
output, leaving only the two semantic side conditions (argument types and
callee settlement). When the callee is certified acyclic by `AcyclicFuel.infer`,
`lower_exec_of_acyclic` discharges the settlement condition outright, with the
budget given by the inferred fuel (`budget / 2 + 2` FMIR ticks). Both directions
of preservation (`∃ ticks, Fmir.exec ... = res` iff `∃ fuel, Smir.execFunc ... = res`
for a finished result) are proven in `lower_equiv_of_acyclic`, whose settlement
and fuel bounds are discharged by the same acyclic certificates. A cyclic
callee works under a supplied `BoundedPipeline.Budget` instead
(`lower_exec_of_bounded`, `lower_equiv_of_bounded`), via `spliced_noTimeout`.
A spliced program is itself a well-formed callee (`emit_good`, `emit_noChecked`,
`emit_targetsIn`, bundled as `WellFormed` with `emit_wellFormed` /
`lower_wellFormed` and `spliced_agrees_of_wf`), and `splicedAgrees` handles
pre-resolved `selectChecked` callee edges (`selectCheckedCase`,
`checked_lookup_shift`, `checked_target_lt`) with the same trap and shifted
destination. `lower_exec_gen` states the composition for any callee whose FMIR
entry run simulates SMIR `execBlock` at the same slot count, which is the
interface an already-spliced program satisfies; its `shape` hypothesis now
carries only what the proof needs (entry at block 0, empty call body, empty
continuation params), not a two-block caller. The simulation hypothesis is
needed at one budget only — the callee's own `k`, on which the theorem's
statement already fixes it. `lower_run_gen` states the same composition at the
run level from an arbitrary caller prefix `frame` and an arbitrary *call* block
id (not necessarily block 0), matching `Smir.execBlock` rather than
`Smir.execFunc`; `lower_exec_gen` is derived from it. The static typing side
condition is dropped: `lower_run_gen_untyped`, `lower_exec_gen_untyped` and the
recognizer capstones (`lower_exec_of_lower`, `lower_exec_of_acyclic`) need only
the callee-settlement condition, because both sides trap `.unreachable` on a
runtime argument type mismatch (SMIR's `execCall` guard vs FMIR's dispatch
`bindArgs`). Correspondingly the
recognizer accepts any caller whose block 0 is an empty-bodied direct call to a
call-free callee and whose continuation block (whatever its id) has no
parameters and returns. Prefix stability is established for SMIR execution: an appended trailing frame
of slots is never read or written by a call-free function whose slots all lie
below its frame size. `Relocate.SlotsBelow` bounds every slot of every block
(body, parameters, terminator), and `PrefixStable.execBlock_append` proves
`execBlock … ⟨st.env ++ after, mem⟩ = appendRes after (execBlock … ⟨st.env, mem⟩)`
by mutual induction on fuel over `execBlock` and `execTerm`. Supporting
lemmas: `stepInstr_append`, `runInstrs_append`, `bindArgs_append`,
`bindParams_append`. This is what lets an inner splice's larger frame (which is
a prefix plus an appended callee frame) discharge an outer composition's callee
simulation. The recognizer also refuses unresolved call graphs: any inspected site has a
call-free callee (`inspect_callee_callFree`, `lower_callee_callFree`, via
`FromSmir.lower_callFree`), so a nested call graph is rejected rather than
spliced. Chaining is prepared: `Fmir.InlineFunc.emitWith` is `emit` with the landing
arm's transfer as a parameter (`emit` is the `.ret` case,
`emit_eq_emitWith`), so a chain's landing arm can jump into the next dispatch
segment instead of returning. `landingJumpStep` gives the step equation and
`landingJumpNext` its chain-ready form (continuation succeeds, target exists,
arguments bind ⇒ the landing arm steps to that target with the bound state).
A splice with a parameterised landing transfer is itself well-formed:
`armAtWith`, `emitWith_region`, `emitWith_good` and `emitWith_targetsIn` mirror
the `emit` results for `emitWith`, under the landing transfer's own room
(`transferVals transfer` below the caller slots) and target bounds
(`transferTargets transfer` inside the arm array). So a chain's intermediate
landing arms are valid callees for further splicing. Segments can also be laid
out side by side: `RunLocality.step_append` proves a single step at an in-range
arm (all of whose transfer targets are in range, `Closed`) is unchanged by
appended arms — for every transfer form, including `branch`/`select`/
`selectChecked` — and `RunLocality.step_next_lt` shows a step from an in-range arm lands in range, and
`RunLocality.run_append_closed` then gives the hypothesis-free form: for a
closed prefix, `Fmir.run (p ++ rest) n pc st = Fmir.run p n pc st`. So the arms of
later chain segments do not perturb an earlier segment. That bound is
discharged for actual splices: `RunLocality.closed_of_wf` (a `WellFormed`
program is `Closed`), `closed_of_lower` (any `InlineFunc.lower` result is
`Closed`) and `site_run_append` (a checked site's splice runs identically with
further segments' arms appended). For side-by-side layout each segment's block
targets must be shifted by its arm-array offset: `ArmShift.shiftTargets` /
`shiftArm` / `shiftArms` do that (slots, ops and parameters untouched), and
`targetsBelow_shiftArms` proves a shifted array still keeps every transfer
target inside its shifted frame.

The shift preserves semantics with translated block indices:
`ArmShift.jump_shift` (a `jump` into a shifted suffix lands on the shifted
target with the same binder), `ArmShift.step_shift` (a whole step at an
in-range arm of a shifted segment is the shifted step), and `ArmShift.run_shift`
(a whole run from an in-range arm equals the unshifted run). On top of that
`Chain.run_segment`: a shifted segment sandwiched between other segments runs
exactly as the segment alone, given the prefix's targets stay inside the
prefix-plus-segment region and the segment is `Closed` relative to itself.

The shift lemmas need no target bound at all: `ArmShift.step_shift_noBound`
and `run_shift_noBound` give the translated step and run equations for any arm
array, because a jump into a shifted suffix reads the shifted arm's parameters
directly (`jump_shift`). Consequently the chain landing handoff is
hypothesis-free too: `SegmentChain.chain_landing_run_free` and
`ChainSeg.seg_chain_landing_run` say a chained segment's landing arm runs its
continuation ops, binds the next segment's dispatch arm from the landing jump
arguments, and continues in `chainArms tail` for the remaining ticks — with no
target-bound side condition.

`SegmentChain` lays a whole list of segments side by side: `chainArms` puts the
head segment first and shifts each later segment's targets by the accumulated
arm count. `targetsBelow_chainArms` shows the chain stays in range when every
segment does, and `run_chain_head` / `run_chain_tail` give the run equations of
the head segment and of the shifted tail — the two induction steps of the
multi-site driver. `chainOffs` pairs each segment with its cumulative arm
offset and `chainArms_get` locates a segment's arms in the combined array at
exactly that offset, shifted by it (`ArmShift.shiftArms_add` composes the
shifts, `shiftArms_zero` is the identity at offset zero). The junction out of a
segment into the next is `jump_chain_cross` / `step_chain_cross`: a jump whose
target leaves the segment lands in the following segments with the target
translated back into their own coordinates. A chained segment's landing arm
therefore hands control to the next segment: `chain_landing_step` gives the
step equation (continuation ops run, the next segment's dispatch arm binds the
jump arguments) and `chain_landing_run` lifts it to a whole tick, continuing
the run in the tail (`run_shift_zero`).

The combined chain carries its own target bound. `transferTargets_shiftTargets`
shows shifting a transfer maps its targets by the offset; `chainArms_cases`
splits any in-range chain index into a segment plus its offset and internal
index (`chainOffs_shift` moves offsets with their base); and `closed_chainArms`
proves the whole chain is `Closed` when every segment's targets stay inside the
chain, counted from its own offset (`ChainTargets`). That is the bound
`RunLocality.run_append_closed` needs for the multi-site driver's arm array,
where a chained segment's landing jump legitimately points past the segment's
own end.

For a whole `emitWith` splice, `SegmentChain.emitWith_landing_run` gives the
ticked landing run: the landing tick runs the continuation ops, binds the next
arm's parameters from the jump arguments, and continues at the target for the
remaining `n` ticks — the chained analogue of `landingRun`. `SegmentChain.run_succ`
(the `n + 1` tick decomposition) is the induction step it rests on, and
Two arm arrays that agree below a bound `m` (and whose arms below `m` keep
their targets below `m`) are interchangeable: `SegmentChain.step_agree_below`
proves they step identically at any index below `m`, `step_next_below` shows
such a step stays below `m`, and `run_agree_below` lifts this to a whole run.
This is what lets a `List Seg` chain be reasoned about through any equivalent
layout of the same below-`m` prefix — in particular, changing a segment's
landing transfer (the one arm whose targets leave the bound) cannot affect the
run inside the bound.

`Reaches` records the intermediate states of a run (which `Fmir.run` cannot,
since it returns only a finished outcome): `Reaches arms n pc st pc' st'` means
`n` steps from `(pc, st)` land exactly on `(pc', st')`. `run_of_reaches` turns
it into a run equation (`Fmir.run (n + m) pc st = Fmir.run m pc' st'`),
`reaches_trans` composes reaches, `reaches_snoc` appends one step,
`reaches_one` is a single step, `reaches_of_run` case-splits a run into either a
reach or a finished outcome, and `run_of_reaches_finished` transports a finished
outcome back along a reach.

`Reaches` is exactly "still running": `reaches_timeout` shows a reach of `n`
steps has `Fmir.run` timing out at `n` ticks, and `reaches_of_timeout` is the
converse, so reachability and the tick at which a run is still live are the same
statement. `reaches_prefix` cuts a reach down to any smaller tick count.

Reach locality is the reach-level counterpart of run locality:
`Reaches.reaches_append_closed` shows a reach inside a `Closed` prefix is a
reach of the prefix alone, and `ChainSeg.reaches_agree_below` shows two arm
arrays agreeing below a bound have the same reaches inside it (given one is
`PrefixClosed`). Consequently `ChainSeg.reaches_chain_head`: a reach of the head
segment's interior — below its landing arm — is a reach of the segment's own
splice program.

A chained segment is not `Closed` at its own size (its landing arm jumps one past
it), so the module `ExitClosed` replaces the strict bound: `ExitClosed arms m`
says every arm below `m` has targets at most `m`, and `AgreeUpTo a b m` says two
arrays agree below `m`, agree on the *parameters* at `m` (a `jump` only reads
those), and agree on whether arm `m` exists. On that basis: `step_agree_exit`
(step-level agreement), `step_next_exit` (successors stay at most `m`),
`ReachesBelow` (reaches whose steps are all taken below `m`) with its
`ReachesBelow.agree` congruence and `ReachesBelow.reaches` projection,
`seg_exitClosed`/`seg_exitClosed_below` (a checked site's segment is exit-closed
at its arm count and at the landing index), `seg_agreeUpTo` (its `emit` and
chained forms agree up to the landing index), and the segment reach transfers
`emit_reaches_chainSeg` (an `emit`-form bounded reach is a reach of the chained
program), `seg_emit_reaches` (the converse), and `reaches_chain_lift` (a head
segment's interior reach lifts into the chain array).

The driver's per-segment pieces are in place: `ExitClosed.spliceReaches_below`
lifts a callee reach into its splice as a bounded reach (`ReachesBelow`, every
step below the landing arm), `spliceReaches_ret_below` composes a callee reach
that stops on a `ret` arm into a bounded reach ending *on* the landing arm,
`ReachesBelow.snoc` appends a further step below the bound,
`seg_agreeUpTo_chain` shows a segment's arms agree with its place in the chain
array up to the landing index, and `reaches_chain_lift_below` lifts a segment's
bounded interior reach into the chain array.

Reaches also lift and translate: `Reaches.reaches_append_of` lifts a reach of a
`Closed` prefix into any array with arms appended after it,
`Reaches.reaches_shift_of` translates a reach forward along a shift (the
reach-level form of `run_shift_noBound`), and `Reaches.reaches_append_closed` is
the converse projection.

Reaches simulate into a splice: `SpliceReach.spliceStepNext` lifts any callee
successor step to index `1 + d` in the embedded state,
`SpliceReach.spliceReaches` is its reach-level closure, `SpliceReach.spliceStepRet`
lifts a callee `ret` step onto the landing arm, and `SpliceReach.spliceReaches_ret`
composes the two (a reach that stops on a `ret` arm reaches the landing arm one
step later). `SpliceReach.step_ret_inv` inverts a `ret` step to its arm, `step_env_size`
and `reaches_env_size` record that steps and reaches preserve the environment size.

The two forms of a segment are then interchangeable on the interior:
`ChainSeg.emit_agree_below` shows `emit` and `emitWith` agree on every arm below
the landing arm (they differ only in the landing transfer), and
`ChainSeg.seg_interior_reaches` transfers any interior reach between a
segment's chained (jump-landing) form and its returning (`emit`) form. Since
`lower_run_gen` is stated for the `emit` form, this is the bridge that lets the
`emit`-level theorems be used for a segment inside a chain. This is the bookkeeping the multi-site driver needs
to chain per-segment runs.

The bound only needs to hold on the prefix: `SegmentChain.PrefixClosed arms m`
requires the target bound for arms **below** `m` only (the landing arm at index
`m - 1` may point past `m`), and `step_agree_below_prefix`,
`step_next_below_prefix` and `run_agree_below_prefix` give the identical
step/run results under that weaker hypothesis. This is the exact shape a chain
segment has (`seg_landing_last`): its interior is `PrefixClosed`, its landing
jump is not.

`ChainSeg` records a chain segment as a `Site` plus its landing jump
(`Seg.program`, with `seg_landing`, `seg_program_size` and `seg_landing_last`
locating the landing arm at the segment's last index). Dependency-order multi-call splicing (the module-level pass) is still
open.

`Site.check` requires every slot a callee names — parameters, instruction
operands, and *transfer* operands — to lie inside the callee's own frame. This
is not cosmetic: the SMIR executor reads an absent slot as a defaulted value
(a `.ret` of an out-of-range id yields `i32 0`), whereas the relocated slot
would address a neighbouring frame. Without the transfer-operand bound, a
callee such as `nVals := 1` returning slot `5` would make the splice trap
`unreachable` where SMIR returns `0`. `CompilerRegression`'s
`badReturnCallee` guard pins this refusal.

`Site.check` also requires the callee's *entry* block to declare exactly the
positional parameters `(0, ty0), (1, ty1), …`. This mirrors a real difference
in where arguments are bound: `Smir.execCall` fills slots `0 ..< arity` with
`mkFrame` and never binds the entry block's declared parameters, while the
spliced dispatcher binds the entry arm's parameters. For a callee whose entry
declares a parameter at slot 1 and returns slot 0, SMIR returns the argument
and a naive splice returns the initial zero. `Site.entryOk` refuses such
layout; `CompilerRegression`'s `oddEntryCallee` guard pins it.

## Finite schedule

`Fmir.Schedule` fixes the number of clock layers. Each row follows the
previous row, and padding after a return or trap copies the finished state.
The row contract rejects timeout and uniquely determines every row.
`ScheduledPipeline` proves that this contract is equivalent to the Wasm
evaluator for accepted acyclic functions, or with a cyclic rank certificate.

This is a Lean relation on rows, not a Clean circuit. General call
elimination, specialized concrete-loop unrolling, and the Clean encoding
remain open.
