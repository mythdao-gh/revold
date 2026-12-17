module

public import Revold.Fmir.Run

set_option autoImplicit false

namespace Revold.Fmir.Schedule

open Revold.Smir (Res Value)

/-- One clock layer. Inactive layers copy a finished state verbatim and
cannot execute an arm, touch memory, or change the trap kind. -/
@[expose] public def advance (arms : Array Arm) : Step → Step
  | .next pc st => step arms pc st
  | .ret vals mem => .ret vals mem
  | .trap reason => .trap reason

@[expose] public def result : Step → Res
  | .next .. => .timeout
  | .ret vals mem => .ret vals mem
  | .trap reason => .trap reason

/-- The state at the input of the first clock layer. -/
@[expose] public def start (p : Program) (args : List Value) (mem : ByteArray) : Step :=
  let env := (List.replicate p.nVals (.i32 0)).toArray
  let env := (List.range args.length).foldl (fun e i => e.set! i args[i]!) env
  .next p.entry ⟨env, mem⟩

/-- The row-by-row contract for an unrolled dispatcher: each supplied row
is the state after one clock layer, including any padding after exit. -/
public inductive Trace (arms : Array Arm) : Step → List Step → Step → Prop where
  | stop (st : Step) : Trace arms st [] st
  | tick {st next final : Step} {rest : List Step} :
      advance arms st = next → Trace arms next rest final → Trace arms st (next :: rest) final

/-- Produce one post-state per scheduled layer. -/
@[expose] public def witness (arms : Array Arm) : Nat → Step → List Step
  | 0, _ => []
  | ticks + 1, st =>
    let next := advance arms st
    next :: witness arms ticks next

@[expose] public def rows (p : Program) (ticks : Nat) (args : List Value) (mem : ByteArray) : List Step :=
  witness p.arms ticks (start p args mem)

/-- A valid finite witness follows every transition, has exactly the
scheduled number of rows, and finishes. Timeout is not a circuit outcome. -/
@[expose] public def Accepts (p : Program) (ticks : Nat) (args : List Value) (mem : ByteArray)
    (states : List Step) (out : Res) : Prop :=
  states.length = ticks ∧ out ≠ .timeout ∧
    ∃ final, Trace p.arms (start p args mem) states final ∧ result final = out

private def observe (arms : Array Arm) (ticks : Nat) : Step → Res
  | .next pc st => run arms ticks pc st
  | .ret vals mem => .ret vals mem
  | .trap reason => .trap reason

private theorem observe_advance (arms : Array Arm) (ticks : Nat) (st : Step) :
    observe arms (ticks + 1) st = observe arms ticks (advance arms st) := by
  cases st with
  | next pc state =>
    change run arms (ticks + 1) pc state = observe arms ticks (step arms pc state)
    rw [run]
    cases step arms pc state <;> rfl
  | ret | trap => rfl

private theorem Trace.observes {arms : Array Arm} {st final : Step} {states : List Step}
    (tr : Trace arms st states final) : observe arms states.length st = result final := by
  induction tr with
  | stop s => cases s <;> rfl
  | @tick st next final rest nextEq _ ih =>
    rw [List.length_cons, observe_advance, nextEq, ih]

private theorem witness_length (arms : Array Arm) (ticks : Nat) (st : Step) :
    (witness arms ticks st).length = ticks := by
  induction ticks generalizing st with
  | zero => rfl
  | succ ticks ih => simp only [witness, List.length_cons, ih]

private theorem witness_trace (arms : Array Arm) (ticks : Nat) (st : Step) :
    ∃ final, Trace arms st (witness arms ticks st) final := by
  induction ticks generalizing st with
  | zero => exact ⟨st, .stop st⟩
  | succ ticks ih =>
    obtain ⟨final, tr⟩ := ih (advance arms st)
    exact ⟨final, .tick rfl tr⟩

/-- The local transition rules fix every row, including padding after exit. -/
public theorem Trace.rows_eq {arms : Array Arm} {st final : Step} {states : List Step}
    (tr : Trace arms st states final) : states = witness arms states.length st := by
  induction tr with
  | stop => rfl
  | @tick st next final rest nextEq _ ih =>
    rw [List.length_cons, witness, nextEq]
    exact congrArg (next :: ·) ih

/-- A trace from the program entry observes the evaluator at exactly its length,
even when the final row is still live. -/
public theorem Trace.exec {p : Program} {args : List Value} {mem : ByteArray}
    {rows : List Step} {final : Step} (tr : Trace p.arms (start p args mem) rows final) :
    Fmir.exec p rows.length args mem = result final := tr.observes

/-- Soundness for arbitrary rows. No honest witness-generation hypothesis
or trusted intermediate state is required. -/
public theorem accepts_sound {p : Program} {ticks : Nat} {args : List Value} {mem : ByteArray}
    {states : List Step} {out : Res} (accepted : Accepts p ticks args mem states out) :
    exec p ticks args mem = out := by
  obtain ⟨len, _, final, trace, eq⟩ := accepted
  have observed := trace.observes
  rw [len] at observed
  exact observed.trans eq

/-- Completeness: the executable row generator produces a valid trace of
any non-timeout execution at the specified budget. -/
public theorem accepts_rows {p : Program} {ticks : Nat} {args : List Value} {mem : ByteArray}
    {out : Res} (ran : exec p ticks args mem = out) (finished : out ≠ .timeout) :
    Accepts p ticks args mem (rows p ticks args mem) out := by
  have len := witness_length p.arms ticks (start p args mem)
  obtain ⟨final, trace⟩ := witness_trace p.arms ticks (start p args mem)
  have observed := trace.observes
  rw [len] at observed
  exact ⟨len, finished, final, trace, observed.symm.trans ran⟩

/-- Any accepted witness is exactly the generated list of scheduled rows. -/
public theorem accepts_unique {p : Program} {ticks : Nat} {args : List Value} {mem : ByteArray}
    {states : List Step} {out : Res} (accepted : Accepts p ticks args mem states out) :
    states = rows p ticks args mem := by
  obtain ⟨len, _, _, trace, _⟩ := accepted
  simpa only [len, rows] using trace.rows_eq

/-- No scheduled witness can report a timeout. -/
public theorem accepts_finished {p : Program} {ticks : Nat} {args : List Value} {mem : ByteArray}
    {states : List Step} {out : Res} (accepted : Accepts p ticks args mem states out) :
    out ≠ .timeout := accepted.2.1

public theorem accepts_iff {p : Program} {ticks : Nat} {args : List Value} {mem : ByteArray}
    {out : Res} (finished : out ≠ .timeout) :
    (∃ states, Accepts p ticks args mem states out) ↔ exec p ticks args mem = out :=
  ⟨fun ⟨_, h⟩ => accepts_sound h, fun h => ⟨rows p ticks args mem, accepts_rows h finished⟩⟩

end Revold.Fmir.Schedule
