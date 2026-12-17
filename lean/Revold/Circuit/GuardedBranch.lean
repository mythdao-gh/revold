module

public import Revold.Circuit.Clock
public import Revold.Circuit.Branch32

set_option autoImplicit false

namespace Revold.CleanLowering.GuardedBranch

/-- The nonzero arm returns a constant; the zero arm traps. In particular,
executing the untaken arm would change a successful result into a trap. -/
@[expose] public def program (value : UInt32) : Fmir.Program :=
  ⟨0, 2, #[⟨[], #[], .branch 0 1 [] 2 []⟩,
    ⟨[], #[.const32 value 1], .ret [1]⟩,
    ⟨[], #[.bin (.divU true) 0 0 1], .ret [1]⟩]⟩

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- A field tag and a normalized selector. Tags 0–2 are live PCs; tags 3
and 4 encode a return and a trap. Memory is a parameter, not a witness. -/
public abbrev Row := ProvablePair field U32

@[expose] public def decode (value : UInt32) (mem : ByteArray) (row : Row (F p)) : Option Fmir.Step :=
  let state : Smir.St := ⟨#[.i32 (Addition32.decode row.2), .i32 0], mem⟩
  if row.1 = 0 then some (.next 0 state)
  else if row.1 = 1 then some (.next 1 state)
  else if row.1 = 2 then
    if Addition32.decode row.2 = 0 then some (.next 2 state) else none
  else if row.1 = 3 then some (.ret [.i32 value] mem)
  else if row.1 = 4 then some (.trap .divByZero)
  else none

private theorem tag_cases (i j : Fin 5) : ((i.val : F p) = (j.val : F p)) ↔ i = j := by
  have small (k : Fin 5) : k.val < p := by have := (Fact.out : p > 512); omega
  constructor
  · intro eq
    apply Fin.ext
    have h := congrArg ZMod.val eq
    simpa only [ZMod.val_cast_of_lt (small i), ZMod.val_cast_of_lt (small j)] using h
  · rintro rfl
    rfl

/-- A live row is valid only when its tag is in range, and the trap arm can
only be entered with a zero selector. Finished rows use the same format. -/
public def Valid (row : Row (F p)) : Prop := row.2.Normalized ∧
  ∃ tag : Fin 5, row.1 = tag.val ∧ (tag.val = 2 → Addition32.decode row.2 = 0)

public def nextTag (tag : F p) (selector : UInt32) : F p :=
  if tag = 0 then (if selector = 0 then 2 else 1)
  else if tag = 1 then 3
  else if tag = 2 then 4
  else tag

@[expose] public def main (row : Var Row (F p)) : Circuit (F p) (Var Row (F p)) := do
  let entry ← Gadgets.IsZeroField.circuit row.1
  let yes ← Gadgets.IsZeroField.circuit (row.1 - 1)
  let no ← Gadgets.IsZeroField.circuit (row.1 - 2)
  let zero ← Gadgets.IsZero.circuit (M := U32) row.2
  return (row.1 + entry * (1 + zero) + 2 * (yes + no), row.2)

public def circuit : FormalCircuit (F p) Row Row where
  main := main
  Assumptions := Valid
  Spec row out := out.1 = nextTag row.1 (Addition32.decode row.2) ∧ out.2 = row.2
  soundness := by
    unfold main
    circuit_proof_start [Gadgets.IsZeroField.circuit, Gadgets.IsZero.circuit]
    have tag : Expression.eval env input_var.1 = input.1 := congrArg Prod.fst h_input
    have word : eval env input_var.2 = input.2 := congrArg Prod.snd h_input
    obtain ⟨entry, yes, no, hz⟩ := h_holds
    have zero := hz trivial
    change _ = (if eval env input_var.2 = (0 : U32 (F p)) then 1 else 0) at zero
    have zeros : Addition32.decode input.2 = 0 ↔ input.2 = 0 := by
      rw [← UInt32.toNat_inj, Addition32.decode_toNat _ h_assumptions.1]
      exact (U32.value_zero_iff_zero h_assumptions.1).trans (by rw [U32.value_zero])
    rw [tag] at entry yes no
    rw [word] at zero
    simp only [← zeros, sub_eq_zero] at zero entry yes no
    rw [tag, entry, yes, no, zero]
    refine ⟨?_, word⟩
    obtain ⟨_, i, hi, _⟩ := h_assumptions
    rw [hi]
    have t0 : ((i.val : F p) = 0) ↔ i = 0 := by simpa using tag_cases i 0
    have t1 : ((i.val : F p) = 1) ↔ i = 1 := by simpa using tag_cases i 1
    have t2 : ((i.val : F p) = 2) ↔ i = 2 := by
      simpa [Fin.val_natCast] using tag_cases i 2
    simp only [nextTag, t0, t1, t2]
    fin_cases i <;> by_cases z : Addition32.decode input.2 = 0 <;> simp [z] <;> ring
  completeness := by
    unfold main
    circuit_proof_start [Gadgets.IsZeroField.circuit, Gadgets.IsZero.circuit]
    trivial

private theorem decode_valid (value : UInt32) (mem : ByteArray) (row : Row (F p))
    (valid : Valid row) : ∃ state, decode value mem row = some state := by
  obtain ⟨_, i, hi, hz⟩ := valid
  unfold decode
  rw [hi]
  have t0 : ((i.val : F p) = 0) ↔ i = 0 := by simpa using tag_cases i 0
  have t1 : ((i.val : F p) = 1) ↔ i = 1 := by simpa using tag_cases i 1
  have t2 : ((i.val : F p) = 2) ↔ i = 2 := by simpa [Fin.val_natCast] using tag_cases i 2
  have t3 : ((i.val : F p) = 3) ↔ i = 3 := by simpa [Fin.val_natCast] using tag_cases i 3
  have t4 : ((i.val : F p) = 4) ↔ i = 4 := by simpa [Fin.val_natCast] using tag_cases i 4
  simp only [t0, t1, t2, t3, t4]
  fin_cases i <;> simp_all

private def initial (mem : ByteArray) (x : UInt32) : Smir.St := ⟨#[.i32 x, .i32 0], mem⟩

private theorem step_entry (value : UInt32) (mem : ByteArray) (x : UInt32) :
    Fmir.step (program value).arms 0 (initial mem x) =
      (if x = 0 then .next 2 (initial mem x) else .next 1 (initial mem x)) := by
  let s := initial mem x
  change Fmir.step (program value).arms 0 s = _
  suffices Fmir.step (program value).arms 0 s = (if x != 0 then Fmir.Step.next 1 s else .next 2 s) by
    rw [this]
    by_cases z : x = 0
    · simp only [z, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      unfold s
      rw [z]
    · simp only [bne_iff_ne.mpr z, ite_true, z, ite_false]
      rfl
  unfold Fmir.step
  rw [show (program value).arms[0]? = some ⟨[], #[], .branch 0 1 [] 2 []⟩ from rfl]
  change (match Smir.runInstrsFrom s #[] 0 with
    | .error e => Fmir.Step.trap e
    | .ok t => match t.env[0]? with
      | some (Smir.Value.i32 c) => if c != 0 then Fmir.jump (program value).arms 1 [] t
                                  else Fmir.jump (program value).arms 2 [] t
      | _ => Fmir.Step.trap .unreachable) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  rfl

private theorem step_yes (value : UInt32) (mem : ByteArray) (x : UInt32) :
    Fmir.step (program value).arms 1 (initial mem x) = .ret [.i32 value] mem := by
  let s := initial mem x
  change Fmir.step (program value).arms 1 s = _
  unfold Fmir.step
  rw [show (program value).arms[1]? = some ⟨[], #[.const32 value 1], .ret [1]⟩ from rfl]
  change (match Smir.runInstrsFrom s #[.const32 value 1] 0 with
    | .error e => Fmir.Step.trap e
    | .ok t => Fmir.Step.ret [t.env[1]?.getD (.i32 0)] t.mem) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  rfl

private theorem step_no (value : UInt32) (mem : ByteArray) :
    Fmir.step (program value).arms 2 (initial mem 0) = .trap .divByZero := by
  let s := initial mem 0
  unfold Fmir.step
  rw [show (program value).arms[2]? = some ⟨[], #[.bin (.divU true) 0 0 1], .ret [1]⟩ from rfl]
  change (match Smir.runInstrsFrom s #[.bin (.divU true) 0 0 1] 0 with
    | .error e => Fmir.Step.trap e
    | .ok t => Fmir.Step.ret [t.env[1]?.getD (.i32 0)] t.mem) = _
  rw [Theorems.Cfg.runInstrsFrom_zero]
  rfl

/-- The tag table characterizes each actual FMIR step, including the trap. -/
private theorem advance_row (value : UInt32) (mem : ByteArray) (row : Row (F p))
    (valid : Valid row) (state : Fmir.Step) (h : decode value mem row = some state) :
    let out : Row (F p) := (nextTag row.1 (Addition32.decode row.2), row.2)
    decode value mem out = some (Fmir.Schedule.advance (program value).arms state) ∧ Valid out := by
  obtain ⟨norm, i, hi, hz⟩ := valid
  let x := Addition32.decode row.2
  let s := initial mem x
  have branch := step_entry value mem x
  have yes := step_yes value mem x
  have no (z : x = 0) : Fmir.step (program value).arms 2 s = .trap .divByZero := by
    change Fmir.step (program value).arms 2 (initial mem x) = _
    rw [z]
    exact step_no value mem
  have test (k j : Fin 5) : ((k.val : F p) = (j.val : F p)) ↔ k = j := tag_cases k j
  have zero (k : Fin 5) : ((k.val : F p) = 0) ↔ k = 0 := by simpa using test k 0
  have one (k : Fin 5) : ((k.val : F p) = 1) ↔ k = 1 := by simpa using test k 1
  have two (k : Fin 5) : ((k.val : F p) = 2) ↔ k = 2 := by simpa [Fin.val_natCast] using test k 2
  have three (k : Fin 5) : ((k.val : F p) = 3) ↔ k = 3 := by simpa [Fin.val_natCast] using test k 3
  have four (k : Fin 5) : ((k.val : F p) = 4) ↔ k = 4 := by simpa [Fin.val_natCast] using test k 4
  have cast (k : Fin 5) : ((k.val : F p)) = (if k = 0 then 0 else if k = 1 then 1
      else if k = 2 then 2 else if k = 3 then 3 else 4) := by
    fin_cases k <;> simp
  have out (k : Fin 5) (guard : k.val = 2 → x = 0) :
      Valid ((k.val : F p), row.2) := ⟨norm, k, rfl, guard⟩
  have read (k : Fin 5) :
      decode value mem ((k.val : F p), row.2) =
        if k = 0 then some (.next 0 s) else if k = 1 then some (.next 1 s)
        else if k = 2 then (if x = 0 then some (.next 2 s) else none)
        else if k = 3 then some (.ret [.i32 value] mem) else some (.trap .divByZero) := by
    simp only [decode, zero, one, two, three, four]
    fin_cases k <;> rfl
  have hrow : row = ((i.val : F p), row.2) := Prod.ext hi rfl
  rw [hrow, read] at h
  change decode value mem (nextTag row.1 x, row.2) =
    some (Fmir.Schedule.advance (program value).arms state) ∧ Valid (nextTag row.1 x, row.2)
  rw [hi]
  simp only [nextTag, zero, one, two]
  fin_cases i
  · simp at h
    subst state
    change _ = some (Fmir.step (program value).arms 0 s) ∧ _
    rw [branch]
    by_cases z : x = 0
    · simp only [z, ite_true]
      exact ⟨by simpa [cast, z, s] using read 2, by simpa [cast] using out 2 (fun _ => z)⟩
    · simp only [z, ite_false]
      exact ⟨by simpa [cast] using read 1, by simpa [cast] using out 1 (fun h => by contradiction)⟩
  · simp at h
    subst state
    change _ = some (Fmir.step (program value).arms 1 s) ∧ _
    rw [yes]
    exact ⟨by simpa [cast] using read 3, by simpa [cast] using out 3 (fun h => by contradiction)⟩
  · have z : x = 0 := hz rfl
    simp [z] at h
    subst state
    change _ = some (Fmir.step (program value).arms 2 s) ∧ _
    rw [no z]
    exact ⟨by simpa [cast] using read 4, by simpa [cast] using out 4 (fun h => by contradiction)⟩
  · simp at h
    subst state
    exact ⟨by simpa [cast, Fmir.Schedule.advance] using read 3,
      by simpa [cast] using out 3 (fun h => by contradiction)⟩
  · simp at h
    subst state
    exact ⟨by simpa [cast, Fmir.Schedule.advance] using read 4,
      by simpa [cast] using out 4 (fun h => by contradiction)⟩

public def tick (value : UInt32) (mem : ByteArray) : Clock.Tick (program value).arms Row (F p) where
  decode := decode value mem
  circuit := circuit
  valid := decode_valid value mem
  advance := by
    intro row out state valid decoded spec
    have eq : out = (nextTag row.1 (Addition32.decode row.2), row.2) := Prod.ext spec.1 spec.2
    subst out
    exact advance_row value mem row valid state decoded
  lengthStable := by intros; rfl

/-- Bind the entry PC to a constant; it is not chosen by the prover. -/
private def entry : FormalCircuit (F p) U32 Row where
  main := fun word => pure (0, word)
  Assumptions := U32.Normalized
  Spec word row := row = (0, word)
  soundness := by
    simp only [circuit_norm]
    aesop
  completeness := by simp only [circuit_norm]

omit [Fact (p > 512)] in
private theorem entry_valid (word : U32 (F p)) (valid : word.Normalized) :
    Valid ((0 : F p), word) := by
  refine ⟨valid, 0, ?_, fun bad => ?_⟩
  · exact (Nat.cast_zero (R := F p)).symm
  · contradiction

/-- The fixed-size circuit takes only the selector; intermediate rows and
finished tags are outputs of constrained transitions, not free inputs. -/
public def scheduled (value : UInt32) (mem : ByteArray) (ticks : Nat) : FormalCircuit (F p) U32 Row :=
  let clock := Clock.unroll (tick value mem) ticks
  FormalCircuit.concat entry clock.circuit (by
    intro word row valid eq
    change row = (0, word) at eq
    subst row
    rw [clock.assumptions]
    exact entry_valid word valid) clock.lengthStable

/-- The dispatcher returns the selected result for every budget of at
least two ticks. The negative case retains the exact divide-by-zero trap. -/
public theorem exec (value x : UInt32) (mem : ByteArray) (extra : Nat) :
    Fmir.exec (program value) (extra + 2) [.i32 x] mem =
      if x = 0 then .trap .divByZero else .ret [.i32 value] mem := by
  change Fmir.run (program value).arms (extra + 2) 0 (initial mem x) = _
  rw [Fmir.run, step_entry]
  by_cases z : x = 0
  · rw [ite_eq_left z]
    change Fmir.run (program value).arms (extra + 1) 2 (initial mem x) = _
    rw [z, Fmir.run, step_no]
    rfl
  · rw [ite_eq_right z]
    change Fmir.run (program value).arms (extra + 1) 1 (initial mem x) = _
    rw [Fmir.run, step_yes]
    exact (ite_eq_right z).symm

/-- Arbitrary satisfying assignments give the exact accepted trace and
observation. Finishedness follows from the budget; it is not assumed. -/
public theorem scheduled_accepts (value : UInt32) (mem : ByteArray) (extra : Nat)
    (word : U32 (F p)) (out : Row (F p)) (valid : word.Normalized)
    (h : (scheduled value mem (extra + 2)).Spec word out) :
    ∃ rows final, decode value mem out = some final ∧
      Fmir.Schedule.Accepts (program value) (extra + 2) [.i32 (Addition32.decode word)] mem rows
        (Fmir.Schedule.result final) := by
  obtain ⟨row, hrow, steps⟩ := h
  change row = (0, word) at hrow
  subst row
  let t := tick (p := p) value mem
  let sched := Clock.unroll t (extra + 2)
  have pre : t.circuit.Assumptions (0, word) := entry_valid word valid
  have start : t.decode (0, word) = some (Fmir.Schedule.start (program value)
      [.i32 (Addition32.decode word)] mem) := by
    change decode value mem (0, word) = _
    unfold decode
    rw [ite_eq_left (show (0 : F p) = 0 from rfl)]
    rfl
  obtain ⟨_, rows, final, len, tr, decoded⟩ := sched.trace (0, word) out _ pre start steps
  have finished : Fmir.Schedule.result final ≠ .timeout := by
    intro timeout
    have observed := Fmir.Schedule.Trace.exec (p := program value) tr
    rw [len, timeout] at observed
    rw [exec] at observed
    split at observed <;> contradiction
  exact ⟨rows, final, decoded, len, finished, final, tr, rfl⟩

end Revold.CleanLowering.GuardedBranch
