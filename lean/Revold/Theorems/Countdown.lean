module

public import Revold.Theorems.BoundedPipeline

set_option autoImplicit false

namespace Revold.Theorems.Countdown

open Smir

/-- A cyclic CFG with a loop parameter and no loop metadata. -/
@[expose] public def fn : Func :=
  { signature := ⟨[.i32], [.i32]⟩, nVals := 3, entry := 0, loopBounds := []
    blocks := #[⟨[(0, .i32)], #[], .brIf 0 1 [] 2 []⟩,
                ⟨[], #[.const32 1 1, .bin .sub 0 1 2], .jmp 0 [2]⟩,
                ⟨[], #[], .ret [0]⟩] }

private def frame (n : UInt32) (x y : Value) (mem : ByteArray) : St :=
  ⟨#[.i32 n, x, y], mem⟩

private def counter (st : St) : Nat :=
  match st.env[0]? with
  | some (Value.i32 n) => n.toNat
  | _ => 0

private def rank (pc : BlockId) (st : St) : Nat :=
  if pc = 0 then 2 * counter st + 1 else if pc = 1 then 2 * counter st else 0

private inductive Valid : BlockId → St → Prop where
  | header (n : UInt32) (x y : Value) (mem : ByteArray) : Valid 0 (frame n x y mem)
  | body (n : UInt32) (x y : Value) (mem : ByteArray) : n ≠ 0 → Valid 1 (frame n x y mem)
  | exit (x y : Value) (mem : ByteArray) : Valid 2 (frame 0 x y mem)

private theorem headerVisit (n : UInt32) (x y : Value) (mem : ByteArray) :
    TargetFuel.visit fn.blocks 0 (frame n x y mem) =
      some (.next (if n = 0 then 2 else 1) (frame n x y mem)) := by
  change some (if n != 0 then TargetFuel.jump fn.blocks 1 [] (frame n x y mem)
    else TargetFuel.jump fn.blocks 2 [] (frame n x y mem)) = _
  by_cases h : n = 0 <;> simp [h, bne_iff_ne] <;> rfl

private theorem bodyVisit (n : UInt32) (x y : Value) (mem : ByteArray) :
    TargetFuel.visit fn.blocks 1 (frame n x y mem) = some (.next 0 (frame (n - 1) (.i32 1) (.i32 (n - 1)) mem)) := by
  rfl

private theorem exitVisit (x y : Value) (mem : ByteArray) :
    TargetFuel.visit fn.blocks 2 (frame 0 x y mem) = some (.ret [.i32 0] mem) := by
  rfl

private theorem counter_frame (n : UInt32) (x y : Value) (mem : ByteArray) :
    counter (frame n x y mem) = n.toNat := rfl

private theorem decreases : TargetFuel.Ranked fn.blocks Valid rank := by
  constructor
  · intro pc st h
    cases h with
    | header n x y mem => exact ⟨_, headerVisit n x y mem⟩
    | body n x y mem _ => exact ⟨_, bodyVisit n x y mem⟩
    | exit x y mem => exact ⟨_, exitVisit x y mem⟩
  · intro pc st dst next h edge
    cases h with
    | header n x y mem =>
      rw [headerVisit] at edge
      by_cases hz : n = 0
      · subst n
        simp only [ite_true] at edge
        cases edge
        exact ⟨.exit x y mem, by simp [rank, counter_frame]⟩
      · simp only [hz, ite_false] at edge
        cases edge
        exact ⟨.body n x y mem hz, by simp [rank, counter_frame]⟩
    | body n x y mem nz =>
      rw [bodyVisit] at edge
      cases edge
      refine ⟨.header _ _ _ _, ?_⟩
      have pos : 0 < n.toNat := by
        have ne : n.toNat ≠ 0 := fun h => nz (UInt32.toNat_inj.mp h)
        omega
      have le : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ n.toNat; omega)
      simp [rank, counter_frame, UInt32.toNat_sub_of_le n 1 le]
      omega
    | exit x y mem =>
      rw [exitVisit] at edge
      cases edge

/-- On inputs up to `limit`, at most `2 * limit + 2` ticks suffice. The
same certificate holds for every starting memory. -/
public def budget (limit : Nat) : BoundedPipeline.Budget fn (2 * limit + 2)
    (fun args _ => ∃ n : UInt32, args = [.i32 n] ∧ n.toNat ≤ limit) where
  invariant := Valid
  rank := rank
  decreasing := decreases
  entryBound := by
    rintro args mem ⟨n, rfl, le⟩
    change Valid 0 (frame n (.i32 0) (.i32 0) mem) ∧ rank 0 (frame n (.i32 0) (.i32 0) mem) + 1 ≤ _
    refine ⟨.header n _ _ mem, ?_⟩
    simp [rank, counter_frame]
    omega

private theorem run_countdown (n : UInt32) (x y : Value) (mem : ByteArray)
    (funcs : Array Func) (extra : Nat) :
    execBlock fn.blocks funcs (4 * n.toNat + 4 + extra) 0 (frame n x y mem) =
      .ret [.i32 0] mem := by
  generalize hn : n.toNat = k
  induction k using Nat.strongRecOn generalizing n x y with
  | ind k ih =>
    by_cases hz : n = 0
    · subst n
      have head := headerVisit 0 x y mem
      simp only [ite_true] at head
      have hf : 4 * k + 4 + extra = (extra + 2) + 2 := by
        change 0 = k at hn
        omega
      rw [hf, TargetFuel.visit_exec _ _ _ _ _ _ head, TargetFuel.Visit.resume]
      exact TargetFuel.visit_exec _ _ _ _ _ _ (exitVisit x y mem)
    · have head := headerVisit n x y mem
      simp only [hz, ite_false] at head
      have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun h => hz (UInt32.toNat_inj.mp h))
      have le : (1 : UInt32) ≤ n := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ n.toNat; omega)
      have sub : (n - 1).toNat = k - 1 := by
        rw [UInt32.toNat_sub_of_le n 1 le, hn]
        rfl
      have hf : 4 * k + 4 + extra = ((4 * (k - 1) + 4 + extra) + 2) + 2 := by omega
      rw [hf, TargetFuel.visit_exec _ _ _ _ _ _ head, TargetFuel.Visit.resume,
        TargetFuel.visit_exec _ _ _ _ _ _ (bodyVisit n x y mem), TargetFuel.Visit.resume]
      exact ih (k - 1) (by omega) (n - 1) (.i32 1) (.i32 (n - 1)) sub

/-- The countdown returns zero and leaves memory unchanged, including at
its uniform certified budget for a limit larger than the actual input. -/
public theorem exec (limit : Nat) (n : UInt32) (admitted : n.toNat ≤ limit)
    (mem : ByteArray) : execFunc #[fn] 0 (2 * (2 * limit + 2)) [.i32 n] mem = .ret [.i32 0] mem := by
  rw [Func.execFunc_entry _ _ _ _ _ _ (by rfl)]
  change execBlock fn.blocks #[fn] (2 * (2 * limit + 2)) 0 (frame n (.i32 0) (.i32 0) mem) = _
  have hf : 2 * (2 * limit + 2) = 4 * n.toNat + 4 + 4 * (limit - n.toNat) := by omega
  rw [hf]
  exact run_countdown n _ _ mem _ _

/-- The lowered cyclic dispatcher uses the certified tick count directly. -/
public theorem exec_lowered (p : Fmir.Program) (lowered : Fmir.FromSmir.lower fn = some p)
    (limit : Nat) (n : UInt32) (admitted : n.toNat ≤ limit) (mem : ByteArray) :
    Fmir.exec p (2 * limit + 2) [.i32 n] mem = .ret [.i32 0] mem := by
  rw [Flatten.lower_exec fn p lowered #[fn] 0 rfl]
  exact exec limit n admitted mem

end Revold.Theorems.Countdown
