module

public import Revold.Circuit.ResolveStores

set_option autoImplicit false

namespace Revold.CleanLowering.PrefixBank

/-- The smallest dense prefix containing all four-byte store intervals. -/
@[expose] public def capacity : List (Nat × UInt32) → Nat
  | [] => 0
  | s :: rest => max (s.1 + 4) (capacity rest)

public theorem fits_iff (n : Nat) (stores : List (Nat × UInt32)) :
    StaticStores.fits n stores = true ↔ capacity stores ≤ n := by
  induction stores with
  | nil => simp [capacity, StaticStores.fits]
  | cons s rest ih =>
    change (decide (s.1 + 4 ≤ n) && StaticStores.fits n rest) = true ↔
      max (s.1 + 4) (capacity rest) ≤ n
    rw [Bool.and_eq_true_iff, decide_eq_true_eq, ih, max_le_iff]

@[expose] public def append (a b : ByteArray) : ByteArray := ⟨a.data ++ b.data⟩

private theorem size_append (a b : ByteArray) : (append a b).size = a.size + b.size := by
  exact Array.size_append

private theorem write_append (a b : ByteArray) (addr : Nat) (w : UInt32) (fits : addr + 4 ≤ a.size) :
    Smir.writeU32Le (append a b) addr w = append (Smir.writeU32Le a addr w) b := by
  apply ByteArray.ext
  dsimp only [Smir.writeU32Le, append]
  simp only [Array.set!_eq_setIfInBounds]
  have h0 : addr < a.data.size := by change addr < a.size; omega
  have h1 : addr + 1 < a.data.size := by change addr + 1 < a.size; omega
  have h2 : addr + 2 < a.data.size := by change addr + 2 < a.size; omega
  have h3 : addr + 3 < a.data.size := by change addr + 3 < a.size; omega
  rw [Array.setIfInBounds_append_left h0,
    Array.setIfInBounds_append_left (i := addr + 1) (by simpa only [Array.size_setIfInBounds] using h1),
    Array.setIfInBounds_append_left (i := addr + 2) (by simpa only [Array.size_setIfInBounds] using h2),
    Array.setIfInBounds_append_left (i := addr + 3) (by simpa only [Array.size_setIfInBounds] using h3)]

/-- The untouched suffix does not need channel interactions. -/
public theorem memoryAt_append (a b : ByteArray) (stores : List (Nat × UInt32))
    (fits : capacity stores ≤ a.size) (t : Fin (stores.length + 1)) :
    BankChannel.memoryAt (append a b) stores t = append (BankChannel.memoryAt a stores t) b := by
  induction stores generalizing a with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨addr, w⟩ := s
    have bounds : addr + 4 ≤ a.size ∧ capacity rest ≤ a.size := max_le_iff.mp fits
    refine Fin.cases ?_ (fun i => ?_) t
    · rfl
    · change BankChannel.memoryAt (Smir.writeU32Le (append a b) addr w) rest i =
        append (BankChannel.memoryAt (Smir.writeU32Le a addr w) rest i) b
      rw [write_append _ _ _ _ bounds.1, ih]
      simpa only [Theorems.WordStorage.size_write] using bounds.2

public theorem exec_append (a b : ByteArray) (stores : List (Nat × UInt32))
    (fits : capacity stores ≤ a.size) :
    Fmir.exec (StaticStores.program stores) 1 [] (append a b) =
      match Fmir.exec (StaticStores.program stores) 1 [] a with
      | .ret vals mem => .ret vals (append mem b)
      | other => other := by
  have full : capacity stores ≤ (append a b).size := by rw [size_append]; omega
  rw [StaticStores.exec, StaticStores.exec, ite_eq_left ((fits_iff _ _).mpr full),
    ite_eq_left ((fits_iff _ _).mpr fits), memoryAt_append _ _ _ fits]

@[expose] public def takeBytes (mem : ByteArray) (n : Nat) : ByteArray := ⟨mem.data.extract 0 n⟩

@[expose] public def suffix (mem : ByteArray) (n : Nat) : ByteArray := ⟨mem.data.extract n mem.size⟩

private theorem prefix_size (mem : ByteArray) (n : Nat) (fits : n ≤ mem.size) :
    (takeBytes mem n).size = n := by
  change (mem.data.extract 0 n).size = n
  rw [Array.size_extract_of_le fits, Nat.sub_zero]

private theorem append_split (mem : ByteArray) (n : Nat) (fits : n ≤ mem.size) :
    append (takeBytes mem n) (suffix mem n) = mem := by
  apply ByteArray.ext
  change mem.data.extract 0 n ++ mem.data.extract n mem.size = mem.data
  rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right fits]
  simp

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- Only `width` bytes appear in channel messages. The unchanged suffix is
retained as compile-time data so the observable result is still the full bank. -/
public structure Artifact (p : Nat) [Fact p.Prime] where
  width : Nat
  circuit : Circuit (F p) Unit
  bytes : Vector (Expression (F p)) width
  tail : ByteArray

@[expose] public def Artifact.memory (out : Artifact p) (env : Environment (F p)) : ByteArray :=
  append (DenseBank.decode (out.bytes.map (Expression.eval env))) out.tail

@[expose] public def lower (candidate : Fmir.Program) (mem : ByteArray) : Option (Artifact p) := do
  let stores ← ResolveStores.storesOf candidate
  let n := capacity stores
  if n > mem.size then none else
    let head := takeBytes mem n
    let (c, bytes) ← ResolveStores.lower (ResolveStores.initialBank head) candidate
    some ⟨head.size, c, bytes, suffix mem n⟩

public theorem lower_correct {candidate : Fmir.Program} {mem : ByteArray} {out : Artifact p}
    (lowered : lower candidate mem = some out) (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((out.circuit.operations offset).interactionValues env) ∧
      Fmir.exec candidate 1 [] mem = .ret [] (out.memory env) := by
  unfold lower at lowered
  cases found : ResolveStores.storesOf candidate with
  | none => simp [found] at lowered
  | some stores =>
    let n := capacity stores
    let head := takeBytes mem n
    by_cases fits : n ≤ mem.size
    · have notLarge : ¬capacity stores > mem.size := Nat.not_lt.mpr fits
      cases checked : ResolveStores.lower (ResolveStores.initialBank (p := p) head) candidate with
      | none => simp [found, notLarge, head, n, checked] at lowered
      | some result =>
        obtain ⟨c, bytes⟩ := result
        simp [found, notLarge, head, n, checked] at lowered
        subst out
        obtain ⟨balance, ran⟩ := ResolveStores.lower_correct _ _ checked env offset
        rw [ResolveStores.decode_initialBank, ResolveStores.storesOf_exec found] at ran
        have restored := exec_append head (suffix mem n) stores (by rw [prefix_size mem n fits])
        rw [show append head (suffix mem n) = mem from append_split mem n fits, ran] at restored
        exact ⟨balance, (ResolveStores.storesOf_exec found mem).trans restored⟩
    · simp [found, n, Nat.lt_of_not_ge fits] at lowered

/-- Compile with a checked dense prefix rather than channel messages for
all of linear memory. The original out-of-bounds behavior remains a refusal. -/
@[expose] public def compile (bounds : List Nat) (m : Wasm.Module) (fid : Nat) : Option (Artifact p) := do
  if !m.hasSignature fid ⟨[], []⟩ then none else
    let mi ← m.instantiate
    let (candidate, ticks) ← Theorems.AcyclicPipeline.compile bounds m fid
    if ticks = 1 then lower candidate mi.initialMemory else none

public theorem compile_correct (bounds : List Nat) (m : Wasm.Module) (fid : Nat)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (out : Artifact p)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : compile bounds m fid = some out) (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((out.circuit.operations offset).interactionValues env) ∧
      ∃ exit, Theorems.Reachability.Reaches mi ⟨wf.body.toList, ⟨#[], [], mi.initialMemory⟩⟩ exit ∧
        Theorems.Reachability.ResultMatches exit (.ret [] (out.memory env)) := by
  unfold compile at compiled
  split at compiled
  · contradiction
  rw [instantiated] at compiled
  cases pipeline : Theorems.AcyclicPipeline.compile bounds m fid with
  | none => simp [pipeline] at compiled
  | some pair =>
    obtain ⟨candidate, ticks⟩ := pair
    by_cases ht : ticks = 1
    · subst ticks
      have lowered : lower candidate mi.initialMemory = some out := by simpa [pipeline] using compiled
      obtain ⟨balance, ran⟩ := lower_correct lowered env offset
      have run : Theorems.AcyclicPipeline.run m candidate 1 [] = some (.ret [] (out.memory env)) := by
        rw [Theorems.AcyclicPipeline.run, instantiated]
        exact congrArg some ran
      exact ⟨balance, (Theorems.AcyclicPipeline.compile_equiv bounds m fid wf mi candidate 1 [] _ source
        instantiated pipeline).mp run⟩
    · simp [pipeline, ht] at compiled

end Revold.CleanLowering.PrefixBank
