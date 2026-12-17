import Revold.Circuit.ClosedAddition32
import Revold.Circuit.Branch32
import Revold.Circuit.PrefixBank
import Revold.Circuit.GuardedBranch
import Revold.Circuit.GuardedStore
import Revold.Circuit.DynamicLoad
import Revold.Circuit.DynamicMemory
import Clean.Circuit.WitnessGeneration

set_option autoImplicit false

namespace Revold.CleanLowering.Regression

local instance : Fact (p1009 > 512) := ⟨by decide⟩

private def inputs : Gadgets.Addition32.Inputs (F p1009) :=
  ⟨U32.fromUInt32 0xffffffff, U32.fromUInt32 2⟩

example : Addition32.Spec inputs (U32.fromUInt32 1) := by
  refine ⟨U32.fromUInt32_normalized 1, ?_⟩
  intro mem
  change Revold.Fmir.exec Addition32.program 1
    [.i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 0xffffffff)),
     .i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 2))] mem =
    .ret [.i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 1))] mem
  rw [Addition32.decode_encode, Addition32.decode_encode, Addition32.decode_encode, Addition32.exec]
  rfl

#guard (Addition32.lower (p := p1009) Addition32.program).isSome

-- An extra arm cannot be silently discarded by the circuit selector.
#guard (Addition32.lower (p := p1009)
  { Addition32.program with arms := Addition32.program.arms.push ⟨[], #[], .ret []⟩ }).isNone

private def source (op : Wasm.BinOp) : Wasm.Module :=
  { types := #[⟨[], [.i32]⟩]
    funcs := #[⟨0, #[.i32Const 0xffffffff, .i32Const 2, .i32Bin op]⟩]
    tables := #[], elems := #[], memory := ⟨0, none⟩, globals := #[] }

-- Exercise the actual Wasm frontend, fuel checker, and circuit selector.
#guard (ClosedAddition32.compile (p := p1009) [] (source .add) 0).isSome
#guard (ClosedAddition32.compile (p := p1009) [] (source .sub) 0).isNone
#guard (ClosedAddition32.compile (p := p1009) [] (source .add) 1).isNone
-- Even a memory-free body needs a valid initialized module.
#guard (ClosedAddition32.compile (p := p1009) []
  { (source .add) with data := #[⟨0, #[42], true⟩] } 0).isNone
#guard (ClosedAddition32.compile (p := p1009) []
  { (source .add) with types := #[⟨[.i32], [.i32]⟩] } 0).isNone
#guard (ClosedAddition32.compile (p := p1009) []
  { (source .add) with types := #[⟨[], [.i64]⟩] } 0).isNone

-- Lower actual Wasm, generate its Clean witness, and decode the output.
private def compiledSum : Option UInt32 := do
  let c ← ClosedAddition32.compile (p := p1009) [] (source .add) 0
  let hint := ProverHint.empty (F p1009)
  let env := ProverEnvironment.fromArray ((c.main ()).witgen hint) (fun _ _ => #[]) hint
  return Addition32.decode (eval env.toEnvironment (c.output () 0))

#guard compiledSum == some 1

example : (ClosedAddition32.circuit (p := p1009) 0xffffffff 2).Spec () (U32.fromUInt32 1) := by
  change (U32.fromUInt32 (p := p1009) 1).Normalized ∧
    Addition32.decode (U32.fromUInt32 (p := p1009) 1) = (0xffffffff : UInt32) + 2
  refine ⟨U32.fromUInt32_normalized 1, ?_⟩
  rw [Addition32.decode_encode]
  rfl

#guard (Branch32.lower (p := p1009) (Branch32.program 17 9)).isSome
#guard (Branch32.lower (p := p1009) (Branch32.program 17 9 |>.arms.set! 0
  ⟨[], #[], .branch 0 2 [] 1 []⟩ |> fun arms => { Branch32.program 17 9 with arms })).isNone

example : (Branch32.select (p := p1009) 17 9).Spec (U32.fromUInt32 0) (U32.fromUInt32 9) := by
  change U32.fromUInt32 (p := p1009) 9 = U32.fromUInt32
    (if Addition32.decode (U32.fromUInt32 (p := p1009) 0) = 0 then 9 else 17)
  rw [Addition32.decode_encode, ite_eq_left (show (0 : UInt32) = 0 from rfl)]

-- A selector with its low byte zero must still select the nonzero arm.
example : (Branch32.select (p := p1009) 17 9).Spec (U32.fromUInt32 256) (U32.fromUInt32 17) := by
  change U32.fromUInt32 (p := p1009) 17 = U32.fromUInt32
    (if Addition32.decode (U32.fromUInt32 (p := p1009) 256) = 0 then 9 else 17)
  rw [Addition32.decode_encode, ite_eq_right (by decide : (256 : UInt32) ≠ 0)]

#guard (WordStorage.lower (p := p1009) WordStorage.program 4).isSome
#guard (WordStorage.lower (p := p1009) WordStorage.program 3).isNone
#guard (WordStorage.lower (p := p1009) WordStorage.program 8).isNone

-- The read sees the stored word, not the initial nonzero bytes.
#guard match Fmir.exec WordStorage.program 1 [.i32 0x12345678] ⟨#[9, 8, 7, 6]⟩ with
  | .ret [.i32 0x12345678] mem => mem.data == #[0x78, 0x56, 0x34, 0x12]
  | _ => false

#guard match Fmir.exec WordStorage.program 1 [.i32 0x12345678] ⟨#[9, 8, 7]⟩ with
  | .trap .outOfBounds => true
  | _ => false

#guard (DenseBank.lower (p := p1009) 8 (DenseBank.program 1)).isSome
#guard (DenseBank.lower (p := p1009) 8 (DenseBank.program 4)).isSome
#guard (DenseBank.lower (p := p1009) 8 (DenseBank.program 5)).isNone
#guard (DenseBank.lower (p := p1009) 8 WordStorage.program).isSome

-- An unaligned store leaves every byte outside its interval unchanged.
#guard match Fmir.exec (DenseBank.program 1) 1 [.i32 0x12345678] ⟨#[9, 8, 7, 6, 5, 4, 3, 2]⟩ with
  | .ret [.i32 0x12345678] mem => mem.data == #[9, 0x78, 0x56, 0x34, 0x12, 4, 3, 2]
  | _ => false

#guard (DenseBank.lower (p := p1009) 8
  ⟨0, 3, #[⟨[], #[.const32 0 1, .store 1 1 0, .load 2 1 2], .ret [2]⟩]⟩).isNone

-- Exercise actual Clean witness generation, including the finished-state ticks.
private def guardedResult (x : UInt32) (ticks : Nat) : Option Smir.Res :=
  let mem : ByteArray := ⟨#[9, 7]⟩
  let c := GuardedBranch.scheduled (p := p1009) 17 mem ticks
  let input := ProvableType.const (M := U32) (U32.fromUInt32 (p := p1009) x)
  let hint := ProverHint.empty (F p1009)
  let env := ProverEnvironment.fromArray ((c.main input).witgen hint) (fun _ _ => #[]) hint
  let out := eval env.toEnvironment (c.output input 0)
  (GuardedBranch.decode 17 mem out).map Fmir.Schedule.result

#guard match guardedResult 256 5 with
  | some (.ret [.i32 17] mem) => mem.data == #[9, 7]
  | _ => false

#guard match guardedResult 0 5 with
  | some (.trap .divByZero) => true
  | _ => false

#guard match guardedResult 256 1 with
  | some .timeout => true
  | _ => false

private def channelBank : Vector (Expression (F p1009)) 6 :=
  #v[9, 8, 7, 6, 5, 4]

private def channelWord : U32 (Expression (F p1009)) := ⟨0x78, 0x56, 0x34, 0x12⟩

private def channelEnv : Environment (F p1009) :=
  (ProverEnvironment.fromArray #[] (fun _ _ => #[]) (ProverHint.empty (F p1009))).toEnvironment

private def channelAccepts (oldClaim newClaim : Vector (Expression (F p1009)) 6) : Prop :=
  (Balance.multiset (F := F p1009)).Balanced
    (((BankChannel.main 1 channelBank channelWord oldClaim newClaim).operations 0).interactionValues channelEnv)

-- The correct unaligned snapshot balances against the actual Clean messages.
example : channelAccepts channelBank #v[9, 0x78, 0x56, 0x34, 0x12, 4] := by
  apply (BankChannel.balance_iff (by decide : 4 * 6 < p1009) _ _ _ _ _ _ _).mpr
  refine ⟨rfl, ?_⟩
  apply Vector.ext
  intro i hi
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DenseBank.write, channelBank, channelWord, U32.map, circuit_norm]

-- A stale read cannot use the identical byte supplied by the old version.
example : ¬channelAccepts channelBank channelBank := by
  intro h
  have eq := ((BankChannel.balance_iff (by decide : 4 * 6 < p1009) _ _ _ _ _ _ _).mp h).2
  have byte := congrArg (fun bank : Vector (F p1009) 6 => bank[1]) eq
  have old : (Vector.map (Expression.eval channelEnv) channelBank)[1] = (8 : F p1009) := by
    simp [channelBank, circuit_norm]
  have new : (DenseBank.write (channelBank.map (Expression.eval channelEnv)) 1
    (channelWord.map (Expression.eval channelEnv)))[1] = (0x78 : F p1009) := by
    simp [DenseBank.write, channelWord, U32.map, circuit_norm]
  exact (by decide : (8 : F p1009) ≠ 0x78) (old.symm.trans (byte.trans new))

private abbrev overlappingStores : List (Nat × U32 (Expression (F p1009))) :=
  [(1, channelWord), (2, ⟨0xef, 0xcd, 0xab, 0x90⟩)]

private def expectedSnapshots (t : Fin 3) : Vector (Expression (F p1009)) 6 :=
  if t = 0 then channelBank
  else if t = 1 then #v[9, 0x78, 0x56, 0x34, 0x12, 4]
  else #v[9, 0x78, 0xef, 0xcd, 0xab, 0x90]

private theorem newestSnapshot : BankChannel.snapshots channelBank overlappingStores 2 =
    DenseBank.write (DenseBank.write channelBank 1 channelWord) 2 ⟨0xef, 0xcd, 0xab, 0x90⟩ := rfl

private def timelineAccepts (claim : Fin 3 → Vector (Expression (F p1009)) 6) : Prop :=
  (Balance.multiset (F := F p1009)).Balanced
    (Operations.interactionValues
      ((BankChannel.timeline (BankChannel.snapshots channelBank overlappingStores) claim).operations 0) channelEnv)

-- The second store overwrites the three overlapping bytes and preserves byte 1.
example : timelineAccepts expectedSnapshots := by
  apply (BankChannel.timeline_iff (by decide : 3 ≤ p1009) (by decide : 6 ≤ p1009)
    (by decide : 2 * (3 * 6) < p1009) _ _ _ _).mpr
  intro t
  apply Vector.ext
  intro i hi
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have e0 : BankChannel.snapshots channelBank overlappingStores 0 = channelBank := rfl
  have e1 : BankChannel.snapshots channelBank overlappingStores 1 = DenseBank.write channelBank 1 channelWord := rfl
  have choices : t = 0 ∨ t = 1 ∨ t = 2 := by
    have small := t.isLt
    have values : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases values with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases choices with rfl | rfl | rfl
  · rw [e0]
    simp [expectedSnapshots]
  · rw [e1]
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [expectedSnapshots, channelBank, channelWord, DenseBank.write, circuit_norm]
  · rw [newestSnapshot]
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [expectedSnapshots, channelBank, channelWord, DenseBank.write, circuit_norm]

-- Reading from address 1 after the second store crosses both writes.
private def snapshotWord (epoch : Fin 3) : UInt32 :=
  let bank := BankChannel.snapshots channelBank overlappingStores epoch
  Addition32.decode ((DenseBank.read bank 1 (by decide)).map (Expression.eval channelEnv))

#guard snapshotWord 0 == 0x05060708
#guard snapshotWord 1 == 0x12345678
#guard snapshotWord 2 == 0xabcdef78

-- Replaying epoch 1 as epoch 2 fails, even though both are legitimate snapshots.
example : ¬timelineAccepts (fun t => expectedSnapshots (if t = 2 then 1 else t)) := by
  intro h
  have eq := (BankChannel.timeline_iff (by decide : 3 ≤ p1009) (by decide : 6 ≤ p1009)
    (by decide : 2 * (3 * 6) < p1009) _ _ _ _).mp h (2 : Fin 3)
  have byte := congrArg (fun bank : Vector (F p1009) 6 => bank[2]) eq
  have neq : (0x56 : F p1009) ≠ 0xef := by decide
  apply neq
  rw [newestSnapshot] at byte
  simpa [expectedSnapshots, channelBank, DenseBank.write, circuit_norm] using byte

-- The whole word must fit. Shrinking the bank by one byte makes the second
-- store trap, even though its starting address and first three bytes fit.
private def staticStores : List (Nat × UInt32) := [(1, 0x12345678), (2, 0x90abcdef)]

#guard StaticStores.fits 6 staticStores
#guard !StaticStores.fits 5 staticStores
#guard (StaticStores.lower channelBank staticStores expectedSnapshots).isSome
#guard (StaticStores.lower (#v[9, 8, 7, 6, 5] : Vector (Expression (F p1009)) 5) staticStores
  (fun _ => #v[0, 0, 0, 0, 0])).isNone
#guard match Fmir.exec (StaticStores.program staticStores) 1 [] ⟨#[9, 8, 7, 6, 5, 4]⟩ with
  | .ret [] mem => mem.data == #[9, 0x78, 0xef, 0xcd, 0xab, 0x90]
  | _ => false
#guard match Fmir.exec (StaticStores.program staticStores) 1 [] ⟨#[9, 8, 7, 6, 5]⟩ with
  | .trap .outOfBounds => true
  | _ => false

private def loweredStoreBytes : Option ByteArray := do
  let (_, bank) ← StaticStores.lowerProgram channelBank (StaticStores.program staticStores)
  some (DenseBank.decode (bank.map (Expression.eval channelEnv)))

#guard (loweredStoreBytes.map ByteArray.data) == some #[9, 0x78, 0xef, 0xcd, 0xab, 0x90]

-- Refuse a similar program whose return or memory operands change.
#guard (StaticStores.lowerProgram channelBank
  { StaticStores.program staticStores with arms := #[⟨[], (StaticStores.ops staticStores).toArray, .ret [1]⟩] }).isNone
#guard (StaticStores.lowerProgram channelBank
  ⟨0, 2, #[⟨[], #[.const32 0x12345678 1, .store 1 1 0], .ret []⟩]⟩).isNone

-- Compile actual Wasm. The frontend allocates different slots for each
-- constant; slot numbers are not part of the constant-store pattern.
private def storeSource (offset : Nat) : Wasm.Module :=
  { types := #[⟨[], []⟩]
    funcs := #[⟨0, #[.i32Const 1, .i32Const 0x12345678, .i32Store offset,
      .i32Const 2, .i32Const 0x90abcdef, .i32Store 0]⟩]
    tables := #[], elems := #[], memory := ⟨1, none⟩, globals := #[]
    data := #[⟨0, #[9, 8, 7, 6, 5, 4], true⟩] }

private def compiledStoreBytes (offset : Nat) : Option (Array UInt8) := do
  let artifact ← ResolveStores.compile (p := pBabybear) [] (storeSource offset) 0
  let hint := ProverHint.empty (F pBabybear)
  let env := (ProverEnvironment.fromArray #[] (fun _ _ => #[]) hint).toEnvironment
  let bank := DenseBank.decode (artifact.2.2.map (Expression.eval env))
  some (bank.data.extract 0 7)

#guard compiledStoreBytes 0 == some #[9, 0x78, 0xef, 0xcd, 0xab, 0x90, 0]
#guard (compiledStoreBytes 65532).isNone
#guard (ResolveStores.compile (p := pBabybear) []
  { (storeSource 0) with types := #[⟨[.i32], []⟩] } 0).isNone
#guard (ResolveStores.compile (p := pBabybear) []
  { (storeSource 0) with types := #[⟨[], [.i32]⟩] } 0).isNone

-- The six-byte prefix fits even in the small field. An active data byte
-- outside that prefix is still part of the observable final memory.
private def prefixSource : Wasm.Module :=
  { (storeSource 0) with data := (storeSource 0).data.push ⟨65000, #[42], true⟩ }

private def prefixResult : Option (Nat × Nat × Array UInt8 × UInt8) := do
  let artifact ← PrefixBank.compile (p := p1009) [] prefixSource 0
  let bytes := artifact.memory channelEnv
  some (artifact.width, bytes.size, bytes.data.extract 0 7, bytes.get! 65000)

#guard prefixResult == some (6, 65536, #[9, 0x78, 0xef, 0xcd, 0xab, 0x90, 0], 42)
#guard (PrefixBank.compile (p := pBabybear) [] (storeSource 65532) 0).isNone
-- This range fits in source memory but is too wide for the small field.
#guard (PrefixBank.compile (p := p1009) [] (storeSource 65531) 0).isNone

private def guardedBank (guard : UInt32) : Option (Array UInt8) := do
  let c ← GuardedStore.lower (p := p1009) 6 (GuardedStore.program 1)
  let input : GuardedStore.Ports 6 (F p1009) :=
    (U32.fromUInt32 guard, #v[9, 8, 7, 6, 5, 4], U32.fromUInt32 0x12345678)
  let hint := ProverHint.empty (F p1009)
  let env := CompiledClock.witgenInput c hint input
  let vars : Var (GuardedStore.Ports 6) (F p1009) := varFromOffset (GuardedStore.Ports 6) 0
  return (DenseBank.decode (eval env.toEnvironment (c.output vars (size (GuardedStore.Ports 6))))).data

#guard guardedBank 0 == some #[9, 8, 7, 6, 5, 4]
#guard guardedBank 256 == some #[9, 0x78, 0x56, 0x34, 0x12, 4]
#guard (GuardedStore.lower (p := p1009) 6 (GuardedStore.program 3)).isNone
#guard (GuardedStore.lower (p := p1009) 6
  { GuardedStore.program 1 with
    arms := (GuardedStore.program 1).arms.set! 2 ⟨[], #[.store 1 2 1], .ret []⟩ }).isNone

-- An invalid static address traps only when the store arm runs.
#guard match Fmir.exec (GuardedStore.program 3) 2 [.i32 0, .i32 17] ⟨#[9, 8, 7, 6, 5, 4]⟩ with
  | .ret [] mem => mem.data == #[9, 8, 7, 6, 5, 4]
  | _ => false
#guard match Fmir.exec (GuardedStore.program 3) 2 [.i32 256, .i32 17] ⟨#[9, 8, 7, 6, 5, 4]⟩ with
  | .trap .outOfBounds => true
  | _ => false

private def zeroGuardCircuit : FormalCircuit (F p1009) (GuardedStore.Ports 6) (fields 6) :=
  GuardedStore.circuit 6 1

private def zeroGuardVars : Var (GuardedStore.Ports 6) (F p1009) :=
  (ProvableType.const (M := U32) (U32.fromUInt32 0), channelBank, channelWord)

private def zeroGuardEnv : Environment (F p1009) :=
  let hint := ProverHint.empty (F p1009)
  (ProverEnvironment.fromArray ((zeroGuardCircuit.main zeroGuardVars).witgen hint)
    (fun _ _ => #[]) hint).toEnvironment

private def zeroGuardBalance (claim : Fin 2 → Vector (Expression (F p1009)) 6) : Prop :=
  (Balance.multiset (F := F p1009)).Balanced
    (((GuardedStore.publish zeroGuardCircuit zeroGuardVars 0 claim).operations 0).interactionValues zeroGuardEnv)

example : zeroGuardBalance (GuardedStore.publishedBanks zeroGuardCircuit zeroGuardVars 0) := by
  apply (GuardedStore.publish_iff _ _ _ _ _ _ (by decide) (by decide)).mpr
  intro t
  rfl

-- Claiming a byte written by the inactive arm cannot balance against the
-- actual output of the zero-guard circuit.
example : ¬zeroGuardBalance (fun t => if t = 0 then channelBank else expectedSnapshots 1) := by
  intro accepted
  have h := (GuardedStore.publish_iff _ _ _ _ _ _ (by decide) (by decide)).mp accepted (1 : Fin 2)
  have byte := congrArg (fun bank : Vector (F p1009) 6 => bank[1].val) h
  have different : ((expectedSnapshots 1).map (Expression.eval zeroGuardEnv))[1].val ≠
      ((GuardedStore.publishedBanks zeroGuardCircuit zeroGuardVars 0 1).map
        (Expression.eval zeroGuardEnv))[1].val := by
    native_decide
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at byte
  exact different byte

private def loadedWord (n : Nat) (bank : Vector (F p1009) n) (base : UInt32) (offset : Nat) :
    Option (Bool × UInt32) := do
  let c ← DynamicLoad.lower (p := p1009) n (DynamicLoad.program offset)
  let input : DynamicLoad.Ports n (F p1009) := (U32.fromUInt32 base, bank)
  let env := CompiledClock.witgenInput c (ProverHint.empty (F p1009)) input
  let vars : Var (DynamicLoad.Ports n) (F p1009) := varFromOffset (DynamicLoad.Ports n) 0
  let out := eval env.toEnvironment (c.output vars (size (DynamicLoad.Ports n)))
  return (out.1 == 1, Addition32.decode out.2)

-- Address 2 is the last valid start. Address 3 has only three bytes left.
#guard loadedWord 6 #v[9, 8, 7, 6, 5, 4] 1 1 == some (true, 0x04050607)
#guard loadedWord 6 #v[9, 8, 7, 6, 5, 4] 3 0 == some (false, 0)
-- A zero word is a successful load, not the failure sentinel.
#guard loadedWord 4 #v[0, 0, 0, 0] 0 0 == some (true, 0)
#guard loadedWord 0 #v[] 0 0 == some (false, 0)
-- Field residues and wrapping effective addresses would both select byte 0 here.
#guard loadedWord 6 #v[9, 8, 7, 6, 5, 4] 1009 0 == some (false, 0)
#guard loadedWord 6 #v[9, 8, 7, 6, 5, 4] 0xffffffff 1 == some (false, 0)
#guard (DynamicLoad.lower (p := p1009) (2^32) (DynamicLoad.program 0)).isNone
#guard (DynamicLoad.lower (p := p1009) 6
  ⟨0, 2, #[⟨[], #[.load 0 0 1], .ret [0]⟩]⟩).isNone

private def storedBank (base : UInt32) (offset : Nat) : Option (Bool × Array UInt8) := do
  let c ← DynamicStore.lower (p := p1009) 6 (DynamicStore.program offset)
  let input : DynamicStore.Ports 6 (F p1009) :=
    (U32.fromUInt32 base, #v[9, 8, 7, 6, 5, 4], U32.fromUInt32 0x12345678)
  let env := CompiledClock.witgenInput c (ProverHint.empty (F p1009)) input
  let vars : Var (DynamicStore.Ports 6) (F p1009) := varFromOffset (DynamicStore.Ports 6) 0
  let out := eval env.toEnvironment (c.output vars (size (DynamicStore.Ports 6)))
  return (out.1 == 1, (DenseBank.decode out.2).data)

#guard storedBank 1 0 == some (true, #[9, 0x78, 0x56, 0x34, 0x12, 4])
#guard storedBank 1 1 == some (true, #[9, 8, 0x78, 0x56, 0x34, 0x12])
-- The last three bytes must not change on an out-of-bounds store.
#guard storedBank 3 0 == some (false, #[9, 8, 7, 6, 5, 4])
#guard storedBank 1009 0 == some (false, #[9, 8, 7, 6, 5, 4])
#guard storedBank 0xffffffff 1 == some (false, #[9, 8, 7, 6, 5, 4])
#guard (DynamicStore.lower (p := p1009) 6
  ⟨0, 2, #[⟨[], #[.store 0 1 0], .ret []⟩]⟩).isNone

private def storeThenLoad (storeBase loadBase : UInt32) : Option (Bool × Bool × UInt32 × Array UInt8) := do
  let (store, load) ← DynamicMemory.lower (p := p1009) 6 (DynamicMemory.program 0 0)
  let storeVars : Var (DynamicStore.Ports 6) (F p1009) :=
    (ProvableType.const (M := U32) (U32.fromUInt32 storeBase), channelBank, channelWord)
  let loadAddress := ProvableType.const (M := U32) (U32.fromUInt32 loadBase)
  let claims := DynamicMemory.banks channelBank (store.output storeVars 0).2
  let circuit := DynamicMemory.assemble store load storeVars loadAddress claims
  let hint := ProverHint.empty (F p1009)
  let env := (ProverEnvironment.fromArray (circuit.witgen hint) (fun _ _ => #[]) hint).toEnvironment
  let ops := circuit.operations 0
  if !ops.lookups.isEmpty || !(ops.constraints.all fun e => Expression.eval env e == 0) then none else
  let (storeBit, result, final) := circuit.output 0
  return (Expression.eval env storeBit == 1, Expression.eval env result.1 == 1,
    Addition32.decode (eval env result.2), (DenseBank.decode (final.map (Expression.eval env))).data)

-- The assembled load crosses the write boundary and sees one untouched byte.
#guard storeThenLoad 1 2 == some (true, true, 0x04123456, #[9, 0x78, 0x56, 0x34, 0x12, 4])
-- A successful speculative load cannot erase a prior store failure.
#guard storeThenLoad 3 1 == some (false, true, 0x05060708, #[9, 8, 7, 6, 5, 4])
#guard storeThenLoad 1 3 == some (true, false, 0, #[9, 0x78, 0x56, 0x34, 0x12, 4])
#guard (DynamicMemory.lower (p := p1009) 253 (DynamicMemory.program 0 0)).isNone
#guard (DynamicMemory.lower (p := p1009) 6
  ⟨0, 4, #[⟨[], #[.store 0 0 1, .load 0 2 3], .ret [1]⟩]⟩).isNone

end Revold.CleanLowering.Regression
