module

public import Revold.Circuit.StaticStores

set_option autoImplicit false

namespace Revold.CleanLowering.ResolveStores

open Revold.Theorems

/-- Interpret constant definitions at compile time and resolve each store's
base and value. No runtime argument or memory contents enter this analysis. -/
@[expose] public def resolve (env : Array UInt32) : List Smir.Instr → Option (List (Nat × UInt32))
  | [] => some []
  | .const32 x dst :: rest => resolve (env.set! dst x) rest
  | .store offset addr src :: rest => do
    let base ← env[addr]?
    let word ← env[src]?
    let tail ← resolve env rest
    some ((base.toNat + offset, word) :: tail)
  | _ => none

private theorem map_set (env : Array UInt32) (i : Nat) (v : UInt32) :
    (env.set! i v).map Smir.Value.i32 = (env.map Smir.Value.i32).set! i (.i32 v) := by
  simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]

/-- The analysis computes precisely the executed updates, and computes an
out-of-bounds trap using the same unwrapped effective offset as SMIR. -/
public theorem resolve_exec (env : Array UInt32) (body : List Smir.Instr)
    (stores : List (Nat × UInt32)) (found : resolve env body = some stores) (mem : ByteArray) :
    (StraightLine.execFrom ⟨env.map Smir.Value.i32, mem⟩ body).map Smir.St.mem =
      if StaticStores.fits mem.size stores then
        Except.ok (BankChannel.memoryAt mem stores (Fin.last stores.length))
      else Except.error .outOfBounds := by
  induction body generalizing env stores mem with
  | nil =>
    change some [] = some stores at found
    cases found
    rfl
  | cons op rest ih =>
    cases op with
    | const32 x dst =>
      change resolve (env.set! dst x) rest = some stores at found
      simp only [StraightLine.execFrom, Smir.stepInstr, ← map_set]
      exact ih _ _ found mem
    | store offset addr src =>
      cases hAddr : env[addr]? with
      | none => simp [resolve, hAddr] at found
      | some base =>
        cases hSrc : env[src]? with
        | none => simp [resolve, hAddr, hSrc] at found
        | some word =>
          cases hTail : resolve env rest with
          | none => simp [resolve, hAddr, hSrc, hTail] at found
          | some tail =>
            have eq : stores = (base.toNat + offset, word) :: tail := by
              simpa [resolve, hAddr, hSrc, hTail] using found.symm
            subst stores
            simp only [StraightLine.execFrom, Smir.stepInstr, Array.getElem?_map, hAddr, hSrc,
              Option.map_some, StaticStores.fits, List.all_cons]
            by_cases fits : base.toNat + offset + 4 ≤ mem.size
            · simp only [fits, ite_true, decide_true, Bool.true_and]
              change (StraightLine.execFrom ⟨env.map Smir.Value.i32, _⟩ rest).map Smir.St.mem = _
              rw [ih _ _ hTail, WordStorage.size_write]
              rfl
            · simp only [fits, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]
              rfl
    | _ => simp [resolve] at found

/-- Accept only a closed single arm that returns no values. Any unresolved
instruction or memory operand is a refusal. -/
@[expose] public def storesOf (candidate : Fmir.Program) : Option (List (Nat × UInt32)) :=
  match candidate.entry, candidate.arms.toList with
  | 0, [⟨[], body, .ret []⟩] => resolve (List.replicate candidate.nVals 0).toArray body.toList
  | _, _ => none

private theorem exec_of_arm {slots : Nat} {body : Array Smir.Instr} {stores : List (Nat × UInt32)}
    (found : resolve (List.replicate slots 0).toArray body.toList = some stores) (mem : ByteArray) :
    Fmir.exec ⟨0, slots, #[⟨[], body, .ret []⟩]⟩ 1 [] mem = Fmir.exec (StaticStores.program stores) 1 [] mem := by
  let env : Array UInt32 := (List.replicate slots 0).toArray
  let st : Smir.St := ⟨env.map Smir.Value.i32, mem⟩
  let prog : Fmir.Program := ⟨0, slots, #[⟨[], body, .ret []⟩]⟩
  have initial : (List.replicate slots (Smir.Value.i32 0)).toArray = env.map Smir.Value.i32 := by
    apply Array.ext
    · simp [env]
    · intro i hi hj
      simp [env]
  change Fmir.run prog.arms 1 0 ⟨(List.replicate slots (.i32 0)).toArray, mem⟩ = _
  rw [initial, Fmir.run, StaticStores.exec]
  have step : Fmir.step prog.arms 0 st =
      if StaticStores.fits mem.size stores then
        Fmir.Step.ret [] (BankChannel.memoryAt mem stores (Fin.last stores.length))
      else Fmir.Step.trap .outOfBounds := by
    unfold Fmir.step
    rw [show prog.arms[0]? = some ⟨[], body, .ret []⟩ from rfl]
    change (match Smir.runInstrsFrom st body 0 with
      | .error t => Fmir.Step.trap t
      | .ok next => Fmir.Step.ret [] next.mem) = _
    rw [Cfg.runInstrsFrom_zero]
    have eq : (StraightLine.execFrom st body.toList).map Smir.St.mem = _ := resolve_exec env _ _ found mem
    cases ran : StraightLine.execFrom st body.toList <;>
      cases checked : StaticStores.fits mem.size stores <;> simp [ran, checked, Except.map] at eq ⊢
    all_goals rw [eq]
  change (match Fmir.step prog.arms 0 st with
    | .next pc next => Fmir.run prog.arms 0 pc next
    | .ret vals bank => Smir.Res.ret vals bank
    | .trap t => Smir.Res.trap t) = _
  rw [step]
  cases StaticStores.fits mem.size stores <;> rfl

/-- Resolution preserves exact returns and traps. It may decline a program,
but does not change either observable outcome of an accepted one. -/
public theorem storesOf_exec {candidate : Fmir.Program} {stores : List (Nat × UInt32)}
    (found : storesOf candidate = some stores) (mem : ByteArray) :
    Fmir.exec candidate 1 [] mem = Fmir.exec (StaticStores.program stores) 1 [] mem := by
  cases candidate with
  | mk entry slots arms =>
    unfold storesOf at found
    split at found
    · rename_i body entryEq armsEq
      have eq := congrArg List.toArray armsEq
      simp at eq
      change entry = 0 at entryEq
      rw [entryEq, eq]
      exact exec_of_arm found mem
    · contradiction

variable {p : Nat} [Fact p.Prime] [Fact (p > 512)]

/-- Emit the same checked channel circuit for any inferred constant-store
sequence, independent of how the compiler assigned value slots. -/
@[expose] public def lower {n : Nat} (before : Vector (Expression (F p)) n)
    (candidate : Fmir.Program) : Option (Circuit (F p) Unit × Vector (Expression (F p)) n) := do
  let stores ← storesOf candidate
  let claims := StaticStores.claimsFor before stores
  let c ← StaticStores.lower before stores claims
  some (c, claims (Fin.last stores.length))

public theorem lower_correct {n : Nat} (before : Vector (Expression (F p)) n)
    (candidate : Fmir.Program) {c : Circuit (F p) Unit} {out : Vector (Expression (F p)) n}
    (lowered : lower before candidate = some (c, out)) (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((c.operations offset).interactionValues env) ∧
      Fmir.exec candidate 1 [] (DenseBank.decode (before.map (Expression.eval env))) =
        .ret [] (DenseBank.decode (out.map (Expression.eval env))) := by
  unfold lower at lowered
  cases found : storesOf candidate with
  | none => simp [found] at lowered
  | some stores =>
    cases checked : StaticStores.lower before stores (StaticStores.claimsFor before stores) with
    | none => simp [found, checked] at lowered
    | some chosen =>
      simp [found, checked] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      have balance := StaticStores.lower_balanced before stores checked env offset
      rw [storesOf_exec found]
      exact ⟨balance, StaticStores.lower_exec before stores _ checked env offset balance⟩

/-- Encode initialized Wasm memory, including bytes from active data segments.
The compiler does not take a separate memory witness. -/
@[expose] public def initialBank (mem : ByteArray) : Vector (Expression (F p)) mem.size :=
  Vector.ofFn fun i => .const (mem.data[i.val].toNat : F p)

private theorem decode_initialBank (env : Environment (F p)) (mem : ByteArray) :
    DenseBank.decode ((initialBank mem).map (Expression.eval env)) = mem := by
  apply ByteArray.ext
  have byte (i : Fin mem.size) : (mem.data[i.val].toNat : Nat) < p :=
    mem.data[i.val].toNat_lt.trans (by have := (Fact.out : p > 512); omega)
  unfold DenseBank.decode initialBank
  apply Array.ext
  · exact Vector.size_toArray _
  · intro i hi hj
    simp only [Vector.getElem_toArray, Vector.getElem_map, Vector.getElem_ofFn, Expression.eval]
    rw [ZMod.val_cast_of_lt (byte ⟨i, hj⟩)]
    simp

/-- Lower a Wasm function through the actual frontend. The result carries
its bank size, channel operations, and final memory wires. -/
public abbrev ClosedBank (p : Nat) [Fact p.Prime] :=
  Σ n : Nat, Circuit (F p) Unit × Vector (Expression (F p)) n

@[expose] public def compile (bounds : List Nat) (m : Wasm.Module) (fid : Nat) : Option (ClosedBank p) := do
  if !m.hasSignature fid ⟨[], []⟩ then none else
  let mi ← m.instantiate
  let (candidate, ticks) ← AcyclicPipeline.compile bounds m fid
  if ticks ≠ 1 then none else
    let out ← lower (initialBank mi.initialMemory) candidate
    some ⟨mi.initialMemory.size, out⟩

/-- The emitted operations balance in every environment. Their output is
exactly the final memory of a matching source execution. -/
public theorem compile_correct (bounds : List Nat) (m : Wasm.Module) (fid : Nat)
    (wf : Wasm.Func) (mi : Wasm.ModuleInst) (out : ClosedBank p)
    (source : m.funcs[fid]? = some wf) (instantiated : m.instantiate = some mi)
    (compiled : compile bounds m fid = some out) (env : Environment (F p)) (offset : Nat) :
    (Balance.multiset (F := F p)).Balanced ((out.2.1.operations offset).interactionValues env) ∧
      ∃ exit, Reachability.Reaches mi ⟨wf.body.toList, ⟨#[], [], mi.initialMemory⟩⟩ exit ∧
        Reachability.ResultMatches exit (.ret [] (DenseBank.decode (out.2.2.map (Expression.eval env)))) := by
  unfold compile at compiled
  split at compiled
  · contradiction
  rw [instantiated] at compiled
  cases pipeline : AcyclicPipeline.compile bounds m fid with
  | none => simp [pipeline] at compiled
  | some pair =>
    obtain ⟨candidate, ticks⟩ := pair
    by_cases ht : ticks = 1
    · subst ticks
      cases bank : lower (initialBank (p := p) mi.initialMemory) candidate with
      | none => simp [pipeline, bank] at compiled
      | some result =>
        obtain ⟨c, bytes⟩ := result
        simp [pipeline, bank] at compiled
        subst out
        obtain ⟨balance, ran⟩ := lower_correct _ _ bank env offset
        rw [decode_initialBank] at ran
        have run : AcyclicPipeline.run m candidate 1 [] =
            some (.ret [] (DenseBank.decode (bytes.map (Expression.eval env)))) := by
          rw [AcyclicPipeline.run, instantiated]
          exact congrArg some ran
        exact ⟨balance, (AcyclicPipeline.compile_equiv bounds m fid wf mi candidate 1 [] _ source instantiated
          pipeline).mp run⟩
    · simp [pipeline, ht] at compiled

end Revold.CleanLowering.ResolveStores
