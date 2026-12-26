module

public import Revold.Fmir.FromSmir
public import Revold.Smir.Relocate

set_option autoImplicit false

namespace Revold.Fmir.InlineFunc

open Smir (Block BlockId Instr Func FuncId ValId Ty)

/-- Relocate one call-free transfer into a combined dispatcher: slots move by
`base`, block addresses by `pc`, and a return is redirected to `landing`,
which binds the results back into the caller. -/
@[expose] public def shiftTransfer (base pc landing : Nat) : Transfer → Transfer
  | .jump dst args => .jump (pc + dst) (args.map (base + ·))
  | .branch cond yes ya no na =>
      .branch (base + cond) (pc + yes) (ya.map (base + ·)) (pc + no) (na.map (base + ·))
  | .select sel targets fallback args =>
      .select (base + sel) (targets.map (pc + ·)) (pc + fallback) (args.map (base + ·))
  | .selectChecked sel targets args =>
      .selectChecked (base + sel) (targets.map (fun t => t.map (pc + ·))) (args.map (base + ·))
  | .ret vals => .jump landing (vals.map (base + ·))

/-- The relocated form of one callee arm. -/
@[expose] public def shiftArm (base pc landing : Nat) (a : Arm) : Arm :=
  ⟨a.params.map (fun p => (base + p.1, p.2)), a.ops.map (Smir.Relocate.instr base),
    shiftTransfer base pc landing a.transfer⟩

/-- Splicing a call-free callee: its arms follow the dispatch arm, so callee
block `b` lands at `1 + b`, and every callee return jumps to `landing`.

`base` is the callee's first private slot; `landing` is the caller's result
and continuation arm; `args` are the values the dispatch arm passes. -/
@[expose] public def emit (p : Program) (callerSlots base landing : Nat) (args : List ValId)
    (dsts : List ValId) (resultTypes : List Ty) (continuationOps : Array Instr)
    (results : List ValId) : Program :=
  ⟨0, callerSlots + p.nVals,
    #[⟨[], #[], .jump (1 + p.entry) args⟩] ++
      p.arms.map (shiftArm base 1 landing) ++
      #[⟨dsts.zip resultTypes, continuationOps, .ret results⟩]⟩

/-- The first spliced arm dispatches into the relocated callee entry. -/
public theorem emit_entry (p : Program) (callerSlots base landing : Nat) (args : List ValId)
    (dsts : List ValId) (resultTypes : List Ty) (continuationOps : Array Instr)
    (results : List ValId) :
    (emit p callerSlots base landing args dsts resultTypes continuationOps results).arms[0]? =
      some ⟨[], #[], .jump (1 + p.entry) args⟩ := by
  unfold emit
  show (List.toArray _)[0]? = _
  simp

/-- The spliced landing arm follows the relocated callee. -/
public theorem emit_landing (p : Program) (callerSlots base landing : Nat) (args : List ValId)
    (dsts : List ValId) (resultTypes : List Ty) (continuationOps : Array Instr)
    (results : List ValId) :
    (emit p callerSlots base landing args dsts resultTypes continuationOps results).arms[
        p.arms.size + 1]? =
      some ⟨dsts.zip resultTypes, continuationOps, .ret results⟩ := by
  unfold emit
  show (List.toArray _)[p.arms.size + 1]? = _
  simp

/-- The landing arm's transfer when it returns the caller's results. Kept as a
definition so a chain can be described uniformly with a jump landing transfer. -/
@[expose] public def landingRet (results : List ValId) : Transfer := .ret results

/-- `emit` with an explicit landing transfer. `emit` is the `.ret results` case. -/
@[expose] public def emitWith (p : Program) (callerSlots base landing : Nat) (args : List ValId)
    (dsts : List ValId) (resultTypes : List Ty) (continuationOps : Array Instr)
    (transfer : Transfer) : Program :=
  ⟨0, callerSlots + p.nVals,
    #[⟨[], #[], .jump (1 + p.entry) args⟩] ++
      p.arms.map (shiftArm base 1 landing) ++
      #[⟨dsts.zip resultTypes, continuationOps, transfer⟩]⟩

/-- `emit` is `emitWith` with a returning landing arm. -/
public theorem emit_eq_emitWith (p : Program) (callerSlots base landing : Nat)
    (args : List ValId) (dsts : List ValId) (resultTypes : List Ty)
    (continuationOps : Array Instr) (results : List ValId) :
    emit p callerSlots base landing args dsts resultTypes continuationOps results =
      emitWith p callerSlots base landing args dsts resultTypes continuationOps
        (.ret results) := rfl

/-- The first arm of `emitWith` dispatches into the relocated callee entry. -/
public theorem emitWith_entry (p : Program) (callerSlots base landing : Nat)
    (args : List ValId) (dsts : List ValId) (resultTypes : List Ty)
    (continuationOps : Array Instr) (transfer : Transfer) :
    (emitWith p callerSlots base landing args dsts resultTypes continuationOps
        transfer).arms[0]? =
      some ⟨[], #[], .jump (1 + p.entry) args⟩ := by
  unfold emitWith
  show (List.toArray _)[0]? = _
  simp

/-- The landing arm of `emitWith` follows the relocated callee. -/
public theorem emitWith_landing (p : Program) (callerSlots base landing : Nat)
    (args : List ValId) (dsts : List ValId) (resultTypes : List Ty)
    (continuationOps : Array Instr) (transfer : Transfer) :
    (emitWith p callerSlots base landing args dsts resultTypes continuationOps
        transfer).arms[p.arms.size + 1]? =
      some ⟨dsts.zip resultTypes, continuationOps, transfer⟩ := by
  unfold emitWith
  show (List.toArray _)[p.arms.size + 1]? = _
  simp

/-- One direct call to a call-free callee, followed by a return block. -/
public structure Site where
  callerSlots : Nat
  callee : Program
  args : List ValId
  paramTypes : List Ty
  dsts : List ValId
  resultTypes : List Ty
  continuationOps : Array Instr
  results : List ValId

/-- Every value id a call-free transfer names. Relocation shifts these, so an
out-of-range id would read a neighbouring frame's slot instead of the callee's
own (where the SMIR executor would trap or default). -/
@[expose] public def transferVals : Transfer → List ValId
  | .jump _ args => args
  | .branch cond _ yes _ no => cond :: yes ++ no
  | .select sel _ _ args => sel :: args
  | .selectChecked sel _ args => sel :: args
  | .ret vals => vals

/-- The callee's entry block must declare exactly the positional parameters
`(0, ty0), (1, ty1), …`. The SMIR executor places call arguments in slots
`0 ..< arity` with `mkFrame` and never binds the entry block's declared
parameters; the spliced dispatcher instead binds whatever the entry arm
declares. Any other entry-parameter layout is therefore refused rather than
silently reinterpreted. -/
@[expose] public def Site.entryOk (s : Site) : Bool :=
  s.callee.arms[s.callee.entry]?.all fun a =>
    a.params = (List.range s.args.length).zip s.paramTypes

/-- Every block address a call-free transfer names. A callee edge is relocated
by one, so a target at or beyond the callee's own arm count would alias the
landing arm: SMIR traps on that edge (no such block) while the splice would
fall into the caller's continuation. Such callees are refused. -/
@[expose] public def transferTargets : Transfer → List BlockId
  | .jump dst _ => [dst]
  | .branch _ yes _ no _ => [yes, no]
  | .select _ targets fallback _ => targets.toList ++ [fallback]
  | .selectChecked _ targets _ => targets.toList.filterMap (fun t => t.toOption)
  | .ret _ => []

/-- Every slot the callee reads or writes must be private, every transfer
operand and parameter id and block target must belong to the callee's own
frame and CFG, the entry parameters must be positional, and every callee
parameter list must be duplicate-free before binding is proven. -/
@[expose] public def Site.check (s : Site) : Bool :=
  s.args.all (· < s.callerSlots) &&
  decide (s.args.length = s.paramTypes.length ∧ s.paramTypes.length ≤ s.callee.nVals) &&
  s.entryOk &&
  decide (s.callee.entry < s.callee.arms.size) &&
  s.dsts.all (· < s.callerSlots) && decide (s.dsts.Nodup ∧ s.dsts.length = s.resultTypes.length) &&
  s.results.all (· < s.callerSlots) &&
  Smir.Relocate.fits s.callerSlots s.continuationOps &&
  s.callee.arms.all (fun a =>
    (a.params.map Prod.fst).Nodup &&
    (a.params.map Prod.fst).all (· < s.callee.nVals) &&
    (transferVals a.transfer).all (· < s.callee.nVals) &&
    (transferTargets a.transfer).all (· < s.callee.arms.size) &&
    Smir.Relocate.fits s.callee.nVals a.ops)

@[expose] public def Site.program (s : Site) : Program :=
  emit s.callee s.callerSlots s.callerSlots (1 + s.callee.arms.size) s.args
    s.dsts s.resultTypes s.continuationOps s.results

/-- Recognize the source shape from the actual SMIR module. The caller must
enter at block 0, whose block is an empty-bodied direct call to a call-free
callee (certified by `FromSmir.lower`), returning through the call's
continuation block, which is an empty-param return block. The caller may have
any number of blocks and the continuation may be any block id. Array lookups
keep this recognizer non-dependent, so its inversion is straightforward. -/
@[expose] public def inspect (funcs : Array Func) (fid : FuncId) : Option Site := do
  let caller ← funcs[fid]?
  if caller.entry ≠ 0 then none
  else
    let entry ← caller.blocks[0]?
    if entry.params ≠ [] ∨ entry.body ≠ #[] then none
    else
      match entry.term with
      | .call target args dsts contId contArgs =>
        if contArgs ≠ [] then none
        else
          let cont ← caller.blocks[contId]?
          if cont.params ≠ [] then none
          else
            match cont.term with
            | .ret results =>
              let calleeFunc ← funcs[target]?
              let callee ← FromSmir.lower calleeFunc
              return ⟨caller.nVals, callee, args, calleeFunc.signature.params, dsts,
                calleeFunc.signature.results, cont.body, results⟩
            | _ => none
      | _ => none

@[expose] public def lower (funcs : Array Func) (fid : FuncId) : Option Program := do
  let site ← inspect funcs fid
  if site.check then some site.program else none

end Revold.Fmir.InlineFunc