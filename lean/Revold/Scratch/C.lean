module

public import Revold.Theorems.InlineFunc

set_option autoImplicit false

namespace Revold.Theorems.InlineFunc

open Smir
open Fmir.InlineFunc (shiftArm shiftTransfer emit transferVals transferTargets)

/-- The spliced run from the dispatch arm, after one tick, is the spliced run
from the relocated callee entry with the entry arguments bound. -/
public theorem dispatch_agrees (before after : Array Value) (p : Fmir.Program)
    (dsts : List ValId) (types : List Ty) (cont : Array Instr) (results : List ValId)
    (good : Good p) (callee : St) (size : callee.env.size = p.nVals)
    (dstRoom : dsts.all (· < before.size) = true)
    (unique : dsts.Nodup) (arity : dsts.length = types.length)
    (contFits : Smir.Relocate.fits before.size cont = true)
    (resultRoom : results.all (· < before.size) = true)
    (targetsIn : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
      (transferTargets a.transfer).all (· < p.arms.size) = true)
    (noChecked : ∀ (i : Nat) (a : Fmir.Arm), p.arms[i]? = some a →
      ∀ sel tgts sargs, a.transfer ≠ .selectChecked sel tgts sargs)
    (entry : Fmir.Arm) (params : List (ValId × Ty))
    (entryFound : p.arms[p.entry]? = some entry) (entryParams : entry.params = params)
    (args : List ValId)
    (room : args.all (· < before.size) = true)
    (frameRoom : (params.map Prod.fst).all (· < callee.env.size) = true)
    (k : Nat) (hbound : p.entry < p.arms.size) (hsize : callee.env.size = before.size) :
    Fmir.run (emit p before.size before.size (p.arms.size + 1) args dsts types cont results).arms
        (k + 1) 0 (Relocate.embed before after callee) =
      match Fmir.run p.arms k p.entry callee with
      | .timeout => .timeout
      | .trap t => .trap t
      | .ret vals mem =>
        Fmir.run (emit p before.size before.size (p.arms.size + 1) [] dsts types cont results).arms
            (k + 1) (p.arms.size + 1) (Relocate.embed before after callee) := by
  sorry

end Revold.Theorems.InlineFunc
