/-
Revold Theorems: preservation for the memory fragment.

Extends the straight-line pure core (Theorems/StraightLine) with memory
operations (`i32.load`/`i32.store`) and trapping binops (division,
remainder, signed shift). `evalPureM` is the L0-level semantics with an
explicit memory; the bridge theorems relate it to both the L0 evaluator
(`Wasm.evalSeq`) and the SMIR execution of the translation.

Correspondence invariant (`corrM`): the SMIR env holds the translated
stack values, and the SMIR memory is *equal* to the L0 memory.

v1 simplifications (inherited from the L0 evaluator):
- all `evalBin` failures map to `intOverflow` in both evaluators, so the
  trap correspondence is the identity on `intOverflow` — distinguishing
  `divByZero` from the overflow is a planned L0 refinement.
- `i64` binops are covered by the same case structure.
-/
module

public import Revold.Wasm.Exec
public import Revold.Smir.Exec
public import Revold.Smir.FromWasm
public import Revold.Theorems.StraightLine

set_option autoImplicit false

namespace Revold.Theorems.Memory

open Revold.Smir.FromWasm
open Revold.Theorems.StraightLine (toSmirVal corr execFrom)

end Revold.Theorems.Memory
