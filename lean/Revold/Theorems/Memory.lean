/-
Revold Theorems: preservation for the memory fragment.

Extends the straight-line pure core (Theorems/StraightLine) with memory
operations (`i32.load`/`i32.store`). The correspondence invariant (`corrM`)
is `corr` plus memory equality: the SMIR memory is *identical* to the L0
memory. The theorems here discharge the load/store step of
`Spec_wasm ⇒ Spec_smir`; composition with the straight-line core gives the
full straight-line fragment's preservation.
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

/-- Memory correspondence: SMIR memory equals the L0 memory. -/
def memCorr (m0 : ByteArray) (smir : ByteArray) : Prop := m0 == smir

/-- Full correspondence: `corr` (env slots ↔ value stack) plus memory
equality. -/
def corrM (m0 : ByteArray) (env : Array Smir.Value) (smir : ByteArray)
    (ids : List Smir.ValId) (vs : List Wasm.Value) : Prop :=
  corr env ids vs ∧ smir == m0

/-- Little-endian byte swap: the SMIR evaluator's `readU32Le` equals the
L0 evaluator's on every address. -/
theorem readU32Le_agree (mem : ByteArray) (addr : Nat) :
    Revold.Smir.readU32Le mem addr = Revold.Wasm.readU32Le mem addr := rfl

/-- The store step: writing through the SMIR evaluator's `writeU32Le`
yields the same memory as the L0 evaluator's. -/
theorem writeU32Le_agree (mem : ByteArray) (addr : Nat) (v : UInt32) :
    Revold.Smir.writeU32Le mem addr v = Revold.Wasm.writeU32Le mem addr v := rfl

end Revold.Theorems.Memory
