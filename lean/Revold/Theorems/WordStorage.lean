module

public import Revold.Theorems.Cfg
import Std.Tactic.BVDecide
meta import Std.Tactic.BVDecide.Reflect

set_option autoImplicit false

namespace Revold.Theorems.WordStorage

open Revold.Smir

/-- The four bytes of a Wasm word, least significant byte first. -/
@[expose] public def bytes (v : UInt32) : ByteArray :=
  ⟨#[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]⟩

public theorem size_bytes (v : UInt32) : (bytes v).size = 4 := rfl

/-- Reassembling the four extracted bytes does not change the word. -/
public theorem read_bytes (v : UInt32) : readU32Le (bytes v) 0 = v := by
  change v.toUInt8.toUInt32 ||| (v >>> 8).toUInt8.toUInt32 <<< 8 |||
    (v >>> 16).toUInt8.toUInt32 <<< 16 ||| (v >>> 24).toUInt8.toUInt32 <<< 24 = v
  bv_decide

/-- Writing the only word in a four-byte bank replaces all four bytes. -/
public theorem write_word (mem : ByteArray) (v : UInt32) (size : mem.size = 4) :
    writeU32Le mem 0 v = bytes v := by
  apply ByteArray.ext
  change mem.data.size = 4 at size
  unfold writeU32Le bytes
  dsimp only
  apply Array.ext
  · simp [size]
  · intro i hi hj
    have lt : i < 4 := by simpa using hj
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases casesI with rfl | rfl | rfl | rfl <;>
      simp [Array.set!_eq_setIfInBounds, size]

end Revold.Theorems.WordStorage
