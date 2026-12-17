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

/-- The four shifted bytes occupy disjoint bit ranges. -/
public theorem assemble_le (a b c d : UInt8) :
    a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24) =
      a.toUInt32 + (b.toUInt32 <<< 8) + (c.toUInt32 <<< 16) + (d.toUInt32 <<< 24) := by
  bv_decide

/-- The natural-number value of a word loaded from four consecutive bytes. -/
public theorem read_toNat (mem : ByteArray) (addr : Nat) :
    (readU32Le mem addr).toNat = (mem.get! addr).toNat + (mem.get! (addr + 1)).toNat * 256 +
      (mem.get! (addr + 2)).toNat * 256^2 + (mem.get! (addr + 3)).toNat * 256^3 := by
  unfold readU32Le
  dsimp only
  rw [assemble_le]
  have b := (mem.get! (addr + 1)).toNat_lt
  have c := (mem.get! (addr + 2)).toNat_lt
  have d := (mem.get! (addr + 3)).toNat_lt
  have a := (mem.get! addr).toNat_lt
  simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  change ((((_ + _ * 256 % 4294967296) % 4294967296 + _ * 65536 % 4294967296) % 4294967296 +
    _ * 16777216 % 4294967296) % 4294967296) = _
  omega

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

/-- Writing a word does not resize the bank, even at an unchecked address. -/
public theorem size_write (mem : ByteArray) (addr : Nat) (v : UInt32) :
    (writeU32Le mem addr v).size = mem.size := by
  change ((((mem.data.set! addr v.toUInt8).set! (addr + 1) _).set! (addr + 2) _).set! (addr + 3) _).size = mem.data.size
  simp only [Array.size_set!]

/-- A word store leaves every byte outside its four-byte interval unchanged. -/
public theorem get_write_outside (mem : ByteArray) (addr idx : Nat) (v : UInt32)
    (outside : idx < addr ∨ addr + 4 ≤ idx) :
    (writeU32Le mem addr v).get! idx = mem.get! idx := by
  have h0 : addr ≠ idx := by omega
  have h1 : addr + 1 ≠ idx := by omega
  have h2 : addr + 2 ≠ idx := by omega
  have h3 : addr + 3 ≠ idx := by omega
  change ((((mem.data.set! addr v.toUInt8).set! (addr + 1) _).set! (addr + 2) _).set! (addr + 3) _)[idx]! = mem.data[idx]!
  simp only [Array.getElem!_set!_ne _ _ _ _ h3, Array.getElem!_set!_ne _ _ _ _ h2,
    Array.getElem!_set!_ne _ _ _ _ h1, Array.getElem!_set!_ne _ _ _ _ h0]

/-- An in-bounds store followed by a load at the same byte address returns
exactly the stored word, including unaligned addresses. -/
public theorem read_write (mem : ByteArray) (addr : Nat) (v : UInt32)
    (fits : addr + 4 ≤ mem.size) : readU32Le (writeU32Le mem addr v) addr = v := by
  let d0 := mem.data
  let d1 := d0.set! addr v.toUInt8
  let d2 := d1.set! (addr + 1) ((v >>> 8).toUInt8)
  let d3 := d2.set! (addr + 2) ((v >>> 16).toUInt8)
  let d4 := d3.set! (addr + 3) ((v >>> 24).toUInt8)
  have length : d0.size = mem.size := rfl
  have s1 : d1.size = mem.size := (Array.size_set! ..).trans length
  have s2 : d2.size = mem.size := (Array.size_set! ..).trans s1
  have s3 : d3.size = mem.size := (Array.size_set! ..).trans s2
  have b0 : d4[addr]! = v.toUInt8 := by
    dsimp only [d4, d3, d2, d1]
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega),
      Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_self _ _ _ (by omega)]
  have b1 : d4[addr + 1]! = (v >>> 8).toUInt8 := by
    dsimp only [d4, d3, d2]
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega),
      Array.getElem!_set!_self _ _ _ (by omega)]
  have b2 : d4[addr + 2]! = (v >>> 16).toUInt8 := by
    dsimp only [d4, d3]
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_self _ _ _ (by omega)]
  have b3 : d4[addr + 3]! = (v >>> 24).toUInt8 := by
    dsimp only [d4]
    rw [Array.getElem!_set!_self _ _ _ (by omega)]
  change d4[addr]!.toUInt32 ||| (d4[addr + 1]!.toUInt32 <<< 8) |||
    (d4[addr + 2]!.toUInt32 <<< 16) ||| (d4[addr + 3]!.toUInt32 <<< 24) = v
  rw [b0, b1, b2, b3]
  exact read_bytes v

/-- A load from a disjoint four-byte interval does not observe the store. -/
public theorem read_write_disjoint (mem : ByteArray) (store load : Nat) (v : UInt32)
    (disjoint : load + 4 ≤ store ∨ store + 4 ≤ load) :
    readU32Le (writeU32Le mem store v) load = readU32Le mem load := by
  unfold readU32Le
  simp only [get_write_outside mem store load v (by omega),
    get_write_outside mem store (load + 1) v (by omega),
    get_write_outside mem store (load + 2) v (by omega),
    get_write_outside mem store (load + 3) v (by omega)]

end Revold.Theorems.WordStorage
