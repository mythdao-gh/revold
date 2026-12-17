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
