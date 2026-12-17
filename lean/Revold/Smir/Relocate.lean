module

public import Revold.Smir.Exec

set_option autoImplicit false

namespace Revold.Smir.Relocate

/-- All slots used by an instruction, including its destination, if any. -/
@[expose] public def slots : Instr → List ValId
  | .const32 _ d | .const64 _ d => [d]
  | .bin _ x y d | .bin64 _ x y d => [x, y, d]
  | .eqz x d | .eqz64 x d | .load _ x d | .store _ x d => [x, d]

/-- Relocate a body to a private slice of the combined environment. Only
slot IDs move: memory offsets and operation modes are unchanged. -/
@[expose] public def instr (base : Nat) : Instr → Instr
  | .const32 v d => .const32 v (base + d)
  | .const64 v d => .const64 v (base + d)
  | .bin op x y d => .bin op (base + x) (base + y) (base + d)
  | .bin64 op x y d => .bin64 op (base + x) (base + y) (base + d)
  | .eqz x d => .eqz (base + x) (base + d)
  | .eqz64 x d => .eqz64 (base + x) (base + d)
  | .load off x d => .load off (base + x) (base + d)
  | .store off a v => .store off (base + a) (base + v)

/-- Executable slot check for a body before placing it in a combined frame.
Without this check, a malformed operand could read into a neighboring frame. -/
@[expose] public def fits (size : Nat) (body : Array Instr) : Bool :=
  body.all fun i => (slots i).all fun id => id < size

end Revold.Smir.Relocate
