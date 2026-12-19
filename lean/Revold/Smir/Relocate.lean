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

/-- Relocate a terminator into a combined CFG: slots move by `base`, block
addresses by `pc`, and a return becomes a jump to `landing`. Call terminators
are outside this pass and map to a return. -/
@[expose] public def term (base pc landing : Nat) : Terminator → Terminator
  | .jmp dst args => .jmp (pc + dst) (args.map (base + ·))
  | .brIf cond yes ya no na =>
      .brIf (base + cond) (pc + yes) (ya.map (base + ·)) (pc + no) (na.map (base + ·))
  | .switch sel targets fallback args =>
      .switch (base + sel) (targets.map (pc + ·)) (pc + fallback) (args.map (base + ·))
  | .call .. | .callIndirect .. => .ret []
  | .ret vals => .jmp landing (vals.map (base + ·))

/-- Relocate one block: parameters, body slots, and terminator targets. -/
@[expose] public def block (base pc landing : Nat) (blk : Block) : Block :=
  ⟨blk.params.map (fun p => (base + p.1, p.2)), blk.body.map (instr base),
    term base pc landing blk.term⟩

end Revold.Smir.Relocate
