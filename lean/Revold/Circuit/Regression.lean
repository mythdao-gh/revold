import Revold.Circuit.Addition32

set_option autoImplicit false

namespace Revold.CleanLowering.Regression

local instance : Fact (p1009 > 512) := ⟨by decide⟩

private def inputs : Gadgets.Addition32.Inputs (F p1009) :=
  ⟨U32.fromUInt32 0xffffffff, U32.fromUInt32 2⟩

example : Addition32.Spec inputs (U32.fromUInt32 1) := by
  refine ⟨U32.fromUInt32_normalized 1, ?_⟩
  intro mem
  change Revold.Fmir.exec Addition32.program 1
    [.i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 0xffffffff)),
     .i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 2))] mem =
    .ret [.i32 (Addition32.decode (U32.fromUInt32 (p := p1009) 1))] mem
  rw [Addition32.decode_encode, Addition32.decode_encode, Addition32.decode_encode, Addition32.exec]
  rfl

#guard (Addition32.lower (p := p1009) Addition32.program).isSome

-- An extra arm cannot be silently discarded by the circuit selector.
#guard (Addition32.lower (p := p1009)
  { Addition32.program with arms := Addition32.program.arms.push ⟨[], #[], .ret []⟩ }).isNone

end Revold.CleanLowering.Regression
