module

public import Revold.Fmir.Run

set_option autoImplicit false

namespace Revold.Fmir.FromSmir

/-- Refuse functions containing calls anywhere, including unreachable blocks.
The call-elimination pass must run before this conversion. -/
@[expose] public def callFree : Smir.Terminator → Bool
  | .call .. | .callIndirect .. => false
  | _ => true

/-- Total representation map used after checking `callFree`. The fallback
is never present in the output of a successful `lower`. -/
@[expose] public def transfer : Smir.Terminator → Transfer
  | .jmp dst args => .jump dst args
  | .brIf cond yes ya no na => .branch cond yes ya no na
  | .switch sel targets fallback args => .select sel targets fallback args
  | .ret vals => .ret vals
  | .call .. | .callIndirect .. => .ret []

@[expose] public def arm (blk : Smir.Block) : Arm :=
  ⟨blk.params, blk.body, transfer blk.term⟩

/-- Lower the CFG to a single program-counter dispatcher. Block addresses
and value slots stay unchanged. This conversion does not infer a budget. -/
@[expose] public def lower (f : Smir.Func) : Option Program :=
  if f.blocks.all (fun blk => callFree blk.term) then
    some ⟨f.entry, f.nVals, f.blocks.map arm⟩
  else none

end Revold.Fmir.FromSmir
