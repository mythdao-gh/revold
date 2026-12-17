# Clean circuit lowering

The current lowering recognizes the exact one-arm FMIR program that adds two
`i32` arguments and returns the sum. It refuses other shapes. Words use four
normalized byte limbs over a prime field with modulus greater than 512.

`CleanLowering.Addition32.circuit` uses Clean’s existing addition constraints
and proves their soundness and completeness against FMIR execution. The
normalized output decodes to the sum modulo `2^32`. The FMIR program leaves
memory unchanged, so the circuit does not carry memory wires.

`CleanLowering.ClosedAddition32.compile` also accepts a closed Wasm
function whose lowered FMIR is exactly `i32.const; i32.const; i32.add;
return`. The resulting `FormalCircuit` has no runtime inputs: both operands
are fixed by the program. `compile_spec` connects its normalized output to
the implemented Wasm evaluator with the module’s initial memory unchanged.

This is not general Wasm-to-Clean compilation. The Wasm frontend does not
yet lower parameter reads. Guarded execution and memory constraints remain
open.
