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

`CleanLowering.Branch32.lower` accepts an FMIR branch on a normalized i32
input with two constant-return arms. One constrained zero test over all four
limbs selects the output word. The returned circuit is sound and complete
for this FMIR shape and leaves memory unchanged.

`CleanLowering.WordStorage.lower` checks a four-byte capacity and an
exact one-arm program that overwrites the bank and loads it back. The
circuit uses direct wires for both the read and the final bank. Initial
contents do not affect the result, and the wire order is little-endian.

`CleanLowering.DenseBank.lower` accepts the same store/readback pattern at
any static byte offset with four bytes in bounds, including unaligned
offsets. It exposes the entire bank at the circuit interface, preserves
bytes outside the write, and preserves byte normalization.

General guarded transitions, parameter reads in the Wasm frontend, and
channel-backed memory remain open.
