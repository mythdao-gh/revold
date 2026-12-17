# Clean circuit lowering

The current lowering recognizes the exact one-arm FMIR program that adds two
`i32` arguments and returns the sum. It refuses other shapes. Words use four
normalized byte limbs over a prime field with modulus greater than 512.

`CleanLowering.Addition32.circuit` uses Clean’s existing addition constraints
and proves their soundness and completeness against FMIR execution. The
normalized output decodes to the sum modulo `2^32`. The FMIR program leaves
memory unchanged, so the circuit does not carry memory wires.

This is not yet general Wasm-to-Clean compilation. The current Wasm frontend
does not lower parameter reads. A theorem conditional on selecting the
addition circuit does not by itself demonstrate a supported Wasm input.
