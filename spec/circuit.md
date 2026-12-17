# Clean circuit lowering

The current lowering consists of checked FMIR specializations and reusable
clock and storage components. The addition specialization recognizes the
exact one-arm program that adds two `i32` arguments and returns the sum.
Words use four normalized byte limbs over a prime field with modulus greater
than 512.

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

`DynamicLoad.lower` checks a single FMIR load with a runtime i32 base.
It scans the dense bank using full-width limb comparisons. The circuit
returns an exact loaded word when all four bytes fit, or an out-of-bounds
flag and zero word otherwise. The effective address does not wrap.
`lower_exec` relates both outcomes to FMIR, with memory unchanged.
`DynamicStore.lower` uses the same address checks to select a four-byte
update. On failure it reports the exact FMIR trap and leaves the bank
wires unchanged, even when the first bytes of the word would fit.
`DynamicMemory.lower` recognizes a single FMIR arm with a runtime store
followed by a runtime load, and checks the channel interaction budget.
`lower_exec` relates the actual Clean constraints and channel balance to
the original arm without assuming an external prover-data guarantee.
The load observes the post-store bank, and a store trap takes precedence.
`lower_balance` proves that claims wired to the two published banks balance.
`lower_witness` proves that Clean’s executable witness generator satisfies
the assembled constraints and balance with those claims, given bound seed
inputs and a proof that each witness reads only earlier wires.
`packed_witness` derives the input bindings and input bounds from a single
typed seed. The witness dependency proof is still required.

`CleanLowering.Clock.unroll` composes a verified tick into a finite Clean
circuit with a proof of the FMIR trace. `GuardedBranch.scheduled` implements
a two-arm example: the nonzero arm returns a constant, the zero arm traps
with divide-by-zero, and extra ticks preserve either result. The entry tag
is fixed by the circuit, not supplied by the prover.

`GuardedStore.lower` checks the whole FMIR store diamond and the full
four-byte range before emitting a circuit. The circuit selects the updated
bank only when the normalized i32 guard is nonzero. `lower_exec` connects
the selected bank to FMIR. The FMIR evaluator traps on an invalid address
only in the selected arm; this lowering refuses such addresses.
`GuardedStore.publish` exposes the input bank and the selected output at
distinct epochs. `published_exec` proves that satisfying constraints and
balanced claims imply the exact FMIR result. A claim from the untaken
store arm cannot substitute for the unchanged bank. `published_witness`
proves that Clean’s witness generator satisfies the store constraints and
that claims wired to the published banks balance. Witness generation
preserves the inputs already bound in its seed. `packed_witness` proves
the required wire dependencies for the emitted store circuit, so callers
using packed inputs do not need to supply either proof.

`CleanLowering.BankChannel` preallocates byte messages for the initial
bank and its post-store snapshot. Messages are keyed by version and byte
address. Clean multiset balance holds exactly for the two matching bank
claims when `4 * capacity < p`. In particular, a read cannot match a
byte from the other version. `BankChannel.timeline` extends this check to
a finite sequence of static word stores, including overlapping writes.
For `k` snapshots of `n` bytes it emits `2 * (k * n)` interactions, which
must be fewer than `p`. Epoch and address keys must also fit in the field.
`timeline_memory` identifies each balanced snapshot with the corresponding
prefix of SMIR byte writes. `timeline_load` proves that reading four
in-bounds bytes from a balanced, byte-normalized snapshot gives the
exact SMIR load result for that version, even across overlapping stores.
`StaticStores.lowerProgram` recognizes a
complete FMIR arm consisting of constant stores and an empty return. It
checks the full four-byte range of each store and refuses an out-of-bounds
sequence. The emitted interactions balance, and the output bank decodes
to the original FMIR program’s final memory.

`ResolveStores.compile` runs the Wasm frontend and resolves constant
store operands without assuming particular slot numbers. It binds the
whole initial bank to the instantiated module, including active data
segments. `compile_correct` proves that the emitted channels balance and
the output bank matches the Wasm return. This path accepts closed,
one-tick store-only functions and refuses out-of-bounds stores.
`PrefixBank.compile` uses the same resolution to size the channel bank to
the smallest dense prefix that contains every write. Its correctness
theorem restores the untouched suffix, so the decoded output is still the
whole Wasm memory, including data segments outside that prefix.

`CleanLowering.CompiledClock` connects a certified tick and entry circuit
to an accepted Wasm translation. The budget may be inferred for an acyclic
program or supplied by a state-rank certificate for admitted inputs.
Soundness starts from Clean constraints on arbitrary assignments. The
converse runs Clean’s witness interpreter. `witgenInput_correct` packs
typed inputs into seed wires and proves that witness generation preserves
them. The caller still supplies the circuit’s witness dependency proof.
This does not supply a general tick emitter or a Rust witness proof.

General guarded arm effects, parameter reads in the Wasm frontend,
general runtime memory traces, page tables, and wiring storage into
the compiled clock remain open.
