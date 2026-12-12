/-
Revold — a formally-verified compiler from WebAssembly to zk circuits.

Layer L0: WebAssembly semantics (scoped: everything except floats and SIMD;
`call_indirect` with tables, type checks, and traps is included).
-/
module

public import Revold.Wasm.Types

