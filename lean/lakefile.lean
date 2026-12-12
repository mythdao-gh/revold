import Lake
open Lake DSL

package revold where
  -- proofs are CI: every build re-verifies the composite theorems
  precompileModules := true

require Clean from git
  "https://github.com/Verified-zkEVM/clean" @ "v4.35.0"

@[default_target]
lean_lib Revold where
  roots := #[`Revold]
