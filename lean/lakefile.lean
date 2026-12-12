import Lake
open Lake DSL

package revold where
  precompileModules := false

@[default_target]
lean_lib Revold where
  roots := #[`Revold]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]

require Clean from git
  "https://github.com/Verified-zkEVM/clean" @ "v4.35.0"
