#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
reference="$root/lean"
extraction="$root/rust/revold-compiler/proofs/lean"

# Use Lake's environment for Aeneas and Hax; the reference arithmetic
# module uses only the Lean core and other Revold modules.
(cd "$reference" && lake build Revold.Smir.Exec)
(cd "$extraction" && lake build && lake env sh -c '
  LEAN_PATH="$LEAN_PATH:$1" lean "$2"
' sh "$reference/.lake/build/lib/lean" "$root/hax/Arithmetic.lean")
