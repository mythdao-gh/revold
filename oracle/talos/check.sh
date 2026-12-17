#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
talos_dir=${TALOS_DIR:-"$root/../talos"}
pin=$(tr -d '[:space:]' < "$root/oracle/talos/PIN")

[ -d "$talos_dir/.git" ] || {
  echo "Talos oracle checkout missing: $talos_dir" >&2
  exit 2
}
actual=$(git -C "$talos_dir" rev-parse HEAD)
[ "$actual" = "$pin" ] || {
  echo "Talos oracle revision mismatch: expected $pin, got $actual" >&2
  exit 2
}

(cd "$talos_dir/interpreter" && lake build runner >/dev/null)
runner="$talos_dir/interpreter/.lake/build/bin/runner"
[ -x "$runner" ] || {
  echo "Talos runner was not produced" >&2
  exit 2
}

# Generate the WAT and expected observable outcomes from Revold's own L0 and
# FMIR implementations. Talos then runs that exact generated fixture. This is
# a differential test: neither side is used to prove the other.
wat=$(mktemp "${TMPDIR:-/tmp}/revold-talos.XXXXXX.wat")
expected=$(mktemp "${TMPDIR:-/tmp}/revold-talos.XXXXXX.expected")
trap 'rm -f "$wat" "$expected" /tmp/revold-talos-stderr' EXIT
(cd "$root/lean" && lake env lean --run ../oracle/talos/Fixtures.lean "$wat" > "$expected")

while IFS=' ' read -r name expected_outcome; do
  [ -n "$name" ] || continue
  set +e
  stdout=$($runner --fuel 10000 "$wat" "$name" 2>/tmp/revold-talos-stderr)
  status=$?
  set -e
  stderr=$(cat /tmp/revold-talos-stderr)
  if [ "$status" -eq 0 ]; then
    actual="value:$stdout"
  elif [ "$status" -eq 1 ]; then
    case "$stderr" in
      *"integer divide by zero"*) actual="trap:divide-by-zero" ;;
      *"integer overflow"*) actual="trap:overflow" ;;
      *) echo "Unrecognized Talos trap for $name: $stderr" >&2; exit 1 ;;
    esac
  else
    echo "Talos failed for $name (exit $status): $stderr" >&2
    exit 1
  fi
  if [ "$actual" != "$expected_outcome" ]; then
    echo "Talos mismatch for $name: Revold=$expected_outcome Talos=$actual" >&2
    exit 1
  fi
  printf '%s %s\n' "$name" "$actual"
done < "$expected"
