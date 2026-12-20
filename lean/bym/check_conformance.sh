#!/bin/sh
# Compare the Lean specification model against the Rust implementation of
# ldlt-bym over scripted traces, seeded RNG vectors, ASCII construction,
# reset probes, and bounded exhaustive action walks.
set -eu

LEAN_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RUST_DIR="$LEAN_DIR/rust_conformance"

if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi

tmp_lean=$(mktemp)
tmp_rust=$(mktemp)
trap 'rm -f "$tmp_lean" "$tmp_rust"' EXIT

(cd "$LEAN_DIR" && lake build bym_conformance >/dev/null)
"$LEAN_DIR/.lake/build/bin/bym_conformance" >"$tmp_lean"
cargo run --quiet --manifest-path "$RUST_DIR/Cargo.toml" >"$tmp_rust"

if diff -u "$tmp_lean" "$tmp_rust"; then
  echo "conformance: Lean and Rust agree"
else
  echo "conformance: mismatch" >&2
  exit 1
fi
