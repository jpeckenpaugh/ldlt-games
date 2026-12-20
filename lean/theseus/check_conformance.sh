#!/bin/sh
# Compare the Lean specification model against the Rust implementation of
# ldlt-theseus over exhaustive bounded transition families and scripted
# action/autopilot/policy/random transcripts.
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

(cd "$LEAN_DIR" && lake build theseus_conformance >/dev/null)
"$LEAN_DIR/.lake/build/bin/theseus_conformance" >"$tmp_lean"
cargo run --quiet --manifest-path "$RUST_DIR/Cargo.toml" >"$tmp_rust"

if diff -u "$tmp_lean" "$tmp_rust"; then
  echo "conformance: Lean and Rust agree"
else
  echo "conformance: mismatch" >&2
  exit 1
fi
