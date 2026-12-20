#!/bin/sh
# Compare the Lean specification model against the Rust implementation of
# ldlt-umpire over the frozen contract, canonical rendering/parsing cases,
# scripted authority transcripts, direct state/journal checks, and the
# bounded exhaustive state walk.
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

(cd "$LEAN_DIR" && lake build umpire_conformance >/dev/null)
"$LEAN_DIR/.lake/build/bin/umpire_conformance" >"$tmp_lean"
cargo run --quiet --manifest-path "$RUST_DIR/Cargo.toml" >"$tmp_rust"

if diff -u "$tmp_lean" "$tmp_rust"; then
  echo "conformance: Lean and Rust agree"
else
  echo "conformance: mismatch" >&2
  exit 1
fi
