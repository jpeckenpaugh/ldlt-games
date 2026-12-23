#!/bin/sh
# Compare the Lean specification model against the Rust implementation of
# ldlt-cribbage over golden deals/hashes, scoring vectors, pegging/show/match
# scenarios, rejections, scripted hands, and phased masked views.
set -eu

LEAN_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RUST_DIR="$LEAN_DIR/rust_conformance"

if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi

# Keep a bad kernel reduction bounded on memory-constrained hosts.
if command -v ulimit >/dev/null 2>&1; then
  ulimit -v 24000000 2>/dev/null || true
fi

tmp_lean=$(mktemp)
tmp_rust=$(mktemp)
trap 'rm -f "$tmp_lean" "$tmp_rust"' EXIT

(cd "$LEAN_DIR" && lake build cribbage_conformance >/dev/null)
"$LEAN_DIR/.lake/build/bin/cribbage_conformance" >"$tmp_lean"
cargo run --quiet --manifest-path "$RUST_DIR/Cargo.toml" >"$tmp_rust"

if diff -u "$tmp_lean" "$tmp_rust"; then
  lines=$(wc -l <"$tmp_lean" | tr -d ' ')
  bytes=$(wc -c <"$tmp_lean" | tr -d ' ')
  echo "conformance: Lean and Rust agree ($lines lines, $bytes bytes)"
else
  echo "conformance: mismatch" >&2
  exit 1
fi
