#!/bin/sh
# Compare the Lean specification model against the Rust implementation of
# ldlt-hearts over golden deals/hashes, pass rotation/transfer, legal moves,
# rule restrictions/tricks, scoring, rejects/no-mutation, scripted hands, and
# masked-view redaction checks.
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

(cd "$LEAN_DIR" && lake build hearts_conformance >/dev/null)
"$LEAN_DIR/.lake/build/bin/hearts_conformance" >"$tmp_lean"
cargo run --quiet --manifest-path "$RUST_DIR/Cargo.toml" >"$tmp_rust"

if diff -u "$tmp_lean" "$tmp_rust"; then
  lines=$(wc -l <"$tmp_lean" | tr -d ' ')
  bytes=$(wc -c <"$tmp_lean" | tr -d ' ')
  echo "conformance: Lean and Rust agree ($lines lines, $bytes bytes)"
else
  echo "conformance: mismatch" >&2
  exit 1
fi
