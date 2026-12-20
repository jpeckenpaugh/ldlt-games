import Umpire.Wire

/-!
# Frozen RPS-0 contract (ABI v2)

Mirrors `crates/ldlt-umpire/src/contract.rs`: ABI version, canonical
line-oriented manifest, help and manual text, and the FNV-1a fingerprint of
the manifest bytes. The conformance oracle compares every byte of these
documents and the fingerprint against the Rust crate.
-/

namespace Umpire

def ABI_VERSION : Nat := 2

def MANIFEST : String :=
  "abi umpire-rps 2\nauthority umpire-core\nmoves R P S\nactions new_match(seed:u64,rounds:u8) play_move(move:R|P|S) reset\nstates idle playing match_over\nevents match_started move_accepted ai_moved round_resolved match_over rejected\nrejections invalid_move out_of_turn match_over bad_rounds no_match\nai splitmix64(seed^round^purpose_rps_ai)%3\nscore wins losses draws\ncommitment fnv1a64(json_event+LF; skips rejected and match_over)\nbuffers in=4096 out=8192\njournal cap=32 seq=u32 labels=info warn diag\njournal commitment=excluded\nsnapshot v2 journal=next_seq,dropped,entries<=32\n"

def HELP : String :=
  "umpire-cli --seed <u64> [--rounds <u8>] [--moves R,P,S] [--json]\n           [--journal] [--level info|warn|diag] [--fingerprint]\n  Play a deterministic five-round Rock/Paper/Scissors match.\n  Intents (JSONL): {\"intent\":\"new_match\",\"seed\":42,\"rounds\":5},\n                   {\"intent\":\"play_move\",\"move\":\"R\"},\n                   {\"intent\":\"reset\"}\n  --journal prints seq/level/event lines; --level filters them.\n  Players: umpire-cli, umpire.wasm (Node/browser), clients/py, clients/sh.\n"

def MANUAL : String :=
  "UMPIRE RPS-0 manual\n===================\n\nThe rules own the game; clients only play. umpire-core is the single\nauthority for a five-round Rock/Paper/Scissors match.\n\nMoves: R (rock) beats S; S (scissors) beats P; P (paper) beats R; equal draws.\n\nIntents\n  new_match(seed:u64, rounds:u8)  start a match; rounds defaults to 5\n  play_move(move:R|P|S)           play one move for the current round\n  reset                           return to idle\n\nEvents (canonical JSONL)\n  match_started\n  move_accepted\n  ai_moved\n  round_resolved\n  match_over\n  rejected\n\nJournal (introspection; never committed)\n  Capacity 32 entries; the oldest entry is overwritten when the ring is full.\n  Each line wraps one canonical event:\n    {\"seq\":N,\"level\":\"info|warn|diag\",\"event\":{...}}\n  seq is a u32 emission counter. Rejections are level warn, other events are\n  info, and diag is reserved for adapters. The journal is excluded from the\n  match hash, so reading or clearing it never changes a commitment.\n  CLI: --journal prints retained lines; --level info|warn|diag filters them.\n\nAI: ai = splitmix64(seed ^ round ^ PURPOSE_RPS_AI) % 3, with\nPURPOSE_RPS_AI = 0x5250535f41495f31. Same seed and round always give the\nsame move; there is no draw order and no ambient randomness.\n\nCommitment: FNV-1a 64 over each canonical JSON event line plus a newline,\nexcluding `rejected` (no mutation) and `match_over` (which carries it).\nThe match_over hash therefore commits to the events that produced it.\n\nSnapshot v2: state fields plus journal{next_seq, dropped, entries}. Entries are\noldest to newest and at most 32; seq is reconstructed as\nnext_seq - entries.len() + i. A v1 snapshot without journal restores with an\nempty journal.\n\nReplay: (ABI version, contract fingerprint, seed, rounds, intent transcript)\nreproduces the event log and hash exactly.\n\nProvenance: the contract fingerprint covers declared shape only. Build\nidentity (source commit, rustc, target, profile) is recorded by build.rs.\n"

def manifest : String := MANIFEST
def help : String := HELP
def manual : String := MANUAL

/-- FNV-1a 64 of the exact manifest text (declared shape, not build). -/
def contractFingerprint : UInt64 := fnv1a manifest

theorem abi_version_eq : ABI_VERSION = 2 := rfl
theorem manifest_nonempty : manifest ≠ "" := by decide

end Umpire
