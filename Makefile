SHELL := /bin/sh
CARGO ?= cargo

CRATES := ldlt-chess ldlt-checkers ldlt-mines ldlt-color-cube \
          ldlt-bym ldlt-theseus ldlt-umpire ldlt-ttt \
          ldlt-rng ldlt-cards ldlt-dice \
          ldlt-solitaire ldlt-blackjack ldlt-euchre ldlt-poker \
          ldlt-hearts ldlt-spades ldlt-cribbage

LEAN_ENGINES := ttt mines umpire theseus bym color-cube checkers chess

.PHONY: help check test lint fmt fmt-check clippy wasm package-check package-list lean-check lean-meta-check lean-toolchain-check lean-no-sorry lean-native-report lean-conformance-lint lean-report lean-check-ttt lean-check-mines lean-check-umpire lean-check-theseus lean-check-bym lean-check-color-cube lean-check-checkers lean-check-chess clean

help:
	@printf '%s\n' \
	  '  make check          test + lint + lean-check + lean-conformance-lint' \
	  '  make test           cargo test --workspace' \
	  '  make lint           fmt check + clippy -D warnings' \
	  '  make fmt            format all crates' \
	  '  make fmt-check      verify formatting' \
	  '  make clippy         clippy with warnings denied' \
	  '  make wasm           build workspace for wasm32-unknown-unknown' \
	  '  make package-check  package --list for the library crates' \
	  '  make lean-check     metadata checks + all Lean proofs/conformance' \
	  '  make lean-meta-check toolchain consistency + no sorry/admit + native_decide report' \
	  '  make lean-conformance-lint fmt + clippy for standalone Rust conformance crates' \
	  '  make lean-report    write verification summary + Lean source archive under target/' \
	  '  make lean-check-ttt     ttt proofs, hashes, game theory, conformance' \
	  '  make lean-check-mines   mines proofs + conformance' \
	  '  make lean-check-umpire  umpire proofs + conformance' \
	  '  make lean-check-theseus theseus proofs + conformance' \
	  '  make lean-check-bym      bym proofs + conformance' \
	  '  make lean-check-color-cube color-cube algebra/notation proofs + conformance' \
	  '  make lean-check-checkers checkers rules/move proofs + perft conformance' \
	  '  make lean-check-chess    chess rules/move proofs + perft conformance' \
	  '  make clean          remove build artifacts'

check: test lint lean-check lean-conformance-lint

test:
	$(CARGO) test --workspace

lint: fmt-check clippy

fmt:
	$(CARGO) fmt --all

fmt-check:
	$(CARGO) fmt --all --check

clippy:
	$(CARGO) clippy --workspace --all-targets -- -D warnings

wasm:
	$(CARGO) build --workspace --target wasm32-unknown-unknown

package-list:
	@set -e; for c in $(CRATES); do \
	  echo "== $$c"; \
	  $(CARGO) package -p $$c --list; \
	done

package-check: package-list

lean-check: lean-meta-check lean-check-ttt lean-check-mines lean-check-umpire \
	     lean-check-theseus lean-check-bym lean-check-color-cube \
	     lean-check-checkers lean-check-chess

lean-toolchain-check:
	@set -e; ref=$$(cat lean/ttt/lean-toolchain); \
	for e in $(LEAN_ENGINES); do \
	  got=$$(cat "lean/$$e/lean-toolchain"); \
	  if [ "$$got" != "$$ref" ]; then \
	    echo "toolchain mismatch: lean/$$e/lean-toolchain is $$got, expected $$ref" >&2; \
	    exit 1; \
	  fi; \
	done; \
	echo "lean toolchains: consistent ($$ref)"

lean-no-sorry:
	@if grep -rnE '(^|[^`[:alnum:]_])(sorry|admit)([^`[:alnum:]_]|$$)' lean --include='*.lean' --exclude-dir=.lake; then \
	  echo "lean proofs: sorry/admit guard failed" >&2; exit 1; \
	else \
	  echo "lean proofs: no sorry/admit"; \
	fi

lean-native-report:
	@echo "native_decide code uses:"; \
	grep -rnE '(^|[^`[:alnum:]_])native_decide([^`[:alnum:]_]|$$)' lean --include='*.lean' --exclude-dir=.lake || true

lean-meta-check: lean-toolchain-check lean-no-sorry lean-native-report

lean-conformance-lint:
	@set -e; for e in $(LEAN_ENGINES); do \
	  m="lean/$$e/rust_conformance/Cargo.toml"; \
	  $(CARGO) fmt --manifest-path "$$m" --check; \
	  $(CARGO) clippy --quiet --manifest-path "$$m" --all-targets -- -D warnings; \
	done; \
	echo "lean conformance lint: ok"

lean-report: lean-meta-check
	@mkdir -p target/lean-report
	@{ \
	  echo "# Lean verification report"; \
	  echo; \
	  echo "Generated (UTC): $$(date -u +%Y-%m-%dT%H:%M:%SZ)"; \
	  echo; \
	  echo "## Engine projects"; \
	  for e in $(LEAN_ENGINES); do \
	    printf -- "- ldlt-%s: lean/%s/ (toolchain %s)\n" "$$e" "$$e" "$$(cat lean/$$e/lean-toolchain)"; \
	  done; \
	} > target/lean-report/summary.md
	@tar -czf target/lean-report/lean-sources.tar.gz \
	  --exclude=.lake --exclude=target --exclude=Cargo.lock \
	  lean/README.md lean/TRUST.md lean/LESSONS.md \
	  lean/*/README.md lean/*/*.lean lean/*/lakefile.toml \
	  lean/*/lean-toolchain lean/*/check_conformance.sh \
	  lean/*/rust_conformance/Cargo.toml lean/*/rust_conformance/src
	@echo "lean report: target/lean-report/{summary.md,lean-sources.tar.gz}"

lean-check-ttt:
	cd lean/ttt && PATH="$$HOME/.elan/bin:$$PATH" lake build ttt_conformance
	./lean/ttt/check_conformance.sh

lean-check-mines:
	cd lean/mines && PATH="$$HOME/.elan/bin:$$PATH" lake build mines_conformance
	./lean/mines/check_conformance.sh

lean-check-umpire:
	cd lean/umpire && PATH="$$HOME/.elan/bin:$$PATH" lake build umpire_conformance
	./lean/umpire/check_conformance.sh

lean-check-theseus:
	cd lean/theseus && PATH="$$HOME/.elan/bin:$$PATH" lake build theseus_conformance
	./lean/theseus/check_conformance.sh

lean-check-bym:
	cd lean/bym && PATH="$$HOME/.elan/bin:$$PATH" lake build bym_conformance
	./lean/bym/check_conformance.sh

lean-check-color-cube:
	cd lean/color-cube && PATH="$$HOME/.elan/bin:$$PATH" lake build color_cube_conformance
	./lean/color-cube/check_conformance.sh

lean-check-checkers:
	cd lean/checkers && PATH="$$HOME/.elan/bin:$$PATH" lake build checkers_conformance
	./lean/checkers/check_conformance.sh

lean-check-chess:
	cd lean/chess && PATH="$$HOME/.elan/bin:$$PATH" lake build chess_conformance
	./lean/chess/check_conformance.sh

clean:
	$(CARGO) clean
	rm -rf lean/ttt/.lake lean/ttt/rust_conformance/target \
	       lean/mines/.lake lean/mines/rust_conformance/target \
	       lean/umpire/.lake lean/umpire/rust_conformance/target \
	       lean/theseus/.lake lean/theseus/rust_conformance/target \
	       lean/bym/.lake lean/bym/rust_conformance/target \
	       lean/color-cube/.lake lean/color-cube/rust_conformance/target \
	       lean/checkers/.lake lean/checkers/rust_conformance/target \
	       lean/chess/.lake lean/chess/rust_conformance/target
