SHELL := /bin/sh
CARGO ?= cargo

CRATES := ldlt-chess ldlt-checkers ldlt-mines ldlt-color-cube \
          ldlt-bym ldlt-theseus ldlt-umpire ldlt-ttt

.PHONY: help check test lint fmt fmt-check clippy wasm package-check package-list clean

help:
	@printf '%s\n' \
	  '  make check          test + lint' \
	  '  make test           cargo test --workspace' \
	  '  make lint           fmt check + clippy -D warnings' \
	  '  make fmt            format all crates' \
	  '  make fmt-check      verify formatting' \
	  '  make clippy         clippy with warnings denied' \
	  '  make wasm           build workspace for wasm32-unknown-unknown' \
	  '  make package-check  package --list for the eight library crates' \
	  '  make clean          remove build artifacts'

check: test lint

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

clean:
	$(CARGO) clean
