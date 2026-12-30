#!/usr/bin/bash
# Compile and run the workspace tests against the current checkout.
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch=${RUNNER_TEMP:-${TMPDIR:-target}}
mkdir -p "$scratch"
work=$(mktemp -d "$scratch/workspace-checks.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for suite in layering toolchain_pin lock_scanner verus_trust; do
    rustfmt --edition 2024 --check "tests/$suite.rs"
    "$(rustc --print sysroot)/bin/clippy-driver" --edition=2024 --test "tests/$suite.rs" -D warnings -o "$work/$suite"
    "$work/$suite"
done
