#!/usr/bin/env bash
# Run the original Bazel invocation if no interpreter was prepared.
set -euo pipefail

if [ -n "${WINDOWS_PICKER_PYTHON:-}" ]; then
  exec "$WINDOWS_PICKER_PYTHON" -I scripts/ci/run_selected.py "$@"
fi

shift
kind=$1
shift
targets=()
while [ "$1" != -- ]; do
  targets+=("$1")
  shift
done
shift
exec bazel "$kind" "${targets[@]}" "$@"
