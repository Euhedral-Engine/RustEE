#!/usr/bin/env bash
# Only the picker may publish a selection. Both Bazel warmups are optional.
set -euo pipefail

if [[ ! ${FORGE_WINDOWS_IMAGE:-} =~ ^sha256:[0-9a-f]{64}$ ]]; then
  echo "Windows image fingerprint unavailable. Running all Windows targets."
  exit 0
fi

warmup=
trap '
  if [[ -n $warmup ]]; then
    kill "$warmup" 2>/dev/null || true
    wait "$warmup" || true
  fi
  exit 1
' HUP INT TERM
bazel query //... >/dev/null &
warmup=$!
interpreter=$(mise exec python@3.12.12 -- python -I -c 'import sys; print(sys.executable)' | tr -d '\r') || interpreter=
wait "$warmup" || echo "Bazel warmup failed. Trying normal analysis."
warmup=
test -n "$interpreter" || exit 0
interpreter=$(cygpath -u "$interpreter") || exit 0
test -x "$interpreter" || exit 0

results=$(mktemp) || exit 0
native_results=$(cygpath -w "$results") || exit 0
echo "WINDOWS_PICKER_PYTHON=$interpreter" >> "$GITHUB_ENV"
echo "BAZEL_RESULTS=$native_results" >> "$GITHUB_ENV"

# Load the secondary server's toolchain while the picker analyzes the primary.
bash scripts/ci/windows_clippy.sh warm &
warmup=$!
"$interpreter" -I scripts/ci/windows_picker.py || echo "Running all Windows targets after analysis failed."
wait "$warmup" || echo "Clippy warmup failed. Running the normal build."
