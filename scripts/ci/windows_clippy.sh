#!/usr/bin/env bash
# Run root-configured packages together and serialize the other configurations
# on a separate server. The primary stays warm for the Windows test suites.
set -euo pipefail

case "$1" in
  all|warm)
    packages=()
    for manifest in euhedral-*/Cargo.toml; do
      packages+=("${manifest%/Cargo.toml}")
    done ;;
  changed)
    read -r -a packages <<< "$CRATES $LINT_CRATES" ;;
  *) exit 2 ;;
esac

root=()
overrides=()
seen=" "
for crate in "${packages[@]}"; do
  [[ $seen == *" $crate "* ]] && continue
  seen+="$crate "
  if [[ -f "$crate/clippy.toml" ]]; then
    overrides+=("$crate")
  else
    root+=("//$crate:all")
  fi
done
[[ $seen != " " ]] || { echo "no crate selected for clippy"; exit 1; }

flags=(--config=ci --config=clippy --platforms=@euhedral_build//platforms:windows_x86_64)
secondary=()
if (( ${#root[@]} && ${#overrides[@]} )); then
  # Split the eight CI CPU units. Leave memory for both JVMs and the picker.
  flags+=(--local_resources=cpu=4 '--local_resources=memory=HOST_RAM*0.30' --symlink_prefix=/)
  secondary=(--output_base=C:/l)
fi

config=--@rules_rust//rust/settings:clippy.toml
if [[ $1 == warm ]]; then
  (( ${#secondary[@]} )) || exit 0
  crate=${overrides[0]}
  exec bazel "${secondary[@]}" build --nobuild "//$crate:all" "${flags[@]}" "$config=//$crate:clippy.toml"
fi

lint() {
  local settings=$1
  shift
  if [[ -n ${WINDOWS_PICKER_PYTHON:-} ]]; then
    exec "$WINDOWS_PICKER_PYTHON" -I scripts/ci/run_selected.py "${startup[@]}" windows-clippy build \
      "$@" -- "${flags[@]}" "$config=$settings"
  fi
  exec bazel "${startup[@]}" build "$@" "${flags[@]}" "$config=$settings"
}

# Each child writes only its group's BEP summaries. Append in configuration
# order after both groups finish, including evidence from failing invocations.
results=${BAZEL_RESULTS:-}
if [[ -n $results ]]; then
  output=$(cygpath -u "$results")
  : > "$output.overrides"
fi
root_pid=
override_pid=
trap '
  if [[ -n $root_pid ]]; then kill "$root_pid" 2>/dev/null || true; fi
  if [[ -n $override_pid ]]; then kill "$override_pid" 2>/dev/null || true; fi
  wait || true
  exit 1
' HUP INT TERM
status=0
startup=()
if (( ${#root[@]} )); then
  lint //:clippy.toml "${root[@]}" &
  root_pid=$!
fi

if [[ -n $results ]]; then
  export BAZEL_RESULTS="$results.overrides"
fi
startup=("${secondary[@]}")
for crate in "${overrides[@]}"; do
  lint "//$crate:clippy.toml" "//$crate:all" &
  override_pid=$!
  wait "$override_pid" || status=$?
  override_pid=
done
if [[ -n $root_pid ]]; then
  wait "$root_pid" || status=$?
  root_pid=
fi
if [[ -n $results ]]; then
  cat "$output.overrides" >> "$output"
  rm -f "$output.overrides"
fi
exit "$status"
