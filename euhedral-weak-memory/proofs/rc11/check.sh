#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
scratch_dir="$(cd -- "${1:?pass a writable scratch directory}" && pwd)"
build_dir="$(mktemp -d "$scratch_dir/rc11-full-fence.XXXXXXXX")"
trap 'rm -f -- "$build_dir"/{FullFence.v,FullFence.vo,FullFence.vok,FullFence.vos,FullFence.glob,.FullFence.aux}; rmdir -- "$build_dir"' EXIT

cp -- "$source_dir/FullFence.v" "$build_dir/"
cd -- "$build_dir"
coqc -q FullFence.v
coqchk -silent -o FullFence
