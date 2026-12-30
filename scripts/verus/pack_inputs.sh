#!/usr/bin/bash
# Normalize checkout metadata so identical sources have identical Bazel inputs.
set -euo pipefail
work=$1
pack() {
    tar --sort=name --mtime=@0 --owner=0 --group=0 --mode='u+rwX,go+rX,go-w' -cf "$work/$1.tar" "${@:2}"
}
pack workspace Cargo.toml Cargo.lock mise.toml scripts/ci/verus-version scripts/verus/{route_vir,check_verified}.py \
    euhedral-*/Cargo.toml euhedral-{memory,gpu}/examples
pack weak euhedral-weak-memory
# Hashing hosts the separate workspace trust check. Data structures mounts proof clients under tests.
pack structures --exclude=euhedral-hashing/tests --exclude=euhedral-hashing/BUILD.bazel \
    --exclude=euhedral-hashing/verus-files.toml euhedral-data-structures euhedral-hashing
pack core euhedral-core euhedral-ingest-proofs euhedral-hardware-utils
pack verus -C "$work" verus
pack vendor -C "$work" vendor .cargo
