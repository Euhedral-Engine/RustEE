#!/usr/bin/bash
# Start with an empty target directory and no user Cargo configuration.
set -euo pipefail
layer=$1
archive=$PWD/$2
root=$PWD
work=$(mktemp -d "$(dirname "$archive")/proof.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export HOME=$work TMPDIR=$work CARGO_TARGET_DIR=$work/target CARGO_HOME=$work/.cargo
export CARGO_NET_OFFLINE=true CARGO_PROFILE_RELEASE_BUILD_OVERRIDE_OPT_LEVEL=1
export PATH="$work/verus:$PATH"
tar xf "$root/workspace.tar"
tar xf "$root/vendor.tar"
tar xf "$root/verus.tar"
# Cargo metadata needs a target for workspace members outside the selected dependency tree.
for manifest in euhedral-*/Cargo.toml; do
    mkdir -p "${manifest%/*}/src"
    echo 'compile_error!("missing proof input for this workspace dependency");' >"${manifest%/*}/src/lib.rs"
done
tar xf "$root/weak.tar"
mode=focus
features=(--features verus)
case $layer in
    weak)
        package=euhedral-weak-memory
        mode=verify
        features=()
        expected=(vstd "$package")
        ;;
    structures)
        package=euhedral-data-structures
        tar xf "$root/structures.tar"
        expected=("$package")
        ;;
    core)
        package=euhedral-ingest-proofs
        tar xf "$root/structures.tar"
        tar xf "$root/core.tar"
        expected=("$package")
        ;;
    *) echo "Unknown proof layer: $layer" >&2; exit 1 ;;
esac
REAL_CARGO="$(command -v cargo)" CARGO="$PWD/scripts/verus/route_vir.py" VIR_OUTPUT="$work/vir" VIR_PACKAGE="$package" \
    cargo-verus verus "$mode" --locked --release -p "$package" "${features[@]}" -- --log vir </dev/null 2>&1 | tee verify.log
/usr/bin/python3 -I scripts/verus/check_verified.py verify.log "${expected[@]}"
log="${package//-/_}/crate.vir"
test -s "vir/$log"
tar --mtime=@0 --owner=0 --group=0 -cf - verify.log -C vir "$log" | zstd -q -1 >"$archive"
