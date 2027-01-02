#!/usr/bin/bash
# Start with an empty target directory and no user Cargo configuration.
set -euo pipefail
archive=$PWD/$1
package=$2
crate=$3
mode=$4
feature_list=$5
shift 5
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
while IFS= read -r target; do
    mkdir -p "${target%/*}"
    echo 'compile_error!("missing proof input for this workspace dependency");' >"$target"
done < "$root/targets.txt"
for input in "$@"; do
    member=${input#member-}
    rm -rf -- "${member%.tar}"
    tar xf "$root/$input"
done
features=()
if [[ "$feature_list" != "-" ]]; then
    features=(--features "$feature_list")
fi
expected=("$package")
if [[ "$mode" == "verify" ]]; then
    expected=(vstd "$package")
fi
REAL_CARGO="$(command -v cargo)" CARGO="$PWD/scripts/verus/route_vir.py" VIR_OUTPUT="$work/vir" VIR_PACKAGE="$package" \
    cargo-verus verus "$mode" --locked --release -p "$package" "${features[@]}" -- --log vir </dev/null 2>&1 | tee verify.log
/usr/bin/python3 -I scripts/verus/check_verified.py verify.log "${expected[@]}"
log="$crate/crate.vir"
test -s "vir/$log"
tar --mtime=@0 --owner=0 --group=0 -cf - verify.log -C vir "$log" | zstd -q -1 >"$archive"
