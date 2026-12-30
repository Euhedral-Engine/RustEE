#!/usr/bin/bash
# Stage one Bazel package without the generated Cargo BUILD package boundaries.
set -euo pipefail
layer=$1
case $layer in
    weak|structures|core) ;;
    *) echo "Unknown proof layer: $layer" >&2; exit 1 ;;
esac
work=$RUNNER_TEMP/verus-out
mkdir "$work"
cp .bazelversion "$work"
touch "$work/MODULE.bazel"
cp scripts/verus/proofs.bazel.in "$work/BUILD.bazel"
cp scripts/verus/verify.sh "$work"
pack() {
    tar --sort=name --mtime=@0 --owner=0 --group=0 --mode='u+rwX,go+rX,go-w' -cf "$work/$1.tar" "${@:2}"
}
pack workspace Cargo.toml Cargo.lock mise.toml scripts/ci/verus-version scripts/verus/{route_vir,check_verified}.py \
    euhedral-*/Cargo.toml euhedral-{memory,gpu}/examples
pack weak euhedral-weak-memory
pack structures euhedral-data-structures euhedral-hashing
pack core euhedral-core euhedral-ingest-proofs euhedral-hardware-utils
cp -r "$RUNNER_TEMP/verus/verus-x86-linux" "$work/verus"
# The runner's shell proxies depend on job variables and can drop Verus driver flags.
cp "${CI_RUSTUP:-$(command -v rustup)}" "$work/verus/rustup"
pack verus -C "$work" verus
mkdir "$work/.cargo"
cargo vendor --locked --versioned-dirs "$work/vendor" | sed 's|^directory = .*|directory = "vendor"|' >"$work/.cargo/config.toml"
pack vendor -C "$work" vendor .cargo
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
RUSTUP_TOOLCHAIN=$(rustup show active-toolchain | cut -d' ' -f1)
export RUSTUP_TOOLCHAIN
sysroot=$(rustc --print sysroot)
(
    rustc -vV
    cargo -V
    cd "$sysroot"
    find bin lib -type f -print0 | sort -z | xargs -0 sha256sum
) >"$work/toolchain.sha256"
cd "$work"
bazel build --local_resources=memory=22937 --action_env=RUSTUP_HOME --action_env=RUSTUP_TOOLCHAIN \
    --action_env=PATH="$sysroot/bin:/usr/bin:/bin" "//:$layer"
mkdir vir
zstd -dc "bazel-bin/$layer.vir.zst" | tar -C vir -xf -
