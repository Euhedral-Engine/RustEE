#!/usr/bin/bash
# Stage one Bazel package without the generated Cargo BUILD package boundaries.
set -euo pipefail
layer=$1
case $layer in
    weak|structures|core) ;;
    *) echo "Unknown proof layer: $layer" >&2; exit 1 ;;
esac
memory_mib=22937
if [[ -v VERUS_MEMORY_GIB ]]; then
    if [[ ! $VERUS_MEMORY_GIB =~ ^[1-9][0-9]{0,5}$ ]]; then
        echo "VERUS_MEMORY_GIB must be a positive whole GiB request" >&2
        exit 1
    fi
    # The Bazel actions share the runner's lease with the server JVM.
    memory_mib=$((VERUS_MEMORY_GIB * 1024 * 70 / 100))
fi
work=$RUNNER_TEMP/verus-out
mkdir "$work"
cp .bazelversion "$work"
touch "$work/MODULE.bazel"
cp scripts/verus/proofs.bazel.in "$work/BUILD.bazel"
cp scripts/verus/verify.sh "$work"
cp -r "$RUNNER_TEMP/verus/verus-x86-linux" "$work/verus"
# The runner's shell proxies depend on job variables and can drop Verus driver flags.
cp "${CI_RUSTUP:-$(command -v rustup)}" "$work/verus/rustup"
mkdir "$work/.cargo"
cargo vendor --locked --versioned-dirs "$work/vendor" | sed 's|^directory = .*|directory = "vendor"|' >"$work/.cargo/config.toml"
/usr/bin/bash scripts/verus/pack_inputs.sh "$work"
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
bazel build --local_resources="memory=$memory_mib" --action_env=RUSTUP_HOME --action_env=RUSTUP_TOOLCHAIN \
    --action_env=PATH="$sysroot/bin:/usr/bin:/bin" "//:$layer"
mkdir vir
zstd -dc "bazel-bin/$layer.vir.zst" | tar -C vir -xf -
