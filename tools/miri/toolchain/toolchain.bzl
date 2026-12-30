"""The nightly Miri toolchain and cached offline sysroot."""

MiriToolchainInfo = provider(
    doc = "Offline Miri executables, sysroot, and workspace Cargo sources.",
    fields = ["cargo", "rustc", "miri", "cargo_miri", "sysroot", "vendor", "files"],
)

def _miri_transition_impl(_settings, _attr):
    return {"//tools/miri/toolchain:distribution": "@miri_nightly//:files"}

miri_transition = transition(
    implementation = _miri_transition_impl,
    inputs = [],
    outputs = ["//tools/miri/toolchain:distribution"],
)

def _sysroot_impl(ctx):
    distribution = ctx.attr._distribution[DefaultInfo].files
    binaries = {file.basename: file for file in distribution.to_list() if file.dirname.endswith("/bin")}
    sysroot = ctx.actions.declare_directory(ctx.label.name)
    ctx.actions.run_shell(
        inputs = depset(
            direct = [ctx.file._rust_src_lock, ctx.file._sysroot_vendor],
            transitive = [distribution, ctx.attr._sysroot_vendor_files[DefaultInfo].files],
        ),
        outputs = [sysroot],
        arguments = [
            binaries["cargo"].path,
            binaries["rustc"].path,
            binaries["miri"].path,
            ctx.file._rust_src_lock.dirname,
            ctx.file._sysroot_vendor.dirname,
            sysroot.path,
        ],
        command = """
set -eu
root="$PWD"
export CARGO="$root/$1"
export RUSTC="$root/$2"
export MIRI="$root/$3"
export MIRI_LIB_SRC="$root/$4"
vendor="$root/$5"
output="$root/$6"
scratch=$(mktemp -d "$output.work.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
export HOME="$scratch"
export CARGO_HOME="$scratch/cargo"
export CARGO_NET_OFFLINE=true
export TMPDIR="$scratch"
export XDG_CACHE_HOME="$scratch/cache"
export PATH="$(dirname "$CARGO"):/usr/bin:/bin"
mkdir -p "$CARGO_HOME"
cat > "$CARGO_HOME/config.toml" <<CONFIG
[source.crates-io]
replace-with = "bazel-vendor"
[source.bazel-vendor]
directory = "$vendor"
CONFIG
cd "$scratch"
built_sysroot=$("$CARGO" miri setup --print-sysroot --target x86_64-unknown-linux-gnu)
mkdir -p "$output"
cp -a "$built_sysroot/." "$output/"
""",
        mnemonic = "MiriSysroot",
        progress_message = "Building pinned Miri sysroot %{label}",
        execution_requirements = {"block-network": "1"},
    )
    return [
        DefaultInfo(files = depset([sysroot])),
        MiriToolchainInfo(
            cargo = binaries["cargo"],
            rustc = binaries["rustc"],
            miri = binaries["miri"],
            cargo_miri = binaries["cargo-miri"],
            sysroot = sysroot,
            vendor = ctx.file._workspace_vendor,
            files = depset(
                direct = [sysroot, ctx.file._workspace_vendor],
                transitive = [distribution, ctx.attr._workspace_vendor_files[DefaultInfo].files],
            ),
        ),
    ]

miri_sysroot = rule(
    implementation = _sysroot_impl,
    cfg = miri_transition,
    attrs = {
        "_allowlist_function_transition": attr.label(default = "@bazel_tools//tools/allowlists/function_transition_allowlist"),
        "_distribution": attr.label(default = ":distribution"),
        "_rust_src_lock": attr.label(default = "@miri_nightly//:lib/rustlib/src/rust/library/Cargo.lock", allow_single_file = True),
        "_sysroot_vendor": attr.label(default = "@miri_sysroot_vendor//:vendor/.root", allow_single_file = True),
        "_sysroot_vendor_files": attr.label(default = "@miri_sysroot_vendor//:files"),
        "_workspace_vendor": attr.label(default = "@miri_workspace_vendor//:vendor/.root", allow_single_file = True),
        "_workspace_vendor_files": attr.label(default = "@miri_workspace_vendor//:files"),
    },
)
