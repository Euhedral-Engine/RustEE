"""Native Bazel Miri test shards."""

load("//tools/miri/toolchain:toolchain.bzl", "MiriToolchainInfo")

def _rust_miri_test_impl(ctx):
    toolchain = ctx.attr._toolchain[MiriToolchainInfo]
    launcher = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.expand_template(
        template = ctx.file._launcher,
        output = launcher,
        substitutions = {
            "{cargo}": toolchain.cargo.short_path,
            "{miri}": toolchain.miri.short_path,
            "{rustc}": toolchain.rustc.short_path,
            "{seed_range}": ctx.attr.seed_range,
            "{shard}": ctx.attr.shard.replace("'", "'\"'\"'"),
            "{sysroot}": toolchain.sysroot.short_path,
            "{vendor}": toolchain.vendor.short_path,
            "{workspace}": ctx.workspace_name,
        },
        is_executable = True,
    )
    return DefaultInfo(
        executable = launcher,
        runfiles = ctx.runfiles(
            files = [ctx.file._runner, ctx.file._shards, ctx.file._validation, ctx.file._lock],
            transitive_files = depset(transitive = [
                ctx.attr._workspace[DefaultInfo].files,
                toolchain.files,
            ]),
        ),
    )

rust_miri_test = rule(
    implementation = _rust_miri_test_impl,
    test = True,
    attrs = {
        "seed_range": attr.string(),
        "shard": attr.string(),
        "_launcher": attr.label(default = ":launcher.sh", allow_single_file = True),
        "_lock": attr.label(default = "//:Cargo.lock", allow_single_file = True),
        "_runner": attr.label(default = ":runner.py", allow_single_file = True),
        "_shards": attr.label(default = "//scripts/ci:miri-shards.json", allow_single_file = True),
        "_toolchain": attr.label(default = "//tools/miri/toolchain:sysroot", providers = [MiriToolchainInfo]),
        "_validation": attr.label(default = "//scripts/ci:miri_build.py", allow_single_file = True),
        "_workspace": attr.label(default = "//:workspace_sources"),
    },
)
