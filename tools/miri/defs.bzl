"""Native Bazel Miri test shards."""

load(":inputs.bzl", "LOCAL_DEPENDENCIES")
load("//toolchain:toolchain.bzl", "MiriToolchainInfo")

def _workspace_inputs(ctx):
    workspace = ctx.attr._workspace[DefaultInfo].files.to_list()
    if not ctx.attr.commands:
        return workspace, {}

    closure = {}
    for command in ctx.attr.commands:
        words = command.split(" ")
        options = words[:words.index("--")]
        package = options[options.index("-p") + 1]
        tests = closure.setdefault(package, {})
        if "--lib" in options:
            tests["--lib"] = True
        if "--test" in options:
            tests[options[options.index("--test") + 1]] = True
        if "--lib" not in options and "--test" not in options:
            tests["*"] = True

    for _ in LOCAL_DEPENDENCIES:
        for package in closure.keys():
            for dependency in LOCAL_DEPENDENCIES[package]:
                if dependency in LOCAL_DEPENDENCIES and dependency not in closure:
                    closure[dependency] = {}

    files = []
    stub_paths = []
    for file in workspace:
        package, _, relative = file.short_path.partition("/")
        if file.short_path == "Cargo.toml" or relative == "Cargo.toml":
            files.append(file)
        elif package in closure and relative != "BUILD.bazel" and _test_input(relative, closure[package]):
            files.append(file)
        elif package in LOCAL_DEPENDENCIES and package not in closure and _discovery_entry(relative):
            stub_paths.append(file.short_path)

    stubs = {}
    if stub_paths:
        # Cargo discovers every member before resolving the locked workspace.
        stub = ctx.actions.declare_file(ctx.label.name + ".outside_closure.rs")
        ctx.actions.write(stub, 'compile_error!("Miri compiled a package outside its input closure");\n')
        stubs = {path: stub for path in stub_paths}
    return files, stubs

def _discovery_entry(relative):
    if relative in ["src/lib.rs", "src/main.rs", "build.rs"]:
        return True
    if relative.startswith("src/bin/"):
        relative = relative[len("src/"):]
    parts = relative.split("/")
    if parts[0] not in ["bin", "examples", "benches"]:
        return False
    return (len(parts) == 2 and parts[1].endswith(".rs")) or (len(parts) == 3 and parts[2] == "main.rs")

def _test_input(relative, tests):
    if not relative.startswith("tests/") or "*" in tests:
        return True
    directory, _, rest = relative[len("tests/"):].partition("/")
    if not rest:
        return directory.endswith(".rs") and directory[:-3] in tests
    if directory == "common":
        return bool(tests)
    # Libraries can load modules from tests/unit and other support directories.
    return True

def _rust_miri_test_impl(ctx):
    toolchain = ctx.attr._toolchain[MiriToolchainInfo]
    sources, stubs = _workspace_inputs(ctx)
    launcher = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.expand_template(
        template = ctx.file._launcher,
        output = launcher,
        substitutions = {
            "{cargo}": toolchain.cargo.short_path,
            "{miri}": toolchain.miri.short_path,
            "{rustc}": toolchain.rustc.short_path,
            "{seed_range}": ctx.attr.seed_range,
            "{commands}": json.encode(ctx.attr.commands).replace("'", "'\"'\"'"),
            "{sysroot}": toolchain.sysroot.short_path,
            "{vendor}": toolchain.vendor.short_path,
            "{runner}": ctx.file._runner.short_path,
        },
        is_executable = True,
    )
    return DefaultInfo(
        executable = launcher,
        runfiles = ctx.runfiles(
            files = sources + [ctx.file._runner, ctx.file._validation, ctx.file._lock],
            symlinks = stubs,
            transitive_files = toolchain.files,
        ),
    )

rust_miri_test = rule(
    implementation = _rust_miri_test_impl,
    test = True,
    attrs = {
        "seed_range": attr.string(),
        "commands": attr.string_list(),
        "_launcher": attr.label(default = ":launcher.sh", allow_single_file = True),
        "_lock": attr.label(default = "@//:Cargo.lock", allow_single_file = True),
        "_runner": attr.label(default = ":runner.py", allow_single_file = True),
        "_toolchain": attr.label(default = "//toolchain:sysroot", providers = [MiriToolchainInfo]),
        "_validation": attr.label(default = ":miri_build.py", allow_single_file = True),
        "_workspace": attr.label(default = "@//:workspace_sources"),
    },
)
