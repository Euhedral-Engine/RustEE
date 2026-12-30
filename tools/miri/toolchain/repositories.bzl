"""Checked downloads for the Miri toolchain and offline Cargo sources."""

_HOST = "x86_64-unknown-linux-gnu"
_DATE = "2026-10-26"
_COMPONENTS = {
    "cargo": ("cargo", _HOST, "7d7a0928ebd05b7bae9f4b9101419ecfe4f797cf3e6eae1170062c5b6bb9784f"),
    "rustc": ("rustc", _HOST, "59e4f45c7b2e50d68bc14ad7e3865417e69192f6e45067579f557fdee4eca54f"),
    "rust-std": ("rust-std-" + _HOST, _HOST, "8ffa68a0a99984ffaf9e77c0b0c68c681813f68f2f5f4a8e0abf8d9c479f1f81"),
    "miri": ("miri-preview", _HOST, "72ad3b12c4176867c009d55804a967ddeab61a352ca08493e6605992905c27ff"),
    "rust-src": ("rust-src", "", "1a0fea4df1fec5fc9569fbe087f6ae33c3ced518b46fb72e962d1d2926e41284"),
}

def _toolchain_impl(ctx):
    pin = ctx.read(ctx.attr.pin).strip()
    if pin != "nightly-" + _DATE:
        fail("Update the Bazel Miri component digests to match " + pin)

    for package, (component, host, digest) in _COMPONENTS.items():
        archive = package + "-nightly" + ("-" + host if host else "")
        ctx.download_and_extract(
            url = "https://static.rust-lang.org/dist/{}/{}.tar.xz".format(_DATE, archive),
            sha256 = digest,
            strip_prefix = archive + "/" + component,
        )
    ctx.file("BUILD.bazel", """
package(default_visibility = ["//visibility:public"])
exports_files(["bin/cargo", "bin/cargo-miri", "bin/miri", "bin/rustc", "lib/rustlib/src/rust/library/Cargo.lock"])
filegroup(name = "files", srcs = glob(["bin/**", "lib/**"]))
""")

miri_toolchain_repository = repository_rule(
    implementation = _toolchain_impl,
    attrs = {"pin": attr.label(mandatory = True, allow_single_file = True)},
)

def _lock_packages(lock):
    packages = []
    for package in lock.split("[[package]]")[1:]:
        fields = {}
        for line in package.splitlines():
            key, separator, value = line.partition(" = ")
            if separator and key in ["name", "version", "source", "checksum"]:
                fields[key] = json.decode(value)
        _, separator, dependencies = package.partition("dependencies = [")
        fields["dependencies"] = json.decode("[" + dependencies.partition("]")[0].rstrip().rstrip(",") + "]") if separator else []
        packages.append(fields)
    return packages

def _vendor_impl(ctx):
    for fields in _lock_packages(ctx.read(ctx.attr.lock)):
        if "source" not in fields:
            continue
        if fields["source"] != "registry+https://github.com/rust-lang/crates.io-index":
            fail("Unsupported Miri Cargo source " + fields["source"])

        name = fields["name"]
        version = fields["version"]
        digest = fields["checksum"]
        directory = name + "-" + version
        ctx.download_and_extract(
            url = "https://static.crates.io/crates/{}/{}.crate".format(name, directory),
            output = "vendor/" + directory,
            sha256 = digest,
            strip_prefix = directory,
            type = "tar.gz",
        )
        ctx.file("vendor/" + directory + "/.cargo-checksum.json", json.encode({
            "files": {},
            "package": digest,
        }))

    ctx.file("vendor/.root", "")
    ctx.file("BUILD.bazel", """
package(default_visibility = ["//visibility:public"])
exports_files(["vendor/.root"])
filegroup(name = "files", srcs = glob(["vendor/**"]))
""")

miri_vendor_repository = repository_rule(
    implementation = _vendor_impl,
    attrs = {"lock": attr.label(mandatory = True, allow_single_file = True)},
)


def _miri_rules_impl(ctx):
    for filename, source in ctx.attr.files.items():
        ctx.symlink(source, filename)
    local_dependencies = {
        package["name"]: [dependency.split(" ")[0] for dependency in package["dependencies"]]
        for package in _lock_packages(ctx.read(ctx.attr.lock))
        if "source" not in package
    }
    shards = json.decode(ctx.read(ctx.attr.shards))
    ctx.file("inputs.bzl", "LOCAL_DEPENDENCIES = {}\nCOMMANDS = {}\n".format(
        repr(local_dependencies),
        repr({shard["name"]: shard["commands"] for shard in shards}),
    ))


miri_rules_repository = repository_rule(
    implementation = _miri_rules_impl,
    attrs = {
        "files": attr.string_keyed_label_dict(mandatory = True),
        "lock": attr.label(mandatory = True, allow_single_file = True),
        "shards": attr.label(mandatory = True, allow_single_file = True),
    },
)
