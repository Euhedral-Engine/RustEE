"""Analyze the same package and source archives used by release proof jobs."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from action_graph import SourceInputs, file_key


PROOF_CRATES = {
    "weak": "euhedral-weak-memory",
    "structures": "euhedral-data-structures",
    "core": "euhedral-core",
}
PROOF_SCRIPTS = (
    "check_verified.py", "macro_bindings.py", "measure_step.py", "pack_inputs.sh",
    "post_checks.py", "release.sh", "route_vir.py", "source_functions.py",
    "source_modules.py", "vir_trust.py",
)
PROBE_DRIVER = "scripts/verus/capture_probe.py"
PINS = ("Cargo.lock", "mise.toml", "rust-toolchain.toml", "scripts/ci/verus-version")


def proof_inventory():
    common = tuple(f"scripts/verus/{name}" for name in PROOF_SCRIPTS) + PINS
    return {
        f"verus/{crate}": {
            "job": "verus", "step": "verus", "kind": "build",
            "targets": [f"//:{layer}"], "flags": [],
            "harness": common + (("scripts/verus/probes.py", PROBE_DRIVER) if layer == "weak" else ()),
            "executable_inputs": (PROBE_DRIVER,) if layer == "weak" else (),
        }
        for layer, crate in PROOF_CRATES.items()
    }


def stage(workspace, package):
    for source, name in (
        (".bazelversion", ".bazelversion"),
        ("scripts/verus/proofs.bazel.in", "BUILD.bazel"),
        ("scripts/verus/verify.sh", "verify.sh"),
    ):
        shutil.copyfile(workspace / source, package / name)
    (package / "MODULE.bazel").touch()
    # Release downloads and vendors these pinned payloads before invoking Bazel.
    # Analysis uses their identities and never downloads or executes the verifier.
    for directory, name, paths in (
        ("verus", "archive.pin", ("scripts/ci/verus-version",)),
        ("vendor", "cargo.pin", ("Cargo.lock",)),
        (".cargo", "config.pin", ("Cargo.lock",)),
    ):
        folder = package / directory
        folder.mkdir()
        (folder / name).write_text("\n".join(file_key(workspace / path) for path in paths))
    (package / "toolchain.sha256").write_text("\n".join(
        file_key(workspace / path) for path in ("rust-toolchain.toml", "mise.toml")
    ))
    subprocess.run(
        ["/usr/bin/bash", "scripts/verus/pack_inputs.sh", str(package)],
        cwd=workspace, check=True, timeout=120,
    )


def proof_digests(workspace, bazel, rows):
    subprocess.run(
        [sys.executable, "-I", "scripts/verus/vir_trust.py", "--check-inventory"],
        cwd=workspace, check=True, timeout=120,
    )
    target = workspace / "target"
    target.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="verus-digest-", dir=target) as directory:
        package = Path(directory)
        stage(workspace, package)
        staged = bazel.for_proofs(package)
        try:
            flags = (
                "--action_env=RUSTUP_HOME=/toolchain/rustup",
                "--action_env=RUSTUP_TOOLCHAIN=pinned",
                "--action_env=PATH=/toolchain/bin:/usr/bin:/bin",
            )
            graph = staged.graph(flags, {root for roots, _ in rows.values() for root in roots})
            sources = SourceInputs(package, staged.output_base())
            try:
                return {
                    name: graph.digest(roots, sources, extra, "Genrule")
                    for name, (roots, extra) in rows.items()
                }
            finally:
                graph.clear_cache()
        finally:
            staged.shutdown()
