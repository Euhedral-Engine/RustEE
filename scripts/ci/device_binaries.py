#!/usr/bin/env python3
"""Passes a crate's `--features cuda` test binaries from the job that built them to the job that runs them on the card.

  device_binaries.py pack DIR           reads `cargo test ... --no-run --message-format=json` on stdin; copies each test
                                        executable into DIR and writes DIR/manifest.json
  device_binaries.py run DIR PACKAGE    runs PACKAGE's binaries from DIR the way cargo does (working directory the
                                        package's, CARGO_MANIFEST_DIR set), printing cargo's `Running` line before each

The `Running tests/NAME.rs` lines are what device_check.py reads. Doctests are not binaries: the caller runs
`cargo test --doc`. Run from the repository root, at the path the binaries were built at (they embed it).
"""
import json
import os
import shutil
import subprocess
import sys

MANIFEST = "manifest.json"


def test_binaries(messages):
    """The test executables in cargo's JSON messages as (package, package dir, label, executable path), the library's
    unit tests first and then the integration tests by name. A package is named as its directory is."""
    found = []
    for line in messages:
        if not line.startswith("{"):
            continue
        message = json.loads(line)
        if message.get("reason") != "compiler-artifact" or not message.get("profile", {}).get("test"):
            continue
        executable = message.get("executable")
        if not executable:
            continue
        package_dir = os.path.dirname(message["manifest_path"])
        package = os.path.basename(package_dir)
        source = os.path.relpath(message["target"]["src_path"], package_dir)
        label = f"unittests {source}" if "lib" in message["target"]["kind"] else source
        found.append((package, package_dir, label, executable))
    return sorted(found, key=lambda b: (b[0], not b[2].startswith("unittests"), b[2]))


def pack(directory, messages):
    os.makedirs(directory, exist_ok=True)
    entries = []
    for package, package_dir, label, executable in test_binaries(messages):
        name = os.path.basename(executable)
        shutil.copy2(executable, os.path.join(directory, name))
        entries.append({"package": package, "dir": os.path.relpath(package_dir), "label": label, "file": name})
    with open(os.path.join(directory, MANIFEST), "w") as f:
        json.dump(entries, f, indent=1)
    return entries


def run(directory, package):
    """Runs the package's binaries in order; returns the first failing exit code, else 0 (and 1 when it has none)."""
    with open(os.path.join(directory, MANIFEST)) as f:
        entries = [e for e in json.load(f) if e["package"] == package]
    if not entries:
        print(f"device_binaries: no test binary of {package} in {directory}")
        return 1
    for entry in entries:
        path = os.path.join(os.path.abspath(directory), entry["file"])
        os.chmod(path, 0o755)
        package_dir = os.path.abspath(entry["dir"])
        print(f"     Running {entry['label']} ({entry['file']})", flush=True)
        env = {**os.environ, "CARGO_MANIFEST_DIR": package_dir, "CARGO_PKG_NAME": package}
        code = subprocess.run([path, "--nocapture"], cwd=package_dir, env=env).returncode
        if code != 0:
            return code
    return 0


def main(argv):
    if len(argv) == 3 and argv[1] == "pack":
        pack(argv[2], sys.stdin)
        return 0
    if len(argv) == 4 and argv[1] == "run":
        return run(argv[2], argv[3])
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
