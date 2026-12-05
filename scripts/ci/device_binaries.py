#!/usr/bin/env python3
"""Passes a crate's `--features cuda` test binaries from the job that built them to the job that runs them on the card.

  device_binaries.py pack ARCHIVE       reads `cargo test ... --no-run --message-format=json` on stdin; copies each test
                                        executable, debug info stripped, into ARCHIVE (a .tar.zst)
  device_binaries.py run ARCHIVE PACKAGE runs PACKAGE's binaries from ARCHIVE the way cargo does (working directory the
                                        package's, CARGO_MANIFEST_DIR set), printing cargo's `Running` line before each

The `Running tests/NAME.rs` lines are what device_check.py reads. Run from the repository root, at the path the
binaries were built at (they embed it).
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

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


def pack(archive, messages, strip=True):
    """Writes the test executables, debug info stripped (the symbols stay, so a panic still names its place), and a
    manifest that records the repository root into one zstd tarball."""
    with tempfile.TemporaryDirectory() as staging:
        entries = []
        for package, package_dir, label, executable in test_binaries(messages):
            name = os.path.basename(executable)
            shutil.copy2(executable, os.path.join(staging, name))
            if strip:
                subprocess.run(["strip", "--strip-debug", os.path.join(staging, name)], check=True)
            entries.append({"package": package, "dir": os.path.relpath(package_dir), "label": label, "file": name})
        with open(os.path.join(staging, MANIFEST), "w") as f:
            json.dump({"root": os.getcwd(), "binaries": entries}, f, indent=1)
        subprocess.run(["tar", "--use-compress-program=zstd -T0 -3", "-C", staging, "-cf", archive, "."], check=True)
    return entries


def run(archive, package):
    """Runs the package's binaries in order; returns the first failing exit code, else 0 (and 1 when it has none, or
    when this is not the directory the binaries were built in: they embed that path)."""
    with tempfile.TemporaryDirectory() as directory:
        subprocess.run(["tar", "--use-compress-program=zstd -d", "--no-same-owner", "-C", directory, "-xf", archive], check=True)
        with open(os.path.join(directory, MANIFEST)) as f:
            manifest = json.load(f)
        if manifest["root"] != os.getcwd():
            print(f"device_binaries: the binaries were built in {manifest['root']} and this is {os.getcwd()}: they embed that path")
            return 1
        entries = [e for e in manifest["binaries"] if e["package"] == package]
        if not entries:
            print(f"device_binaries: no test binary of {package} in {archive}")
            return 1
        for entry in entries:
            path = os.path.join(directory, entry["file"])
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
