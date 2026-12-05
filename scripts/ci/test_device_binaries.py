#!/usr/bin/env python3
"""Tests for device_binaries.py: run with `python3 scripts/ci/test_device_binaries.py`."""

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import device_binaries


def artifact(root, name, source, kind, test=True):
    exe = os.path.join(root, "target", name)
    with open(exe, "w") as f:
        f.write('#!/bin/sh\n[ "$(pwd)" = "$CARGO_MANIFEST_DIR" ] && [ "$1" = --nocapture ] || exit 9\nexit ${EXIT:-0}\n')
    return json.dumps({
        "reason": "compiler-artifact", "manifest_path": os.path.join(root, "euhedral-gpu", "Cargo.toml"),
        "target": {"kind": [kind], "src_path": os.path.join(root, "euhedral-gpu", source)},
        "profile": {"test": test}, "executable": exe})


class DeviceBinaries(unittest.TestCase):
    def setUp(self):
        self.root = os.path.realpath(tempfile.mkdtemp())
        os.makedirs(os.path.join(self.root, "target"))
        os.makedirs(os.path.join(self.root, "euhedral-gpu"))
        self.cwd = os.getcwd()
        os.chdir(self.root)
        self.addCleanup(os.chdir, self.cwd)

    def messages(self):
        return [
            "Compiling noise",
            artifact(self.root, "cuda_b-2", "tests/cuda_b.rs", "test"),
            artifact(self.root, "cuda_a-1", "tests/cuda_a.rs", "test"),
            artifact(self.root, "lib-3", "src/lib.rs", "lib"),
            artifact(self.root, "dep-4", "src/lib.rs", "lib", test=False),
        ]

    def test_pack_keeps_only_test_executables_in_cargos_order(self):
        entries = device_binaries.pack("out.tar.zst", self.messages(), strip=False)
        self.assertEqual([e["label"] for e in entries], ["unittests src/lib.rs", "tests/cuda_a.rs", "tests/cuda_b.rs"])

    def test_run_prints_the_running_line_and_runs_in_the_package_directory(self):
        device_binaries.pack("out.tar.zst", self.messages(), strip=False)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(device_binaries.run("out.tar.zst", "euhedral-gpu"), 0)
        self.assertIn("Running tests/cuda_a.rs (cuda_a-1)", out.getvalue())
        self.assertIn("Running unittests src/lib.rs (lib-3)", out.getvalue())

    def test_run_stops_at_the_first_failing_binary(self):
        device_binaries.pack("out.tar.zst", self.messages(), strip=False)
        os.environ["EXIT"] = "3"
        self.addCleanup(os.environ.pop, "EXIT")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(device_binaries.run("out.tar.zst", "euhedral-gpu"), 3)
        self.assertEqual(out.getvalue().count("Running"), 1)

    def test_a_run_elsewhere_than_the_build_path_is_refused(self):
        device_binaries.pack("out.tar.zst", self.messages(), strip=False)
        os.makedirs("elsewhere")
        os.chdir("elsewhere")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(device_binaries.run("../out.tar.zst", "euhedral-gpu"), 1)
        self.assertIn("were built in", out.getvalue())
        self.assertNotIn("Running", out.getvalue())

    def test_a_package_with_no_binary_fails(self):
        device_binaries.pack("out.tar.zst", self.messages(), strip=False)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(device_binaries.run("out.tar.zst", "euhedral-memory"), 1)


if __name__ == "__main__":
    unittest.main()
