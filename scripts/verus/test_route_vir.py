#!/usr/bin/env python3
"""Controls for the Cargo argument routing used during release verification."""

import pathlib
import subprocess
import sys
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().with_name("route_vir.py")
SEPARATOR = "__VERUS_DRIVER_ARGS_SEP__"
WEAK_MEMORY = " __VERUS_DRIVER_ARGS_FOR_euhedral-weak-memory-1"
DATA_STRUCTURES = " __VERUS_DRIVER_ARGS_FOR_euhedral-data-structures-2"
VERIFY_FLAGS = ["", "--VIA-CARGO", "import-dep-if-present=vstd", "--log", "vir"]
FLAGS = SEPARATOR.join(VERIFY_FLAGS)
DATA_FLAGS = SEPARATOR.join([
    "", "--VIA-CARGO", "import-dep-if-present=euhedral_weak_memory",
    *VERIFY_FLAGS[1:-2], "--VIA-CARGO", "import-dep-if-present=euhedral_data_structures",
    "--log", "vir",
])


class RouteVir(unittest.TestCase):
    def setUp(self):
        self.output = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory())) / "vir logs"
        self.env = {
            "REAL_CARGO": "/usr/bin/env",
            "VIR_OUTPUT": str(self.output),
            WEAK_MEMORY: FLAGS,
            DATA_STRUCTURES: DATA_FLAGS,
        }

    def invoke(self, *args):
        return subprocess.run([sys.executable, "-I", SCRIPT, *args], env=self.env, capture_output=True, text=True)

    def echo_cargo(self):
        self.env["REAL_CARGO"] = str(self.output.parent / "cargo")
        cargo = pathlib.Path(self.env["REAL_CARGO"])
        cargo.write_text(
            "#!/usr/bin/python3 -I\n"
            "import os, sys\n"
            "print(sys.argv[1:])\n"
            "for key, value in os.environ.items():\n"
            "    print(key + '=' + value)\n"
        )
        cargo.chmod(0o755)
        return cargo

    def test_each_root_gets_its_own_log_directory(self):
        cargo = self.echo_cargo()
        result = self.invoke("check", "--release")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("['check', '--release']", result.stdout)
        self.assertIn(f"CARGO={cargo}\n", result.stdout)
        for key, crate in [(WEAK_MEMORY, "euhedral_weak_memory"), (DATA_STRUCTURES, "euhedral_data_structures")]:
            self.assertIn(f"{key}={self.env[key]}{SEPARATOR}--log-dir{SEPARATOR}{self.output / crate}\n", result.stdout)

    def test_core_focus_routes_only_the_selected_package(self):
        key = " __VERUS_DRIVER_ARGS_FOR_euhedral-ingest-proofs-3"
        self.env["VIR_PACKAGE"] = "euhedral-ingest-proofs"
        self.env[key] = DATA_FLAGS
        self.env[WEAK_MEMORY] = "unverified dependency"
        self.env.pop(DATA_STRUCTURES)
        self.echo_cargo()
        result = self.invoke("check", "-p", "euhedral-ingest-proofs")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f"{key}={DATA_FLAGS}{SEPARATOR}--log-dir{SEPARATOR}{self.output / 'euhedral_ingest_proofs'}\n", result.stdout)

    def test_missing_or_ambiguous_routes_stop_before_cargo(self):
        self.env.pop(DATA_STRUCTURES)
        for extra_routes in ({}, {DATA_STRUCTURES: DATA_FLAGS, WEAK_MEMORY + "0": FLAGS}):
            with self.subTest(extra_routes=list(extra_routes)):
                self.env.update(extra_routes)
                result = self.invoke("check")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("expected a single Verus argument key", result.stderr)
                self.assertFalse(self.output.exists())

    def test_unexpected_flags_stop_before_cargo(self):
        for flags in (
            ["--log=vir"],
            ["--log", "vir"],
            ["", "--VIA-CARGO", "--log", "vir"],
            ["", "--VIA-CARGO", "--log-dir=/old", "--log", "vir"],
            ["--no-cheating", "--log-dir=/old", "--log", "vir"],
            ["--no-cheating", "--log", "vir", "--log", "vir"],
            ["--no-cheating", "--log", "vir", "--compile"],
        ):
            with self.subTest(flags=flags):
                self.env[DATA_STRUCTURES] = SEPARATOR.join(flags)
                result = self.invoke("check")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unexpected Verus arguments", result.stderr)
                self.assertFalse(self.output.exists())

    def test_stale_vir_is_refused(self):
        self.output.mkdir()
        stale = self.output / "crate.vir"
        stale.write_text("old log")
        result = self.invoke("check")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(stale.read_text(), "old log")

    def test_cargo_metadata_does_not_create_a_vir_directory(self):
        self.env["REAL_CARGO"] = "/bin/true"
        self.env.pop(DATA_STRUCTURES)
        result = self.invoke("metadata")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(self.output.exists())

    def test_cargo_failure_is_forwarded(self):
        self.env["REAL_CARGO"] = "/bin/false"
        result = self.invoke("check")
        self.assertEqual(result.returncode, 1)
        self.assertTrue(self.output.is_dir())
        self.assertEqual(result.stderr, "")


if __name__ == "__main__":
    unittest.main()
