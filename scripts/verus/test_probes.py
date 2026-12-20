#!/usr/bin/env python3
"""Probe isolation, release flags, diagnostics and machine trust checks."""

import contextlib
import io
import pathlib
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

PROBES = pathlib.Path(__file__).resolve().parent / "probes.py"
sys.path.insert(0, str(PROBES.parent))
import probes  # noqa: E402


class CaseDiagnostics(unittest.TestCase):
    def test_only_the_cases_own_error_span_matches(self):
        case = pathlib.Path("/src/case.rs parent/0/case.rs")
        error = "error: assertion failed"
        for path in [case, case.parent / "lib.rs", case.parent.parent / "1/case.rs"]:
            with self.subTest(path=path):
                result = probes.outcome(f"{error}\n   --> {path}:8:2", case)
                self.assertEqual(result == ("error", error), path == case)


class DriverCapture(unittest.TestCase):
    def test_only_verified_release_commands_are_accepted(self):
        args = ["verus", "rustc", "--crate-name", "probes", "src/lib.rs", "-C", "opt-level=3", "--out-dir", "out"]
        key = " __VERUS_DRIVER_ARGS_FOR_probes-0.1.0-hash"
        env = {"CARGO_PKG_NAME": "probes", key: "__VERUS_DRIVER_ARGS_SEP__--no-cheating"}
        probes.template((args, env), "probes")
        for argv, settings in [(args, env | {key: ""}), (args, {}), (args + ["-Coverflow-checks=yes"], env),
                               (args[:-2], env), (args + ["-C", "opt-level=0"], env)]:
            with self.subTest(argv=argv, settings=settings), self.assertRaises(SystemExit):
                probes.template((argv, settings), "probes")


class ParallelCases(unittest.TestCase):
    def test_out_of_order_verification_reports_the_right_case_in_source_order(self):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            (root / "src").mkdir()
            (root / "src/lib.rs").write_text("pub mod case;")
            (root / "Cargo.toml").write_text('[package]\nname = "probes"')
            (root / "cases").mkdir()
            cases = [root / "cases" / f"{name}.rs" for name in ("a", "b")]
            for case in cases:
                case.write_text(f"// expect: error error: {case.stem}")
            second = threading.Event()

            def verify(args, **kwargs):
                folder = pathlib.Path(args[1]).parent
                file = folder / "case.rs"
                error = file.read_text().removeprefix("// expect: error ")
                if error == "error: a":
                    self.assertTrue(second.wait(10), "second verifier never started")
                else:
                    second.set()
                self.assertEqual(folder, pathlib.Path(args[3]).parent)
                self.assertEqual((folder / "lib.rs").read_text(), "pub mod case;")
                return subprocess.CompletedProcess(args, 1, "", f"{error}\n --> {file}:2:1")

            command = (["verus", "src/lib.rs", "--out-dir", "original"], {}, "")
            with (patch.object(probes, "prepare", return_value=command),
                  patch.object(probes.os, "cpu_count", return_value=2),
                  patch.object(subprocess, "run", verify),
                  contextlib.redirect_stdout(io.StringIO()) as output):
                self.assertEqual(list(probes.run_suite(root, [], cases, {})), [True, True])
            self.assertLess(output.getvalue().index("a:"), output.getvalue().index("b:"))
            self.assertFalse((root / "src/case.rs").exists())


class IsolatedImport(unittest.TestCase):
    def test_it_finds_its_sibling_modules_under_isolated_mode(self):
        code = "import runpy, sys; runpy.run_path(sys.argv[1], run_name='probes')"
        done = subprocess.run([sys.executable, "-I", "-c", code, str(PROBES)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)


class MachinePins(unittest.TestCase):
    MODULE = "probes::case::Store"

    def problems(self, found_items, pinned_items):
        found = {(self.MODULE, "external_body"): sum(found_items.values())}
        by_item = {(self.MODULE, "external_body"): found_items}
        pinned = {(self.MODULE, "external_body"): (sum(pinned_items.values()), pinned_items)}
        return probes.pin_problems("probes", ["Store"], found, by_item, pinned)

    def test_the_same_count_in_other_items_fails(self):
        # A trusted lemma in place of a generated one keeps the module's count.
        problems = self.problems({"impl&%10::initialize_inductive": 1}, {"impl&%10::lemma_msg_full_matches": 1})
        self.assertEqual(len(problems), 2, problems)

    def test_the_pinned_items_pass(self):
        self.assertEqual(self.problems({"impl&%7::id": 1}, {"impl&%7::id": 1}), [])

    def test_an_unverified_function_in_the_case_module_is_held_to_its_pinned_items(self):
        # The `const _` objective_tokens! writes beside the machine passes as pinned; another function in its place fails.
        key = ("probes::case", "external_fn")
        pinned = {key: (1, {"_": 1})}
        self.assertEqual(probes.pin_problems("probes", ["Store"], {key: 1}, {key: {"_": 1}}, pinned), [])
        problems = probes.pin_problems("probes", ["Store"], {key: 1}, {key: {"sneak": 1}}, pinned)
        self.assertEqual(len(problems), 2, problems)


class VerifierAttributes(unittest.TestCase):
    def test_a_verifier_attribute_is_found_and_a_verified_name_is_not(self):
        self.assertTrue(probes.NAMES_VERIFIER.search("#[verifier::external_body]\nfn f() {}"))
        self.assertTrue(probes.NAMES_VERIFIER.search("#[verifier(external_body)]"))
        self.assertFalse(probes.NAMES_VERIFIER.search("#[verus_verify]\nfn verified() {}"))


if __name__ == "__main__":
    unittest.main()
