#!/usr/bin/env python3
"""Tests of check_verified.py on the text of a CI run that only compiled the crates (every step passed, none verified)
and on the text of a run that verified them."""

import pathlib
import subprocess
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_verified  # noqa: E402

REQUIRED = ["vstd", "euhedral-weak-memory", "euhedral-data-structures"]
COMPILE_ONLY = HERE / "testdata" / "verus_compile_only.log"
VERIFIED = HERE / "testdata" / "verus_verified.log"


def run(path, required=REQUIRED):
    return subprocess.run(
        [sys.executable, "-I", str(HERE / "check_verified.py"), str(path), *required], capture_output=True, text=True
    )


class CheckVerified(unittest.TestCase):
    def test_a_run_that_only_compiled_fails_for_every_crate(self):
        done = run(COMPILE_ONLY)
        self.assertEqual(done.returncode, 1, done.stderr)
        for crate in REQUIRED:
            self.assertIn(f"{crate}: no verification results line", done.stderr)

    def test_a_run_that_verified_every_crate_passes(self):
        done = run(VERIFIED)
        self.assertEqual(done.returncode, 0, done.stderr)

    def test_a_crate_with_errors_or_nothing_verified_fails(self):
        text = VERIFIED.read_text().replace("16 verified, 0 errors", "16 verified, 2 errors")
        text = text.replace("54 verified", "0 verified")
        found = check_verified.problems(text, REQUIRED)
        self.assertEqual(found, ["euhedral-weak-memory: 2 errors", "euhedral-data-structures: verified nothing"])

    def test_a_missing_required_crate_fails_though_others_verified(self):
        text = VERIFIED.read_text()
        found = check_verified.problems(text, REQUIRED + ["euhedral-other"])
        self.assertIn("euhedral-other: no verification results line, so Verus did not verify it", found)

    def test_a_results_line_of_a_crate_nobody_listed_fails(self):
        self.assertEqual(len(check_verified.problems(VERIFIED.read_text(), REQUIRED[:2])), 1)

    def test_a_results_line_after_the_lines_of_crates_started_later_goes_to_the_first_started(self):
        # Cargo builds in parallel: vstd's results come after the dependencies that started after it.
        text = (
            "   Compiling vstd v0.0.0-1\n    Checking euhedral-hashing v0.1.0 (/src/euhedral-hashing)\n"
            "verification results:: 7 verified, 0 errors\n    Checking euhedral-weak-memory v0.1.0 (/src/w)\n"
            "verification results:: 8 verified, 0 errors\n"
        )
        found = check_verified.results(text, REQUIRED[:2])[0]
        self.assertEqual(found, {"vstd": (7, 0), "euhedral-weak-memory": (8, 0)})

    def test_colored_output_is_read(self):
        text = VERIFIED.read_text().replace("    Checking ", "\x1b[32m    Checking\x1b[0m ")
        self.assertEqual(check_verified.problems(text, REQUIRED), [])

    def test_automatic_trigger_diagnostics_fail_even_when_verification_passes(self):
        verified = VERIFIED.read_text()
        messages = [
            "automatically chose triggers for this expression:",
            "Verus printed one or more automatically chosen quantifier triggers",
        ]
        for severity in ("note", "warning"):
            for message in messages:
                for color in (False, True):
                    with self.subTest(severity=severity, message=message, color=color):
                        label = f"\x1b[1;36m{severity}\x1b[0m" if color else severity
                        text = f"{verified}\n{label}: {message}\n"
                        self.assertEqual(
                            check_verified.problems(text, REQUIRED),
                            ["Verus reported automatic quantifier trigger selection"],
                        )

    def test_unrelated_notes_and_warnings_do_not_affect_verification_results(self):
        text = VERIFIED.read_text() + "\nnote: verifying a selected module\nwarning: unused import\n"
        self.assertEqual(check_verified.problems(text, REQUIRED), [])


if __name__ == "__main__":
    unittest.main()
