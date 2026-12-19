#!/usr/bin/env python3
"""Tests that probes.py loads the way CI runs it: under `python3 -I`, which leaves the script's folder off the path."""

import pathlib
import subprocess
import sys
import unittest

PROBES = pathlib.Path(__file__).resolve().parent / "probes.py"
sys.path.insert(0, str(PROBES.parent))
import probes  # noqa: E402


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
