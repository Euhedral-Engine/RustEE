#!/usr/bin/env python3
"""Exercise non-digest selection and target pruning."""

import subprocess
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_selected import carried_keys, targets_to_run
from select_checks import miri_matrix, seed_ranges


class TargetSelection(unittest.TestCase):
    def test_a_carried_label_does_not_skip_a_new_sibling(self):
        discover = Mock(return_value=["//core:first", "//core:second"])
        carried = frozenset({"linux-tests/core:first"})
        self.assertEqual(
            targets_to_run("linux-tests", "test", ["//..."], carried, discover),
            ["//core:second"],
        )

    def test_an_unreadable_inventory_uses_the_original_target_pattern(self):
        discover = Mock(side_effect=subprocess.CalledProcessError(1, "bazel query"))
        carried = frozenset({"linux-tests/core:first"})
        self.assertEqual(targets_to_run("linux-tests", "test", ["//..."], carried, discover), ["//..."])

    def test_an_invalid_receipt_preserves_all_original_targets(self):
        discover = Mock()
        for selection in (None, "", "{}", '{"carried":{"linux-tests/core:first":"missing"},"selected":[]}'):
            self.assertEqual(
                targets_to_run("linux-tests", "test", ["//..."], carried_keys(selection), discover), ["//..."],
            )
        discover.assert_not_called()

    def test_an_exact_tree_merge_receipt_can_reuse_a_target(self):
        sha = "a" * 40
        selection = f'{{"carried":{{}},"merged":{{"miri/core_seeds_0_8":"{sha}"}},"selected":[]}}'
        self.assertEqual(carried_keys(selection), {"miri/core_seeds_0_8"})

    def test_a_pass_in_another_configuration_does_not_skip_a_target(self):
        discover = Mock()
        self.assertEqual(
            targets_to_run("linux-tests", "test", ["//core:first"], frozenset({"windows-tests/core:first"}), discover),
            ["//core:first"],
        )


class MiriSelection(unittest.TestCase):
    def test_historical_definitions_keep_every_seed(self):
        entry = {"name": "old (base definition)", "commands": ["cargo miri test -p sample"], "seeds": 17}
        rows = miri_matrix([(entry, "base changed")])["include"]
        self.assertEqual(sum(row["seeds"] for row in rows), 17)
        self.assertEqual([row["seed_range"] for row in rows], [f"{lo}..{hi}" for lo, hi in seed_ranges(17)])
        self.assertTrue(all(row["commands"] == entry["commands"][0] for row in rows))


if __name__ == "__main__":
    unittest.main()
