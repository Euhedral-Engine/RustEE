"""Verify Windows target inventory and trusted-history fallback."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from catalog import NORMAL_TESTS, WINDOWS, inventory
from windows_picker import carried_targets, plan

TARGET = "windows-tests/crate:unit_test"
CURRENT = "a" * 16
FORMER = "b" * 16
ANCESTOR = "c" * 40
DIGESTS = {TARGET: CURRENT}


class WindowsPickerTest(unittest.TestCase):
    def test_a_failure_for_another_digest_preserves_an_older_pass(self):
        history = {TARGET: [[FORMER, "failure", "a" * 40], [CURRENT, "success", ANCESTOR]]}
        self.assertEqual({TARGET: ANCESTOR}, carried_targets(DIGESTS, json.dumps(history)))

    def test_a_matching_failure_or_legacy_failure_runs_the_target(self):
        for key in (CURRENT, ""):
            with self.subTest(key=key):
                history = {TARGET: [[key, "failure", "a" * 40], [CURRENT, "success", ANCESTOR]]}
                self.assertEqual({"selected": [TARGET], "carried": {}}, plan(DIGESTS, json.dumps(history), "push"))

    def test_unusable_history_and_manual_dispatch_run_every_target(self):
        history = json.dumps({TARGET: [[CURRENT, "success", ANCESTOR]]})
        for raw, event in ((history, "workflow_dispatch"), ("invalid", "push"), (" " * (25 * 1024) + history, "push")):
            with self.subTest(event=event, size=len(raw)):
                self.assertEqual({"selected": [TARGET], "carried": {}}, plan(DIGESTS, raw, event))

    def test_windows_inventory_does_not_query_linux_only_cases(self):
        with TemporaryDirectory() as directory:
            workspace = Path(directory)
            (workspace / "Cargo.toml").write_text('[workspace]\nmembers = ["crate"]\n', encoding="utf-8")

            def query(expression):
                if expression == NORMAL_TESTS or "//crate:all" in expression:
                    return ["//crate:unit_test"]
                self.fail(f"Unexpected target query: {expression}")

            rows = inventory(workspace, query, windows_only=True)
            self.assertTrue(all(WINDOWS in row["flags"] for row in rows.values()))
            self.assertTrue(all(row["job"] == "windows-bazel" for row in rows.values()))
            self.assertEqual({"windows-tests", "windows-clippy", "windows-ioring", "windows-cuda"},
                             {row["step"] for row in rows.values()})


if __name__ == "__main__":
    unittest.main()
