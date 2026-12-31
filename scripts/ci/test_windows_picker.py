"""Verify Windows target inventory and trusted-history fallback."""

import base64
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from catalog import NORMAL_TESTS, WINDOWS, inventory
from pick import exact_tree_evidence, target_evidence, windows_history
from run_selected import carried_keys, selection_input
from windows_picker import carried_targets, emit_selection, plan
from windows_wire import MAX_JSON_BYTES, MAX_WIRE_BYTES, PREFIX, emit_results, pack, unpack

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


    def test_full_windows_inventory_fits_history_execution_and_evidence_transport(self):
        digests = {}
        for index in range(528):
            digest = hashlib.sha256(f"configured action graph {index}".encode()).hexdigest()[:16]
            kind = "clippy" if index % 2 else "tests"
            crate = ("data-structures", "core", "graph", "memory")[index % 4]
            test = f"tests_concurrent_submission_{index // 4}_{digest[:9]}"
            digests[f"windows-{kind}/euhedral-{crate}:{test}"] = digest
        keys = sorted(digests)
        chosen = keys[:12]
        statuses = [
            {
                "creator": {"login": "gate-rustee"},
                "id": index,
                "context": "rustee/job/" + key,
                "description": "key " + digests[key],
                "status": "failure" if key in chosen else "success",
            }
            for index, key in enumerate(keys)
        ]
        older = "d" * 40
        older_statuses = [
            row | {"description": "key " + hashlib.sha256(row["context"].encode()).hexdigest()[:16]}
            for row in statuses
        ]
        api = Mock()
        api.statuses.side_effect = {ANCESTOR: statuses, older: older_statuses}.__getitem__
        history = pack(windows_history(keys, [ANCESTOR, older], api))
        self.assertEqual(len(keys), len(unpack(history)))
        self.assertTrue(all(len(records) == 2 for records in unpack(history).values()))
        selection = plan(digests, history, "push")
        self.assertEqual(chosen, selection["selected"])
        self.assertEqual(set(keys[12:]), set(selection["carried"]))
        self.assertGreater(len(json.dumps(digests).encode("ascii")), MAX_WIRE_BYTES)
        self.assertGreater(len(json.dumps(selection).encode("ascii")), MAX_WIRE_BYTES)

        with TemporaryDirectory() as directory:
            root = Path(directory)
            output, environment, results = (root / name for name in ("output", "environment", "results"))
            emit_selection(digests, selection, {
                "GITHUB_OUTPUT": str(output), "GITHUB_ENV": str(environment), "RUNNER_TEMP": directory,
            })
            entries = dict(line.split("=", 1) for line in output.read_text().splitlines())
            path = environment.read_text().strip().partition("=")[2]
            with patch.dict("os.environ", {"BAZEL_SELECTION_FILE": path}):
                self.assertEqual(set(keys[12:]), carried_keys(selection_input("windows-tests")))
            self.assertEqual(selection, unpack(entries["selection"]))
            self.assertEqual(digests, unpack(entries["digests"]))

            rows = {key: "failure" if key in chosen else "success" for key in keys}
            results.write_text("".join(f"{key} {result}\n" for key, result in rows.items()), encoding="ascii")
            self.assertGreater(results.stat().st_size, MAX_WIRE_BYTES)
            output.unlink()
            emit_results(results, output)
            evidence = output.read_text().strip().partition("=")[2]
            self.assertEqual(rows, target_evidence(unpack(evidence)))
            for payload in (history, entries["selection"], entries["digests"], evidence):
                self.assertLessEqual(len(payload.encode("ascii")), MAX_WIRE_BYTES)

            logs = (
                "rustee-bazel-evidence-v1 ,\nrustee-bazel-digests-v1 {}\n"
                f"rustee-windows-evidence-v1 {evidence}\n"
                f"rustee-windows-digests-v1 {entries['digests']}\n"
            )
            jobs = {"Windows Bazel checks": {
                "status": "completed", "conclusion": "success",
                "steps": [{"name": name, "conclusion": "success"} for name in (
                    "Run Bazel tests on Windows", "Run Clippy on Windows",
                )],
            }}
            self.assertEqual({key: digests[key] for key in keys[12:]}, exact_tree_evidence(logs, jobs))

    def test_oversized_or_malformed_compressed_history_runs_the_target(self):
        oversized = PREFIX + base64.urlsafe_b64encode(zlib.compress(b" " * (MAX_JSON_BYTES + 1))).decode("ascii")
        trailing = PREFIX + base64.urlsafe_b64encode(zlib.compress(b"{}") + b"trailing").decode("ascii")
        truncated = pack({TARGET: [[CURRENT, "success", ANCESTOR]]})[:-5]
        for payload in (oversized, trailing, truncated):
            with self.subTest(payload=payload[:12]):
                with self.assertRaises(ValueError):
                    unpack(payload)
                self.assertEqual({"selected": [TARGET], "carried": {}}, plan(DIGESTS, payload, "push"))


if __name__ == "__main__":
    unittest.main()
