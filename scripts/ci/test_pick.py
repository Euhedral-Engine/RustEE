"""Behavioral checks for digest history and attestation."""

import json
from pathlib import Path
from types import SimpleNamespace
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from attest import exact_tree_windows, prepare_records, records, windows_results
from pick import DEVICE_JOB, DEVICE_STEP, Gitea, clean_merge, decode_groups, exact_tree_evidence, match_history, merged_checks, plan, windows_history
from run_selected import target_results
from pick_workflow import MAX_OUTPUT_BYTES, RELEASE_KEYS, VERUS_ROWS, bounded_selection, compact_groups, packed, remaining_work, verus_groups

from selection_wire import decode as decode_selection, encode as encode_selection
from windows_wire import pack as pack_windows

KEY = "a" * 16
OTHER = "b" * 16
HEAD = "a" * 40
BASE = "b" * 40
STEP = "Run tests"
VERUS_MATRIX = {"include": [
    {"root": root, "crate": crate, "memory_gib": memory}
    for (root, crate), memory in zip(VERUS_ROWS, (4, 32, 13), strict=True)
]}



def status(state, key, *, login="gate-rustee", number=1, check="test"):
    return {
        "creator": {"login": login},
        "context": f"rustee/job/{check}",
        "description": f"key {key}" if key else "",
        "state": state,
        "id": number,
    }


def job(state, step_state=None):
    return {
        "status": "completed",
        "conclusion": state,
        "steps": [{"name": STEP, "conclusion": step_state or state}],
    }


class History:
    def __init__(self, rows):
        self.rows = rows

    def statuses(self, sha):
        result = self.rows[sha]
        if isinstance(result, OSError):
            raise result
        return result


class PickTests(unittest.TestCase):
    def test_a_revert_reuses_the_older_pass(self):
        api = History({HEAD: [status("failure", OTHER)], BASE: [status("success", KEY)]})
        self.assertEqual(match_history({"test": KEY}, [HEAD, BASE], api), ({"test": BASE}, set()))

    def test_matching_and_legacy_failures_require_execution(self):
        for key in (KEY, ""):
            with self.subTest(key=key):
                api = History({HEAD: [status("failure", key)], BASE: [status("success", KEY)]})
                self.assertEqual(match_history({"test": KEY}, [HEAD, BASE], api), ({}, {"test"}))

    def test_unreadable_statuses_run_unresolved_checks(self):
        api = History({HEAD: [status("success", KEY)], BASE: OSError()})
        carried, blocked = match_history({"test": KEY, "lint": KEY}, [HEAD, BASE], api)
        self.assertEqual(carried, {"test": HEAD})
        self.assertEqual(blocked, {"lint"})

    def test_untrusted_status_does_not_replace_gate_failure(self):
        api = History({HEAD: [
            status("failure", KEY),
            status("success", KEY, login="someone-else", number=2),
        ]})
        self.assertEqual(match_history({"test": KEY}, [HEAD], api), ({}, {"test"}))

    def test_manual_dispatch_selects_every_check_without_reading_history(self):
        self.assertEqual(
            plan(["test", "lint"], {"test": KEY}, "workflow_dispatch", HEAD, BASE, History({})),
            {"selected": ["test", "lint"], "carried": {}, "merged": {}},
        )

    def test_windows_history_keeps_revert_evidence_until_legacy_revocation(self):
        windows = "windows-tests/euhedral-core:unit_test"
        api = History({
            HEAD: [status("failure", OTHER, check=windows), status("success", KEY, check=windows, login="not-the-bot")],
            BASE: [status("success", KEY, check=windows, number=2), status("failure", "", check=windows)],
        })
        self.assertEqual(windows_history([windows], [HEAD, BASE], api), {
            windows: [[OTHER, "failure", HEAD], [KEY, "success", BASE], ["", "failure", BASE]],
        })

    def test_windows_history_caps_size_without_exporting_an_older_pass(self):
        windows = "windows-tests/euhedral-core:unit_test"
        api = History({
            HEAD: [status("failure", OTHER, check=windows)],
            BASE: [status("success", KEY, check=windows)],
        })
        history = windows_history([windows], [HEAD, BASE], api, limit=125)
        self.assertEqual(history, {windows: [[OTHER, "failure", HEAD]]})
        self.assertLessEqual(len(json.dumps(history, separators=(",", ":")).encode()), 125)

    def test_exact_tree_gpu_evidence_requires_matching_fingerprints_and_real_execution(self):
        key = "device/euhedral-gpu:device_test"
        fingerprint = "d" * 64
        report = f'rustee-bazel-evidence-v1 {key} success\nrustee-bazel-digests-v1 {{"{key}":"{KEY}"}}\n'
        record = {"status": "completed", "conclusion": "success",
                  "steps": [{"name": DEVICE_STEP, "conclusion": "success"}]}
        jobs = {DEVICE_JOB: record}
        self.assertEqual(exact_tree_evidence(report, jobs), {})
        self.assertEqual(exact_tree_evidence(report + f"rustee-device-identity-v1 {fingerprint} unknown\n", jobs), {})
        observed = report + f"rustee-device-identity-v1 {fingerprint} {fingerprint}\n"
        self.assertEqual(exact_tree_evidence(observed, jobs), {key: KEY})
        record["steps"][0]["conclusion"] = "skipped"
        self.assertEqual(exact_tree_evidence(observed, jobs), {})

    def test_windows_merge_evidence_requires_an_observed_successful_windows_step(self):
        windows = "windows-tests/euhedral-core:unit_test"
        logs = (
            "rustee-bazel-evidence-v1 ,\nrustee-bazel-digests-v1 {}\n"
            f"rustee-windows-evidence-v1 {windows} success\n"
            f'rustee-windows-digests-v1 {{"{windows}":"{KEY}"}}\n'
        )
        report_step = "Run Bazel tests on Windows"
        jobs = {"Windows Bazel checks": job("success")}
        self.assertEqual(exact_tree_evidence(logs, jobs), {})
        jobs["Windows Bazel checks"]["steps"][0]["name"] = report_step
        proof = BASE, exact_tree_evidence(logs, jobs)
        self.assertEqual(exact_tree_windows(proof)[1:], ({windows: KEY}, {windows: BASE}))

    def test_windows_receipts_cannot_select_an_unkeyed_or_non_windows_target(self):
        windows = "windows-tests/euhedral-core:unit_test"
        linux = "linux-tests/euhedral-core:unit_test"
        groups, digests, selection = windows_results(
            json.dumps({windows: KEY, linux: KEY}),
            json.dumps({"selected": [windows, linux, "unkeyed"], "carried": {}}),
        )
        self.assertEqual(set(groups), {windows})
        self.assertEqual(digests, {windows: KEY})
        self.assertEqual(selection, {"selected": [windows], "carried": {}})

    def test_windows_receipts_do_not_key_live_cuda_or_ioring_checks(self):
        keys = ["windows-cuda/euhedral-gpu:unit_cuda_test", "windows-ioring/euhedral-io:unit_test"]
        self.assertEqual(windows_results(
            json.dumps(dict.fromkeys(keys, KEY)), json.dumps({"selected": keys, "carried": {}}),
        ), ({}, {}, {"selected": [], "carried": {}}))

    def test_null_status_creators_do_not_obscure_valid_bot_results(self):
        null_creator = status("failure", KEY, number=2) | {"creator": None}
        api = History({HEAD: [null_creator, status("success", KEY)]})
        self.assertEqual(match_history({"test": KEY}, [HEAD], api), ({"test": HEAD}, set()))

    def test_large_selection_round_trips_with_shared_ancestors(self):
        keys = [f"linux-clippy/euhedral-data-structures:generated_rust_test_target_{index}" for index in range(573)]
        raw = {"selected": keys[:1], "carried": dict.fromkeys(keys[1:]), "merged": {}}
        for name in raw["carried"]:
            raw["carried"][name] = BASE
        encoded = packed(encode_selection(raw))
        self.assertGreater(len(packed(raw)), MAX_OUTPUT_BYTES)
        self.assertLess(len(encoded), MAX_OUTPUT_BYTES)
        self.assertEqual(decode_selection(encoded), raw)
        with self.assertRaises(ValueError):
            decode_selection(json.dumps({"selected": keys[:1], "carried": [[BASE, keys[:1]]]}))

    def test_status_reader_keeps_trusted_results_past_a_thousand_statuses(self):
        api = Gitea("https://example.invalid/api/v1", "owner/repo", "")
        pages = [status("success", OTHER, login="other", number=number) for number in range(1, 1201)]
        pages.append(status("success", KEY, number=1201))

        def page(path):
            index = int(path.rsplit("=", 1)[1]) - 1
            return pages[50 * index:50 * (index + 1)]

        with patch.object(api, "request", side_effect=page):
            self.assertEqual(match_history({"test": KEY}, [HEAD], api), ({"test": HEAD}, set()))

    def test_large_groups_round_trip_and_preserve_a_bounded_selection(self):
        keys = [f"linux-clippy/euhedral-core:generated_rust_test_target_{index:04d}" for index in range(650)]
        groups = dict.fromkeys(keys, {"job": "Linux Bazel checks", "step": "Run Clippy with Bazel"})
        wire = packed(compact_groups(groups))
        self.assertGreater(len(packed(groups).encode()), MAX_OUTPUT_BYTES)
        self.assertLess(len(wire.encode()), MAX_OUTPUT_BYTES)
        self.assertEqual(decode_groups(wire), groups)
        self.assertEqual(decode_groups(packed(groups)), groups)
        with self.assertRaisesRegex(ValueError, "repeated check"):
            decode_groups(packed([[["same", "same"], groups[keys[0]]]]))

        compiled = [*keys[:500], "device/euhedral-gpu:proof"]
        digests = dict.fromkeys(compiled, KEY)
        result = bounded_selection({"selected": [], "carried": dict.fromkeys(keys + compiled[-1:], BASE), "merged": {}}, digests)
        self.assertLessEqual(len(("selection=" + packed(result) + "\n").encode()), MAX_OUTPUT_BYTES)
        self.assertEqual(set(result["selected"]) | result["carried"].keys(), set(compiled))
        self.assertIn("device/euhedral-gpu:proof", result["carried"])
        self.assertTrue(result["selected"])
        self.assertTrue(set(result["selected"]).isdisjoint(result["carried"]))

    def test_status_pagination_rejects_a_repeated_page(self):
        api = Gitea("https://example.invalid/api/v1", "owner/repo", "")
        with patch.object(api, "request", return_value=[status("success", KEY)]):
            with self.assertRaises(ValueError):
                api.statuses(HEAD)

    def test_clean_merge_refuses_to_inherit_a_different_pr_tree(self):
        api = Gitea("https://example.invalid/api/v1", "owner/repo", "")
        pull = {
            "number": 1,
            "merged": True,
            "merge_commit_sha": HEAD,
            "base": {"ref": "main"},
            "head": {"sha": BASE},
        }
        with (
            patch.object(api, "request", return_value=pull),
            patch.object(api, "pages") as pages,
            patch("pick.check_history"),
            patch("pick.run_git", side_effect=["pr-tree", "merged-tree"]),
        ):
            self.assertIsNone(clean_merge(api, HEAD, "c" * 40))
            pages.assert_not_called()

    def test_exact_tree_reuses_only_observed_success_with_matching_digest(self):
        logs = (
            "2026-01-01T01:01:01Z rustee-bazel-evidence-v1 linux-tests/foo:test success,"
            "linux-tests/foo:failed failure,linux-tests/foo:revert success\n"
            f'rustee-bazel-digests-v1 {{"linux-tests/foo:test":"{KEY}",'
            f'"linux-tests/foo:failed":"{KEY}","linux-tests/foo:revert":"{OTHER}"}}\n'
        )
        proof = BASE, exact_tree_evidence(logs)
        checks = dict.fromkeys(("linux-tests/foo:test", "linux-tests/foo:failed",
                                "linux-tests/foo:revert", "linux-tests/foo:absent"), KEY)
        self.assertEqual(merged_checks(checks, proof), {"linux-tests/foo:test": BASE})
        self.assertEqual(exact_tree_evidence(logs + logs), {})

    def test_exact_tree_reuses_executed_miri_but_not_a_skipped_step(self):
        groups = {name: {"job": name, "step": STEP} for name in ("miri/run", "miri/carried")}
        jobs = {"miri/run": job("success"), "miri/carried": job("success", "skipped")}
        logs = (
            "rustee-bazel-evidence-v1 ,\n"
            f'rustee-bazel-digests-v1 {{"miri/run":"{KEY}","miri/carried":"{KEY}"}}\n'
        )
        self.assertEqual(exact_tree_evidence(logs, jobs, groups), {"miri/run": KEY})

    def test_clippy_counts_only_aspect_completions(self):
        events = (
            '{"id":{"targetCompleted":{"label":"//foo:unrun"}},"completed":{"success":true}}',
            '{"id":{"targetCompleted":{"label":"//foo:pass","aspect":"@@rules_rust+//rust/private:clippy.bzl%rust_clippy_aspect"}},"completed":{"success":true}}',
            '{"id":{"targetCompleted":{"label":"//foo:failed","aspect":"@@rules_rust+//rust/private:clippy.bzl%rust_clippy_aspect"}},"completed":{}}',
        )
        self.assertEqual(target_results(events, "linux-clippy", "build"), {
            "linux-clippy/foo:pass": "success", "linux-clippy/foo:failed": "failure",
        })

    def test_bazel_test_evidence_requires_a_completed_test_summary(self):
        results = target_results((
            '{"id":{"targetCompleted":{"label":"//foo:unrun"}},"completed":{"success":true}}',
            '{"id":{"testSummary":{"label":"//foo:failed"}},"testSummary":{"overallStatus":"FAILED"}}',
            '{"id":{"testSummary":{"label":"//foo:pass"}},"testSummary":{"overallStatus":"PASSED"}}',
        ), "linux-tests", "test")
        self.assertEqual(results, {"linux-tests/foo:failed": "failure", "linux-tests/foo:pass": "success"})


class AttestTests(unittest.TestCase):
    def setUp(self):
        self.groups = {name: {"job": "bazel", "step": STEP} for name in ("test", "lint")}
        self.digests = dict.fromkeys(self.groups, KEY)

    def test_skipped_cancelled_and_pre_execution_failures_are_not_revocations(self):
        for outcome in (job("skipped"), job("cancelled"), job("failure", "skipped")):
            with self.subTest(outcome=outcome):
                selection = {"selected": ["test"], "carried": {}}
                self.assertEqual(list(records(
                    self.groups, {"bazel": outcome}, self.digests, selection, {}, {"test": "failure"},
                )), [])

    def test_grouped_execution_failure_does_not_blame_individual_targets(self):
        selection = {"selected": ["test", "lint"], "carried": {}}
        self.assertEqual(list(records(
            self.groups, {"bazel": job("failure")}, self.digests, selection, {},
        )), [])

    def test_reported_target_failure_revokes_only_its_digest(self):
        selection = {"selected": ["test", "lint"], "carried": {}}
        self.assertEqual(list(records(
            self.groups, {"bazel": job("failure")}, self.digests, selection, {}, {"test": "failure"},
        )), [("test", "failure", f"key {KEY}")])

    def test_failure_observed_during_fallback_revokes_a_carried_pass(self):
        selection = {"selected": ["lint"], "carried": {"test": BASE}}
        self.assertEqual(list(records(
            self.groups, {"bazel": job("failure")}, self.digests, selection, {}, {"test": "failure"},
        )), [("test", "failure", f"key {KEY}")])

    def test_verus_attests_every_required_check_and_never_revokes_cancelled_work(self):
        key = "verus/euhedral-weak-memory"
        groups = verus_groups({key})
        group = groups[key]
        selection = {"selected": [key], "carried": {}}
        checks = group["required_steps"]
        self.assertEqual(checks, ["Verify release proofs", "Audit release VIR"])
        for job_result, step_results, expected in (
            ("success", ("success", "success"), "success"),
            ("success", ("success", "skipped"), None),
            ("failure", ("success", "failure"), "failure"),
            ("failure", ("skipped", "skipped"), None),
            ("cancelled", ("success", "failure"), None),
        ):
            with self.subTest(job_result=job_result, step_results=step_results):
                jobs = {group["job"]: {
                    "status": "completed", "conclusion": job_result,
                    "steps": [{"name": name, "conclusion": result} for name, result in zip(checks, step_results)],
                }}
                actual = list(records(groups, jobs, {key: KEY}, selection, {}))
                self.assertEqual(actual, [(key, expected, f"key {KEY}")] if expected else [])

    def test_scheduling_omits_carried_rows_and_keeps_historical_miri(self):
        rows = [
            {"target": ["@miri//:carried"]},
            {"target": ["@miri//:selected"]},
            {"target": ["@miri//:historical", "--test_arg=previous"]},
        ]
        carried = dict.fromkeys(("miri/carried", "verus/euhedral-weak-memory", *RELEASE_KEYS), BASE)
        schedule = remaining_work(
            {"carried": carried, "merged": {}}, {"include": rows}, lambda row: row["target"], VERUS_MATRIX,
        )
        self.assertEqual(schedule["miri_matrix"], {"include": rows[1:]})
        self.assertEqual(schedule["verus_matrix"], {
            "include": VERUS_MATRIX["include"][1:],
        })
        self.assertFalse(schedule["release_run"])

    def test_scheduling_skips_all_carried_matrices_and_leaves_absent_input_open(self):
        carried = dict.fromkeys(("miri/only", *(f"verus/{crate}" for _, crate in VERUS_ROWS)), BASE)
        selection = {"carried": {}, "merged": carried}
        schedule = remaining_work(selection, {"include": [{"name": "only"}]}, lambda _: ["@miri//:only"], VERUS_MATRIX)
        self.assertEqual(schedule, {"miri_run": False, "verus_run": False, "release_run": True})
        self.assertNotIn("miri_run", remaining_work(selection, None, lambda _: []))

    def test_verus_dispatch_keeps_the_full_authoritative_memory_matrix(self):
        selection = plan(["verus/euhedral-core"], {}, "workflow_dispatch", HEAD, BASE, History({}))
        schedule = remaining_work(selection, None, lambda _: [], VERUS_MATRIX)
        self.assertTrue(schedule["verus_run"])
        self.assertEqual(schedule["verus_matrix"], VERUS_MATRIX)
        fallback = remaining_work(selection, None, lambda _: [])
        self.assertNotIn("verus_run", fallback)
        self.assertNotIn("verus_matrix", fallback)
        invalid = {"include": [VERUS_MATRIX["include"][0] | {"memory_gib": ""}, *VERUS_MATRIX["include"][1:]]}
        with self.assertRaisesRegex(ValueError, "Invalid Verus memory request"):
            remaining_work(selection, None, lambda _: [], invalid)

    def test_exact_tree_verus_pass_requires_the_same_digest_and_all_audits(self):
        key = "verus/euhedral-core"
        groups = verus_groups({key})
        group = groups[key]
        logs = f'rustee-bazel-evidence-v1 ,\nrustee-bazel-digests-v1 {{"{key}":"{KEY}"}}\n'
        job_steps = [{"name": name, "conclusion": "success"} for name in group["required_steps"]]
        jobs = {group["job"]: {"status": "completed", "conclusion": "success", "steps": job_steps}}
        proof = BASE, exact_tree_evidence(logs, jobs, groups)
        self.assertEqual(merged_checks({key: KEY}, proof), {key: BASE})
        self.assertEqual(merged_checks({key: OTHER}, proof), {})
        job_steps[-1]["conclusion"] = "skipped"
        self.assertEqual(exact_tree_evidence(logs, jobs, groups), {})

    def test_cancelled_jobs_cannot_publish_carried_or_merged_results(self):
        selection = {"selected": [], "carried": {"test": BASE}, "merged": {"lint": BASE}}
        for cancelled in (job("cancelled"), {"status": "cancelled", "conclusion": "success"}):
            with self.subTest(cancelled=cancelled):
                self.assertEqual(list(records(
                    self.groups, {"bazel": cancelled}, self.digests, selection, {}, {"test": "failure"},
                )), [])
        self.assertEqual(list(records(
            self.groups, {"bazel": job("skipped")}, self.digests, selection, {},
        )), [
            ("test", "success", f"carried from {BASE[:8]}; key {KEY}"),
            ("lint", "success", f"carried from {BASE[:8]}; key {KEY}"),
        ])

    def test_carry_never_overwrites_a_standing_failure(self):
        selection = {"selected": [], "carried": {"test": BASE, "lint": BASE}}
        self.assertEqual(list(records(
            self.groups, {}, self.digests, selection, {"test": "failure"},
        )), [("lint", "success", f"carried from {BASE[:8]}; key {KEY}")])


class ProtectedNativeTests(unittest.TestCase):
    DEVICE = "device/euhedral-gpu:device_test"
    WIN = "windows-tests/euhedral-core:unit_test"
    WIN_STEP = "Run Bazel tests on Windows"
    GPU_ID = "d" * 64

    def args(self, selected=(), carried=None, event="push"):
        return SimpleNamespace(
            groups={self.DEVICE: {"job": DEVICE_JOB, "step": DEVICE_STEP}}, digests={self.DEVICE: KEY},
            selection={"selected": list(selected), "carried": carried or {}, "merged": {}},
            event=event, sha=HEAD, before=BASE,
        )

    def test_gpu_mismatch_never_attests_execution_or_a_carried_pass(self):
        args = self.args(carried={self.DEVICE: BASE})
        api = History({HEAD: []})
        jobs = {DEVICE_JOB: job("failure") | {"steps": [{"name": DEVICE_STEP, "conclusion": "failure"}]}}
        env = {"DEVICE_EXPECTED": self.GPU_ID, "DEVICE_EVIDENCE": f"{self.DEVICE} failure"}
        for actual in ("", "f" * 64):
            self.assertEqual(list(prepare_records(api, args, jobs, env | {"DEVICE_EXECUTED": actual})), [])
        matched = env | {"DEVICE_EXECUTED": self.GPU_ID}
        self.assertEqual(list(prepare_records(api, args, jobs, matched)), [
            (self.DEVICE, "failure", f"key {KEY}")
        ])
        jobs[DEVICE_JOB]["conclusion"] = "cancelled"
        self.assertEqual(list(prepare_records(api, args, jobs, matched)), [])

    def test_explicit_gpu_reuse_requires_available_and_consistent_analysis(self):
        args = self.args(carried={self.DEVICE: BASE})
        api = History({HEAD: []})
        self.assertEqual(list(prepare_records(api, args, {}, {"DEVICE_SKIPPED": "true"})), [])
        env = {"DEVICE_EXPECTED": self.GPU_ID, "DEVICE_SKIPPED": "true"}
        self.assertEqual(list(prepare_records(api, args, {DEVICE_JOB: job("skipped")}, env)), [
            (self.DEVICE, "success", f"carried from {BASE[:8]}; key {KEY}")
        ])
        self.assertEqual(list(prepare_records(api, args, {DEVICE_JOB: job("success")}, env)), [])

    def test_windows_carry_rechecks_current_trusted_history(self):
        args = self.args()
        groups = {"Windows Bazel checks": job("success") | {
            "steps": [{"name": self.WIN_STEP, "conclusion": "success"}],
        }}
        env = {
            "WINDOWS_DIGESTS": pack_windows({self.WIN: KEY}),
            "WINDOWS_SELECTION": pack_windows({"selected": [], "carried": {self.WIN: BASE}}),
        }
        prior = [status("success", KEY, check=self.WIN)]
        with patch("attest.run_git", return_value=f"{HEAD}\n{BASE}\n"):
            api = History({HEAD: [status("failure", OTHER, check=self.WIN)], BASE: prior})
            self.assertEqual(list(prepare_records(api, args, groups, env)), [
                (self.WIN, "success", f"carried from {BASE[:8]}; key {KEY}")
            ])
            api = History({HEAD: [status("failure", KEY, check=self.WIN)], BASE: prior})
            self.assertEqual(list(prepare_records(api, args, groups, env)), [])
            api = History({HEAD: [], BASE: OSError("missing ancestor status")})
            self.assertEqual(list(prepare_records(api, args, groups, env)), [])

    def test_manual_dispatch_can_publish_only_observed_keyed_results(self):
        args = self.args(event="workflow_dispatch")
        api = History({HEAD: []})
        jobs = {"Windows Bazel checks": job("success") | {
            "steps": [{"name": self.WIN_STEP, "conclusion": "success"}],
        }}
        env = {
            "WINDOWS_DIGESTS": pack_windows({self.WIN: KEY}),
            "WINDOWS_SELECTION": pack_windows({"selected": [self.WIN], "carried": {}}),
            "WINDOWS_EVIDENCE": pack_windows(f"{self.WIN} success"),
        }
        self.assertEqual(list(prepare_records(api, args, jobs, env)), [(self.WIN, "success", f"key {KEY}")])
        jobs["Windows Bazel checks"]["steps"][0]["conclusion"] = "skipped"
        self.assertEqual(list(prepare_records(api, args, jobs, env)), [])
        jobs["Windows Bazel checks"]["conclusion"] = "cancelled"
        self.assertEqual(list(prepare_records(api, args, jobs, env)), [])

    def test_protected_manual_dispatch_publishes_an_observed_keyed_windows_failure(self):
        args = self.args(event="workflow_dispatch")
        api = History({HEAD: []})
        jobs = {"Windows Bazel checks": job("failure") | {
            "steps": [{"name": self.WIN_STEP, "conclusion": "failure"}],
        }}
        env = {
            "WINDOWS_DIGESTS": pack_windows({self.WIN: KEY}),
            "WINDOWS_SELECTION": pack_windows({"selected": [self.WIN], "carried": {}}),
            "WINDOWS_EVIDENCE": pack_windows(f"{self.WIN} failure"),
        }
        self.assertEqual(list(prepare_records(api, args, jobs, env)), [(self.WIN, "failure", f"key {KEY}")])

    def test_windows_merge_seeding_requires_verified_merge_and_exact_observed_evidence(self):
        args = self.args()
        api = History({HEAD: [], BASE: []})
        with patch("attest.clean_merge", return_value=(BASE, {self.WIN: KEY})) as proof, patch(
            "attest.run_git", return_value=f"{BASE}\n",
        ):
            self.assertEqual(list(prepare_records(api, args, {}, {})), [])
            proof.assert_not_called()
            self.assertEqual(list(prepare_records(api, args, {}, {"VERIFIED_MERGE": "true"})), [
                (self.WIN, "success", f"carried from {BASE[:8]}; key {KEY}")
            ])
        with patch("attest.clean_merge", return_value=None):
            self.assertEqual(list(prepare_records(api, args, {}, {"VERIFIED_MERGE": "true"})), [])


    def test_exact_pr_pass_never_overrides_history_revocation_or_unreadable_history(self):
        linux = "linux-tests/euhedral-core:unit_test"
        head = "c" * 40
        args = self.args()
        args.groups[linux] = {"job": "Linux Bazel checks", "step": STEP}
        args.digests[linux] = KEY
        args.selection["merged"] = {linux: head}
        env = {"VERIFIED_MERGE": "true"}
        for check in (self.WIN, linux):
            for previous, blocked in (
                ([status("failure", KEY, check=check)], True),
                ([status("failure", "", check=check)], True),
                ([status("failure", OTHER, check=check)], False),
                (OSError("status history unavailable"), True),
            ):
                with self.subTest(check=check, previous=previous), patch(
                    "attest.clean_merge", return_value=(head, {self.WIN: KEY, linux: KEY}),
                ), patch("attest.run_git", return_value=f"{BASE}\n"):
                    api = History({HEAD: [], BASE: previous})
                    observed = {name for name, _, _ in prepare_records(api, args, {}, env)}
                    self.assertEqual(check not in observed, blocked)
                    if isinstance(previous, OSError):
                        self.assertFalse(observed)


if __name__ == "__main__":
    unittest.main()
