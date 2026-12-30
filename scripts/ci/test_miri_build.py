#!/usr/bin/env python3
"""Tests for miri_build.py: run with `python3 scripts/ci/test_miri_build.py`."""

import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import miri_build as M  # noqa: E402

CI_DIRECTORY = Path(__file__).resolve().parent
MIRI_DIRECTORY = CI_DIRECTORY.parents[1] / "tools/miri"
sys.path.insert(0, str(MIRI_DIRECTORY))
import runner  # noqa: E402


class BazelTargets(unittest.TestCase):
    def test_all_shard_seed_ranges_have_bazel_targets(self):
        with open(CI_DIRECTORY / "miri-shards.json") as f:
            shards = json.load(f)
        targets = MIRI_DIRECTORY / "shard_targets.bzl"
        self.assertEqual(targets.read_text(), M.shard_targets(shards))


class RuntimeCommands(unittest.TestCase):
    def test_every_shard_command_can_run_offline(self):
        with open(CI_DIRECTORY / "miri-shards.json") as f:
            shards = json.load(f)
        for shard in shards:
            for command in shard["commands"]:
                with self.subTest(command=command):
                    selection, _ = runner.command_arguments(command)
                    self.assertEqual(selection[:2], ["-p", shard["crate"]])

    def test_named_shards_always_validate_test_names(self):
        payload = ["cargo miri test -p euhedral-hardware-utils --lib -- util::cpu_set"]
        commands, seed_range, validate_names = runner.shard_arguments(json.dumps(payload), "0..1", [])
        self.assertEqual(commands, payload)
        self.assertEqual(seed_range, "0..1")
        self.assertTrue(validate_names)

    def test_a_historical_command_cannot_add_cargo_config(self):
        with self.assertRaisesRegex(ValueError, "Invalid Cargo selection"):
            runner.command_arguments("cargo miri test -p x --config net.offline=false --")

    def test_a_historical_command_cannot_add_test_options(self):
        with self.assertRaisesRegex(ValueError, "Invalid test filter"):
            runner.command_arguments("cargo miri test -p x --lib -- --list")

    def test_historical_shard_preserves_the_trusted_validation_decision(self):
        commands = "cargo miri test -p x --lib -- old::tests"
        for validate_names in (True, False):
            payload = json.dumps([commands, "0..1", validate_names])
            self.assertEqual(
                runner.shard_arguments("[]", "", [payload]),
                ([commands], "0..1", validate_names),
            )

    def test_historical_shard_requires_an_explicit_boolean_validation_mode(self):
        commands = "cargo miri test -p x --lib -- old::tests"
        for payload in ([commands, "0..1"], [commands, "0..1", "false"]):
            with self.assertRaises(ValueError):
                runner.shard_arguments("[]", "", [json.dumps(payload)])

    def test_deleted_historical_shards_reject_a_stale_filter_before_execution(self):
        command = "cargo miri test -p x --lib -- old::tests"
        inputs = ["/workspace", "/bin/cargo", "/bin/rustc", "/bin/miri", "/sysroot", "/vendor/.root", "[]", ""]
        with (
            patch.dict(os.environ, TEST_TMPDIR="/scratch"),
            patch.object(Path, "mkdir"),
            patch.object(Path, "write_text"),
            patch.object(runner.subprocess, "check_output", return_value="new::tests: test\n") as list_tests,
            patch.object(runner.subprocess, "run") as run_tests,
        ):
            with self.assertRaisesRegex(ValueError, "matches no test"):
                runner.main(inputs + [json.dumps([command, "0..1", True])])
            list_tests.assert_called_once()
            run_tests.assert_not_called()

            list_tests.reset_mock()
            runner.main(inputs + [json.dumps([command, "0..1", False])])
            list_tests.assert_not_called()
            run_tests.assert_called_once()


class StaleNames(unittest.TestCase):
    TESTS = {"a::tests::one", "a::tests::two_threads", "b::tests::three"}

    def test_names_that_exist_pass(self):
        self.assertEqual(M.name_problems("cargo miri test -p x --lib -- a::tests --skip a::tests::two", self.TESTS), [])
        self.assertEqual(M.name_problems("cargo miri test -p x --lib -- --exact a::tests::one b::tests::three", self.TESTS), [])

    def test_the_positive_and_skip_filters_leave_a_test_to_run(self):
        command = "cargo miri test -p x --lib -- two --skip two_threads"
        self.assertIn("test selection is empty", M.name_problems(command, self.TESTS)[0])

    def test_a_renamed_exact_name_is_a_problem(self):
        problems = M.name_problems("cargo miri test -p x --lib -- --exact a::tests::one a::tests::two", self.TESTS)
        self.assertEqual(len(problems), 1)
        self.assertIn("a::tests::two'", problems[0])

    def test_a_stale_skip_or_filter_is_a_problem(self):
        self.assertEqual(len(M.name_problems("cargo miri test -p x --lib -- a --skip a::tests::gone", self.TESTS)), 1)
        self.assertEqual(len(M.name_problems("cargo miri test -p x --lib -- c::tests", self.TESTS)), 1)

if __name__ == "__main__":
    unittest.main()
