#!/usr/bin/env python3
"""Tests for miri_build.py: run with `python3 scripts/ci/test_miri_build.py`."""

import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import miri_build as M  # noqa: E402

MIRI_DIRECTORY = Path(M.HERE).parents[1] / "tools/miri"
sys.path.insert(0, str(MIRI_DIRECTORY))
import runner  # noqa: E402


class BuildCommands(unittest.TestCase):
    def test_a_build_is_the_selection_without_the_test_filters(self):
        self.assertEqual(
            M.build_command("cargo miri test -p euhedral-gpu --features fake --lib -- ring::tests --skip a::b"),
            "cargo miri test --no-run -p euhedral-gpu --features fake --lib",
        )
        self.assertEqual(
            M.build_command("cargo miri test -p euhedral-gpu --test fake_shared_lane"),
            "cargo miri test --no-run -p euhedral-gpu --test fake_shared_lane",
        )

    def test_shards_that_select_the_same_build_share_one_command(self):
        commands = [
            "cargo miri test -p x --lib -- a",
            "cargo miri test -p x --lib -- --exact b",
            "cargo miri test -p y --lib -- a",
            "cargo miri test -p x --lib -- c",
        ]
        self.assertEqual(
            M.build_commands(commands),
            ["cargo miri test --no-run -p x --lib", "cargo miri test --no-run -p y --lib"],
        )

    def test_a_command_that_is_not_a_miri_test_is_refused(self):
        with self.assertRaises(ValueError):
            M.build_command("cargo test -p x --lib")
        with self.assertRaises(ValueError):
            M.build_command("cargo +nightly miri test -p x --lib")

    def test_the_matrix_of_changes_gives_the_builds_of_its_shards(self):
        matrix = {"include": [{"name": "a", "commands": "cargo miri test -p x --lib -- a\ncargo miri test -p y --lib"}]}
        self.assertEqual(
            M.build_commands([c for e in matrix["include"] for c in e["commands"].split("\n")]),
            ["cargo miri test --no-run -p x --lib", "cargo miri test --no-run -p y --lib"],
        )

    def test_every_real_shard_command_has_a_build(self):
        with open(os.path.join(M.HERE, "miri-shards.json")) as f:
            shards = json.load(f)
        built = M.build_commands([c for s in shards for c in s["commands"]])
        self.assertTrue(built)
        self.assertTrue(all(b.startswith("cargo miri test --no-run -p ") and " -- " not in b for b in built), built)

    def test_all_shard_seed_ranges_have_bazel_targets(self):
        with open(os.path.join(M.HERE, "miri-shards.json")) as f:
            shards = json.load(f)
        targets = MIRI_DIRECTORY / "shard_targets.bzl"
        self.assertEqual(targets.read_text(), M.shard_targets(shards))


class RuntimeCommands(unittest.TestCase):
    def test_every_shard_command_can_run_offline(self):
        with open(os.path.join(M.HERE, "miri-shards.json")) as f:
            shards = json.load(f)
        for shard in shards:
            for command in shard["commands"]:
                with self.subTest(command=command):
                    selection, _ = runner.command_arguments(command)
                    self.assertEqual(selection[:2], ["-p", shard["crate"]])

    def test_a_historical_command_cannot_add_cargo_config(self):
        with self.assertRaisesRegex(ValueError, "Invalid Cargo selection"):
            runner.command_arguments("cargo miri test -p x --config net.offline=false --")

    def test_a_historical_command_cannot_add_test_options(self):
        with self.assertRaisesRegex(ValueError, "Invalid test filter"):
            runner.command_arguments("cargo miri test -p x --lib -- --list")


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

    def test_a_selection_is_listed_once_and_a_stale_name_fails_the_check(self):
        calls = []

        def lister(command):
            calls.append(command)
            return self.TESTS

        commands = ["cargo miri test -p x --lib -- a", "cargo miri test -p x --lib -- --exact a::tests::old"]
        self.assertEqual(len(M.check_names(commands, lister)), 1)
        self.assertEqual(len(calls), 1)

    def test_the_list_command_keeps_the_selection(self):
        self.assertEqual(
            M.list_command("cargo miri test -p x --features fake --lib -- a --skip b"),
            ["cargo", "miri", "test", "-p", "x", "--features", "fake", "--lib", "--", "--list", "--format", "terse"],
        )

    def test_check_names_skips_valid_base_definition_entries_only(self):
        matrix = {
            "include": [
                {"name": "gpu: single-threaded (1)", "commands": "cargo miri test -p x --lib -- a::tests"},
                {"name": "gpu: threads (seeds 0..8)", "commands": "cargo miri test -p x --lib -- b::tests"},
                {
                    "name": "gpu: single-threaded (1) (base definition)",
                    "commands": "cargo miri test -p x --lib -- deleted::tests",
                },
                {
                    "name": "gpu: threads (base definition) (seeds 0..8)",
                    "commands": "cargo miri test -p x --lib -- --exact deleted::tests::gone",
                },
            ]
        }
        # Builds still include base-definition shards so surviving tests run.
        self.assertEqual(len(M.matrix_commands(matrix, skip_base_definitions=False)), 4)
        # Name checks skip valid base-definition entries (plain and seed-split) while checking PR shards.
        checked = M.matrix_commands(matrix, skip_base_definitions=True)
        self.assertEqual(
            checked,
            [
                "cargo miri test -p x --lib -- a::tests",
                "cargo miri test -p x --lib -- b::tests",
            ],
        )
        self.assertEqual(M.check_names(checked, lambda _: self.TESTS), [])

        # A stale name in a PR-defined shard still fails.
        stale_matrix = {
            "include": [
                {"name": "gpu: single-threaded (1)", "commands": "cargo miri test -p x --lib -- stale::tests"},
                {
                    "name": "gpu: single-threaded (1) (base definition)",
                    "commands": "cargo miri test -p x --lib -- deleted::tests",
                },
            ]
        }
        checked_stale = M.matrix_commands(stale_matrix, skip_base_definitions=True)
        self.assertEqual(len(M.check_names(checked_stale, lambda _: self.TESTS)), 1)

    def test_spoofed_base_definition_entries_are_not_skipped_and_fail_shards_check(self):
        # Standalone spoof (no matching non-base-definition entry), embedded tag, and double tag are all checked.
        spoofed_matrix = {
            "include": [
                {"name": "legit", "commands": "cargo miri test -p x --lib -- a::tests"},
                {
                    "name": "unpaired (base definition)",
                    "commands": "cargo miri test -p x --lib -- spoofed_unpaired::tests",
                },
                {
                    "name": "legit (base definition) extra",
                    "commands": "cargo miri test -p x --lib -- spoofed_embedded::tests",
                },
                {
                    "name": "legit (base definition) (base definition)",
                    "commands": "cargo miri test -p x --lib -- spoofed_double::tests",
                },
            ]
        }
        checked = M.matrix_commands(spoofed_matrix, skip_base_definitions=True)
        self.assertEqual(len(checked), 4)
        self.assertEqual(len(M.check_names(checked, lambda _: self.TESTS)), 3)

        # Paired spoofing in miri-shards.json is rejected upfront by main(--check-names).
        with tempfile.TemporaryDirectory() as tmp:
            shards_path = os.path.join(tmp, "miri-shards.json")
            shards = [
                {"name": "foo", "crate": "x", "seeds": 1, "commands": ["cargo miri test -p x --lib -- a::tests"]},
                {
                    "name": "foo (base definition)",
                    "crate": "x",
                    "seeds": 1,
                    "commands": ["cargo miri test -p x --lib -- bogus::tests"],
                },
            ]
            with open(shards_path, "w") as f:
                json.dump(shards, f)
            matrix = {
                "include": [
                    {"name": "foo", "commands": "cargo miri test -p x --lib -- a::tests"},
                    {"name": "foo (base definition)", "commands": "cargo miri test -p x --lib -- bogus::tests"},
                ]
            }
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = M.main(["--check-names", "--matrix", json.dumps(matrix), "--miri-shards", shards_path])
            self.assertEqual(rc, 1)
            self.assertIn("foo (base definition)", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
