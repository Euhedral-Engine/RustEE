#!/usr/bin/env python3
"""Tests for scripts/ci/merge_push.py: the run is skipped only for a merge of a tested pull request head, adding nothing.

Run directly:
    python3 scripts/ci/test_merge_push.py
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import affected  # noqa: E402
import merge_push as M  # noqa: E402

OTHER = "3f7e570ca9e9916f2338c9c6dd7bb7e883510be6"
ENV = {
    "GITHUB_EVENT_NAME": "push",
    "GITHUB_REF": "refs/heads/main",
    "GITHUB_REPOSITORY": "euhedral/RustEE",
    "API_URL": "http://forge.example/api/v1",
    "GITEA_TOKEN": "t",
}


class Repo:
    """A temp repository: main at `before`, a topic branch at `head`, and a merge commit of the two."""

    def __init__(self, directory):
        self.dir = directory
        self.git("init", "-q", "-b", "main")
        self.write("a", "a")
        self.before = self.commit("base")
        self.git("checkout", "-q", "-b", "topic")
        self.write("b", "b")
        self.head = self.commit("topic")
        self.git("checkout", "-q", "main")
        self.write("c", "c")
        self.before = self.commit("main moves")

    def git(self, *args):
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@x", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@x"}
        return subprocess.run(["git", *args], cwd=self.dir, check=True, capture_output=True, text=True,
                              env=env).stdout.strip()

    def write(self, name, text):
        with open(os.path.join(self.dir, name), "w") as f:
            f.write(text)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def merge(self, extra=None):
        self.git("merge", "-q", "--no-ff", "--no-commit", "topic")
        if extra:
            self.write(extra, "added by the merge")
        return self.commit("merge")

    def run(self, sha, head=None, before=None, pull=None, status=None):
        """decide() for a push of `sha`, with the forge answering `pull` and `status` (defaults: all good)."""
        head = head or self.head
        pull = pull if pull is not None else {
            "number": 7, "merged": True, "merge_commit_sha": sha, "base": {"ref": "main"}, "head": {"sha": head}}
        status = status if status is not None else {"statuses": [{"context": M.CI_CONTEXT, "status": "success"}]}
        urls = []

        def get(url, token):
            urls.append(url)
            return (200, pull) if url.endswith("/pull") else (200, status)

        env = {**ENV, "GITHUB_SHA": sha, "BEFORE": before or self.before}
        skip, reason = M.decide(env, get, lambda *a: self.git(*a))
        return skip, reason, urls


class Decide(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Repo(self.tmp.name)

    def test_a_clean_merge_of_a_tested_head_skips(self):
        merge = self.repo.merge()
        skip, reason, urls = self.repo.run(merge)
        self.assertTrue(skip, reason)
        self.assertIn("#7", reason)
        self.assertEqual(urls[0], f"http://forge.example/api/v1/repos/euhedral/RustEE/commits/{merge}/pull")
        self.assertTrue(urls[1].startswith(f"http://forge.example/api/v1/repos/euhedral/RustEE/commits/{self.repo.head}/status"))

    def test_a_merge_that_adds_a_file_of_its_own_runs(self):
        skip, reason, _ = self.repo.run(self.repo.merge(extra="evil"))
        self.assertFalse(skip)
        self.assertIn("plain merge", reason)

    def test_a_push_with_other_parents_runs(self):
        merge = self.repo.merge()
        self.assertFalse(self.repo.run(merge, before=self.repo.head)[0])  # first parent is not `before`
        self.assertFalse(self.repo.run(merge, head=self.repo.before)[0])  # second parent is not the head
        # A fast-forward push of the head itself is not a merge commit: its only parent is not two.
        self.repo.git("checkout", "-q", "topic")
        self.assertFalse(self.repo.run(self.repo.head, before=self.repo.git("rev-parse", "HEAD~1"))[0])

    def test_a_head_without_a_passing_ci_ok_runs(self):
        merge = self.repo.merge()
        ok = M.CI_CONTEXT
        for status in ({"statuses": []}, {"statuses": [{"context": ok, "status": "failure"}]},
                       {"statuses": [{"context": ok, "status": "success"}, {"context": ok, "status": "pending"}]},
                       {"statuses": [{"context": "ci / workspace (pull_request)", "status": "success"}]},
                       {"statuses": None}, {}):
            skip, reason, _ = self.repo.run(merge, status=status)
            self.assertFalse(skip, status)
            self.assertIn("passing", reason)

    def test_the_forge_not_naming_this_merge_runs(self):
        merge = self.repo.merge()
        good = {"number": 7, "merged": True, "merge_commit_sha": merge, "base": {"ref": "main"},
                "head": {"sha": self.repo.head}}
        replies = {
            "another merge commit": {**good, "merge_commit_sha": OTHER},
            "not merged": {**good, "merged": False},
            "merged as a string": {**good, "merged": "true"},
            "another base": {**good, "base": {"ref": "release"}},
            "no head": {**good, "head": None},
            "head not a sha": {**good, "head": {"sha": "abc"}},
            "boolean number": {**good, "number": True},
            "a list": [good],
            "empty object": {},
        }
        for name, reply in replies.items():
            skip, _, urls = self.repo.run(merge, pull=reply)
            self.assertFalse(skip, name)
            self.assertEqual(len(urls), 1, name)  # stops before the history and the status

    def test_an_error_status_runs_and_is_named(self):
        merge = self.repo.merge()
        env = {**ENV, "GITHUB_SHA": merge, "BEFORE": self.repo.before}
        skip, reason = M.decide(env, lambda url, token: (403, None), lambda *a: self.repo.git(*a))
        self.assertFalse(skip)
        self.assertIn("HTTP 403", reason)

    def test_what_is_not_a_push_to_main_never_asks(self):
        merge = self.repo.merge()
        for env in ({"GITHUB_EVENT_NAME": "pull_request"}, {"GITHUB_REF": "refs/heads/topic"},
                    {"GITHUB_EVENT_NAME": "workflow_dispatch"}):
            def get(url, token):
                raise AssertionError("asked the forge")

            self.assertFalse(M.decide({**ENV, **env, "GITHUB_SHA": merge, "BEFORE": self.repo.before}, get)[0], env)

    def test_a_missing_or_malformed_input_runs_without_asking(self):
        merge = self.repo.merge()
        base = {**ENV, "GITHUB_SHA": merge, "BEFORE": self.repo.before}
        for change in ({"GITEA_TOKEN": ""}, {"API_URL": ""}, {"API_URL": "file:///x"}, {"GITHUB_SHA": "abc"},
                       {"BEFORE": ""}, {"BEFORE": "0" * 40 + "x"}, {"GITHUB_REPOSITORY": "a/b/c"},
                       {"GITHUB_REPOSITORY": "../x"}):
            def get(url, token):
                raise AssertionError("asked the forge")

            self.assertFalse(M.decide({**base, **change}, get)[0], change)

    def test_a_history_git_cannot_read_runs(self):
        merge = self.repo.merge()
        env = {**ENV, "GITHUB_SHA": merge, "BEFORE": self.repo.before}
        pull = {"number": 7, "merged": True, "merge_commit_sha": merge, "base": {"ref": "main"},
                "head": {"sha": OTHER}}  # a head the repository does not have
        skip, reason = M.decide(env, lambda url, token: (200, pull), lambda *a: self.repo.git(*a))
        self.assertFalse(skip)


class Fetch(unittest.TestCase):
    def test_an_unreachable_server_answers_status_zero(self):
        self.assertEqual(M.fetch("http://127.0.0.1:1/x", "t"), (0, None))


class Outputs(unittest.TestCase):
    def test_a_skip_publishes_what_a_change_affecting_nothing_publishes(self):
        crates = M.workspace_crates(os.path.join(HERE, "..", ".."))

        class Graph:
            dirs = {c.replace("_", "-"): c for c in crates}

        expected = affected.outputs(Graph, set(), False, "r")
        self.assertEqual(M.nothing_affected(crates, "r"), expected)


class Main(unittest.TestCase):
    def run_main(self, decide):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "out")
            real = M.decide
            M.decide = decide
            try:
                self.assertEqual(M.main(["--github-output", path]), 0)
            finally:
                M.decide = real
            with open(path) as f:
                return f.read().splitlines()

    def test_a_skip_writes_skip_true_and_the_empty_outputs_and_a_refusal_only_skip_false(self):
        lines = self.run_main(lambda env: (True, "r"))
        self.assertIn("skip=true", lines)
        self.assertIn("any=false", lines)
        self.assertIn('miri_matrix={"include":[]}', lines)
        self.assertEqual(self.run_main(lambda env: (False, "r")), ["skip=false"])

    def test_an_exception_runs_the_pipeline(self):
        def boom(env):
            raise RuntimeError("x")

        self.assertEqual(self.run_main(boom), ["skip=false"])


if __name__ == "__main__":
    unittest.main()
