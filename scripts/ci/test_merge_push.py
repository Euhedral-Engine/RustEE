#!/usr/bin/env python3
"""Tests for scripts/ci/merge_push.py: only a positive answer naming this exact merge commit skips.

Run directly:
    python3 scripts/ci/test_merge_push.py
"""

from __future__ import annotations

import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import merge_push as M  # noqa: E402

SHA = "2d191dba7d8c22aeaef1c0383da20d960d5ac499"
OTHER = "3f7e570ca9e9916f2338c9c6dd7bb7e883510be6"
ENV = {
    "GITHUB_EVENT_NAME": "push",
    "GITHUB_REF": "refs/heads/main",
    "GITHUB_SHA": SHA,
    "GITHUB_REPOSITORY": "euhedral/RustEE",
    "GITHUB_API_URL": "http://forge.example/api/v1",
    "GITEA_TOKEN": "t",
}


def answer(**changes):
    body = {"number": 1268, "merged": True, "merge_commit_sha": SHA, "base": {"ref": "main"}}
    body.update(changes)
    return body


def decide(env=None, reply=None):
    calls = []

    def get(url, token):
        calls.append((url, token))
        return reply

    skip, reason = M.decide({**ENV, **(env or {})}, get)
    return skip, reason, calls


class Decide(unittest.TestCase):
    def test_a_merged_pull_request_whose_merge_commit_is_the_pushed_commit_skips(self):
        skip, reason, calls = decide(reply=answer())
        self.assertTrue(skip)
        self.assertIn("#1268", reason)
        self.assertEqual(calls, [(f"http://forge.example/api/v1/repos/euhedral/RustEE/commits/{SHA}/pull", "t")])

    def test_any_other_answer_runs_the_pipeline(self):
        replies = {
            "another merge commit": answer(merge_commit_sha=OTHER),
            "no merge commit": answer(merge_commit_sha=None),
            "not merged": answer(merged=False),
            "merged as a string": answer(merged="true"),
            "another base": answer(base={"ref": "release"}),
            "no base": answer(base=None),
            "boolean number": answer(number=True),
            "no number": answer(number=None),
            "not found, empty": None,
            "a list": [answer()],
            "a string": "merged",
            "empty object": {},
        }
        for name, reply in replies.items():
            self.assertFalse(decide(reply=reply)[0], name)

    def test_what_is_not_a_push_to_main_never_asks(self):
        for env in ({"GITHUB_EVENT_NAME": "pull_request"}, {"GITHUB_REF": "refs/heads/topic"},
                    {"GITHUB_EVENT_NAME": "workflow_dispatch"}):
            skip, _, calls = decide(env, answer())
            self.assertFalse(skip, env)
            self.assertEqual(calls, [], env)

    def test_a_missing_or_malformed_input_runs_the_pipeline_without_asking(self):
        for env in ({"GITEA_TOKEN": ""}, {"GITHUB_API_URL": ""}, {"GITHUB_API_URL": "file:///x"},
                    {"GITHUB_SHA": "abc"}, {"GITHUB_SHA": SHA.upper()}, {"GITHUB_REPOSITORY": "a/b/c"},
                    {"GITHUB_REPOSITORY": "../x"}):
            skip, _, calls = decide(env, answer())
            self.assertFalse(skip, env)
            self.assertEqual(calls, [], env)


class Fetch(unittest.TestCase):
    def test_an_unreachable_server_answers_none(self):
        self.assertIsNone(M.fetch("http://127.0.0.1:1/x", "t"))


class Main(unittest.TestCase):
    def run_main(self, getter):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "out")
            real_env, real_decide = os.environ.copy(), M.decide
            os.environ.update(ENV)
            M.decide = lambda env: real_decide(env, getter)
            try:
                self.assertEqual(M.main(["--github-output", path]), 0)
            finally:
                M.decide = real_decide
                os.environ.clear()
                os.environ.update(real_env)
            with open(path) as f:
                return f.read()

    def test_the_output_is_skip_true_only_on_a_positive_answer(self):
        self.assertEqual(self.run_main(lambda url, token: answer()), "skip=true\n")
        self.assertEqual(self.run_main(lambda url, token: None), "skip=false\n")

    def test_an_exception_runs_the_pipeline(self):
        def boom(url, token):
            raise RuntimeError("x")

        self.assertEqual(self.run_main(boom), "skip=false\n")


if __name__ == "__main__":
    unittest.main()
