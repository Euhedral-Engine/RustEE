#!/usr/bin/env python3
"""Tests for scripts/ci/merge_push.py: the run is skipped only for a merge of a tested pull request head, adding nothing.

Run directly:
    python3 scripts/ci/test_merge_push.py
"""

from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Thread
import unittest
from urllib.parse import parse_qs, urlsplit

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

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

    def run(self, sha, head=None, before=None, pull=None, runs=None, jobs=None):
        """decide() for a push of `sha`, with the forge answering `pull` and `status` (defaults: all good)."""
        head = head or self.head
        pull = pull if pull is not None else {
            "number": 7, "merged": True, "merge_commit_sha": sha, "base": {"ref": "main"}, "head": {"sha": head}}
        run = {"id": 5, "path": "ci.yml@refs/pull/7/head", "event": "pull_request", "head_sha": head,
               "status": "completed", "conclusion": "success"}
        job = {"id": 9, "name": "ci-ok", "run_id": 5, "head_sha": head, "status": "completed", "conclusion": "success"}
        runs = runs if runs is not None else {"workflow_runs": [run]}
        jobs = jobs if jobs is not None else {"jobs": [job]}
        urls = []

        def get(url, token):
            urls.append(url)
            if url.endswith("/pull"):
                return 200, pull
            return (200, jobs) if "/jobs" in url else (200, runs)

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
        actions = "http://forge.example/api/v1/repos/euhedral/RustEE/actions"
        self.assertTrue(urls[1].startswith(f"{actions}/runs?head_sha={self.repo.head}&event=pull_request"))
        self.assertTrue(urls[2].startswith(f"{actions}/runs/5/jobs"))

    def test_a_merge_that_adds_a_file_of_its_own_runs(self):
        skip, reason, _ = self.repo.run(self.repo.merge(extra="evil"))
        self.assertFalse(skip)
        self.assertIn("plain merge", reason)

    def test_a_plain_merge_reuses_a_passing_pull_request_when_main_advanced(self):
        self.repo.write("c", "main advanced")
        self.repo.before = self.repo.commit("move main")
        skip, reason, _ = self.repo.run(self.repo.merge())
        self.assertTrue(skip, reason)

    def test_a_push_with_other_parents_runs(self):
        merge = self.repo.merge()
        self.assertFalse(self.repo.run(merge, before=self.repo.head)[0])  # first parent is not `before`
        self.assertFalse(self.repo.run(merge, head=self.repo.before)[0])  # second parent is not the head
        # A fast-forward push of the head itself is not a merge commit: its only parent is not two.
        self.repo.git("checkout", "-q", "topic")
        self.assertFalse(self.repo.run(self.repo.head, before=self.repo.git("rev-parse", "HEAD~1"))[0])

    def test_a_head_without_a_passing_ci_ok_run_runs(self):
        merge = self.repo.merge()
        head = self.repo.head
        run = {"id": 5, "path": "ci.yml@refs/pull/7/head", "event": "pull_request", "head_sha": head,
               "status": "completed", "conclusion": "success"}
        job = {"id": 9, "name": "ci-ok", "run_id": 5, "head_sha": head, "status": "completed", "conclusion": "success"}
        cases = {
            "no run": ({"workflow_runs": []}, None),
            "run failed": ({"workflow_runs": [{**run, "conclusion": "failure"}]}, None),
            "run still running": ({"workflow_runs": [{**run, "status": "in_progress", "conclusion": None}]}, None),
            "wrong event": ({"workflow_runs": [{**run, "event": "push"}]}, None),
            "wrong sha": ({"workflow_runs": [{**run, "head_sha": OTHER}]}, None),
            "another workflow": ({"workflow_runs": [{**run, "path": "wiki-sync.yml@refs/heads/main"}]}, None),
            "newest run failed": ({"workflow_runs": [run, {**run, "id": 6, "conclusion": "failure"}]},
                                   {"jobs": [{**job, "run_id": 6}]}),
            "no run list": ({}, None),
            "ci-ok failed": (None, {"jobs": [{**job, "conclusion": "failure"}]}),
            "ci-ok skipped": (None, {"jobs": [{**job, "conclusion": "skipped"}]}),
            "ci-ok running": (None, {"jobs": [{**job, "status": "in_progress", "conclusion": None}]}),
            "ci-ok of another run": (None, {"jobs": [{**job, "run_id": 4}]}),
            "ci-ok at another sha": (None, {"jobs": [{**job, "head_sha": OTHER}]}),
            "another job passed": (None, {"jobs": [{**job, "name": "workspace"}]}),
            "no jobs": (None, {"jobs": []}),
            "no job list": (None, {}),
        }
        for name, (runs, jobs) in cases.items():
            skip, reason, _ = self.repo.run(merge, runs=runs, jobs=jobs)
            self.assertFalse(skip, name)
            self.assertIn("ci.yml", reason, name)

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


class ForgeHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        pass

    def respond(self, body):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        url = urlsplit(self.path)
        key = url.path.removeprefix("/api/v1/repos/euhedral/RustEE")
        route = self.server.responses.get(key)
        if key.endswith("/statuses"):
            revision = key.split("/")[2]
            route = self.server.published.get(revision, [])
        elif route is None:
            self.send_error(404)
            return
        if parse_qs(url.query).get("page", ["1"]) != ["1"]:
            route = []
        self.respond(route.encode() if isinstance(route, str) else json.dumps(route).encode())

    def do_POST(self):
        key = urlsplit(self.path).path.removeprefix("/api/v1/repos/euhedral/RustEE/statuses/")
        status = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        stored = self.server.published.setdefault(key, [])
        stored.append(status | {"id": len(stored) + 1, "creator": {"login": "gate-rustee"}})
        self.respond(b"{}")


class ProofCarry(unittest.TestCase):
    def test_verified_merge_attests_proofs_for_the_next_pull_request(self):
        from pick import REPORT_STEP
        from selection_wire import TRUSTED_PICK_PATHS, decode

        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        workspace = Path(temporary.name) / "repo"
        workspace.mkdir()
        repo = Repo(workspace)
        repo.git("checkout", "-q", "topic")
        source = Path(HERE).parents[1]
        files = set(TRUSTED_PICK_PATHS) | {"scripts/ci/miri-shards.json"}
        for name in files:
            target = workspace / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / name, target)
        repo.write("Cargo.toml", '[workspace]\nmembers = ["proof-example"]\n')
        (workspace / "proof-example").mkdir()
        repo.write("proof-example/Cargo.toml", '[package]\nname = "proof-example"\n[package.metadata.verus]\nverify = true\n')
        repo.write("proof-example/verus-files.toml", 'proven = ["src/lib.rs"]\n')
        (workspace / "euhedral-io/src").mkdir(parents=True)
        repo.write("euhedral-io/src/positional.rs", "initial")
        base = repo.commit("tooling")
        repo.git("branch", "-f", "main", base)
        repo.write("euhedral-io/src/positional.rs", "verified")
        pull_head = repo.commit("verified pull request")
        repo.git("checkout", "-q", "main")
        merge = repo.merge()
        repo.git("update-ref", "refs/remotes/origin/main", merge)

        proof = "verus/proof-example"
        io_check = "linux-tests/euhedral-io:unit_test"
        digests = {proof: "a" * 16, io_check: "b" * 16}
        job = {"run_id": 5, "head_sha": pull_head, "status": "completed", "conclusion": "success"}
        verify = {"name": "Verify release proofs", "conclusion": "success"}
        audit = {"name": "Audit release VIR", "conclusion": "success"}
        proof_job = job | {"id": 10, "name": "verus (proof-example)", "steps": [verify, audit]}
        gate = job | {"id": 9, "name": "ci-ok", "steps": [{"name": REPORT_STEP, "conclusion": "success"}]}
        run = job | {"id": 5, "path": "ci.yml", "event": "pull_request"}
        server = ThreadingHTTPServer(("127.0.0.1", 0), ForgeHandler)
        server.published = {}
        server.responses = {
            f"/commits/{merge}/pull": {"number": 7, "merged": True, "merge_commit_sha": merge,
                                       "base": {"ref": "main"}, "head": {"sha": pull_head}},
            "/actions/runs": {"workflow_runs": [run]},
            "/actions/runs/5/jobs": {"jobs": [gate, proof_job]},
            "/actions/runs/6/jobs": {"jobs": []},
            "/actions/jobs/9/logs": (
                f"rustee-bazel-evidence-v1 {io_check} success\n"
                f"rustee-bazel-digests-v1 {json.dumps(digests)}\n"
            ),
        }
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.server_close)
        self.addCleanup(thread.join)
        self.addCleanup(server.shutdown)

        api_url = f"http://127.0.0.1:{server.server_port}/api/v1"
        output = Path(temporary.name) / "outputs"
        env = {
            **os.environ, **ENV, "GITHUB_SHA": merge, "BEFORE": base,
            "GITHUB_RUN_ID": "6", "GITHUB_API_URL": api_url, "API_URL": api_url,
            "ATTEST_WRITE_TOKEN": "fixture", "PICK_READ_TOKEN": "fixture",
            "GITHUB_OUTPUT": str(output), "DEFAULT_BRANCH": "main", "EVENT": "push",
            "REPOSITORY": "euhedral/RustEE", "DIGEST_RESULT": "success",
            "DIGESTS": json.dumps(digests), "CATALOG": json.dumps(list(digests)),
            "TMPDIR": temporary.name,
        }

        def invoke(arguments, **updates):
            return subprocess.run(
                [sys.executable, "-I", "-B", *arguments], check=True, cwd=workspace,
                env=env | updates, capture_output=True, text=True, timeout=30,
            )

        def receipt():
            lines = dict(line.split("=", 1) for line in output.read_text().splitlines())
            output.unlink()
            return lines

        invoke(["scripts/ci/merge_push.py", "--github-output", str(output)])
        merged = receipt()
        self.assertEqual((merged["skip"], merged["proofs"]), ("true", "false"))
        env.update(VERUS_MATRIX=merged["verus_matrix"], MIRI_MATRIX=merged["miri_matrix"])
        invoke(["scripts/ci/pick_workflow.py"])
        selected = receipt()
        self.assertFalse(json.loads(selected["verus_run"]))
        self.assertEqual(decode(selected["selection"])["merged"][proof], pull_head)

        publish = [
            "-c", 'import runpy, sys; sys.path.insert(0, "scripts/ci"); runpy.run_path("scripts/ci/attest.py", run_name="__main__")',
            "--run-id", "6", "--before", base, "--selection", selected["selection"],
            "--groups", selected["groups"], "--digests", selected["digests"],
        ]
        for steps in ([verify], [verify, audit | {"conclusion": "failure"}]):
            server.responses["/actions/runs/5/jobs"] = {"jobs": [gate, proof_job | {"steps": steps}]}
            invoke(publish, VERIFIED_MERGE="true")
            self.assertNotIn("rustee/job/" + proof, {status["context"] for status in server.published.get(merge, [])})
        server.responses["/actions/runs/5/jobs"] = {"jobs": [gate, proof_job]}
        different = json.dumps(digests | {proof: "d" * 16})
        invoke([*publish[:-1], different], VERIFIED_MERGE="true")
        self.assertNotIn("rustee/job/" + proof, {status["context"] for status in server.published.get(merge, [])})
        invoke(publish, VERIFIED_MERGE="true")
        self.assertIn("rustee/job/" + proof, {status["context"] for status in server.published[merge]})

        repo.git("checkout", "-q", "-b", "next")
        repo.write("euhedral-io/src/positional.rs", "next pull request")
        repo.commit("change I/O")
        env.update(EVENT="pull_request", GITHUB_REF="refs/pull/8/head", BEFORE="",
                   DIGESTS=json.dumps(digests | {io_check: "c" * 16}))
        invoke(["scripts/ci/pick_workflow.py"])
        later = decode(receipt()["selection"])
        self.assertEqual(later["carried"], {proof: merge})
        self.assertEqual(later["selected"], [io_check])

        invoke(["scripts/ci/pick_workflow.py"], VERUS_MATRIX='{"include":[]}')
        self.assertEqual(receipt(), {})
        with (workspace / "scripts/ci/pick.py").open("a") as script:
            script.write("\n# changed trusted code\n")
        repo.commit("change trusted picker")
        invoke(["scripts/ci/pick_workflow.py"])
        self.assertEqual(receipt(), {})


        repo.git("checkout", "-q", "-b", "advanced", base)
        repo.write("main-advanced", "independent change")
        before = repo.commit("advance main")
        moved = repo.merge()
        server.responses[f"/commits/{moved}/pull"] = server.responses[f"/commits/{merge}/pull"] | {"merge_commit_sha": moved}
        env.update(EVENT="push", GITHUB_REF="refs/heads/main", GITHUB_SHA=moved, BEFORE=before,
                   DIGESTS=json.dumps(digests))
        invoke(["scripts/ci/merge_push.py", "--github-output", str(output)])
        advanced = receipt()
        self.assertEqual((advanced["skip"], advanced["proofs"]), ("true", "false"))
        invoke(["scripts/ci/pick_workflow.py"], VERUS_MATRIX=advanced["verus_matrix"])
        self.assertNotIn(proof, decode(receipt()["selection"])["merged"])


class Outputs(unittest.TestCase):
    def test_a_skip_publishes_what_a_change_affecting_nothing_publishes(self):
        crates = M.workspace_crates(os.path.join(HERE, "..", ".."))

        outputs = M.nothing_affected(crates, "verified merge")
        self.assertEqual(outputs["any"], "false")
        self.assertEqual(outputs["lint_any"], "false")
        self.assertEqual(outputs["miri"], "false")
        self.assertEqual(outputs["miri_matrix"], '{"include":[]}')
        self.assertTrue(all(outputs[crate] == "false" for crate in crates))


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
        self.assertIn("euhedral_core=false", lines)
        self.assertNotIn("proofs=true", lines)
        self.assertIn("any=false", lines)
        self.assertIn('miri_matrix={"include":[]}', lines)
        self.assertEqual(self.run_main(lambda env: (False, "r")), ["skip=false"])

    def test_an_exception_runs_the_pipeline(self):
        def boom(env):
            raise RuntimeError("x")

        self.assertEqual(self.run_main(boom), ["skip=false"])


class RealGit(unittest.TestCase):
    def test_run_git_reads_a_real_repository(self):
        # decide() is tested with a fake git: this runs the real one, so an undefined or wrong tool name fails here.
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run([M.GIT, "init", "-q", directory], check=True)
            subprocess.run([M.GIT, "-C", directory, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q",
                            "--allow-empty", "-m", "x"], check=True)
            here = os.getcwd()
            os.chdir(directory)
            try:
                self.assertRegex(M.run_git("rev-parse", "HEAD"), M.SHA)
            finally:
                os.chdir(here)


if __name__ == "__main__":
    unittest.main()
