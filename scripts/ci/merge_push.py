#!/usr/bin/env python3
"""Decide whether a push to main is only the merge of a pull request that CI already ran on.

The pull request ran the pipeline; a merge commit that adds nothing to it need not run it again. A direct push to main,
or a merge that brings in anything untested, must run. The forge records a push that carries an open pull request's head
as that pull request's merge, so its answer alone proves nothing. The run is skipped only if ALL of these hold:
  a. the forge names a merged pull request into main whose merge commit is exactly the pushed commit;
  b. the pushed commit has exactly two parents: the commit main was at before the push, then the pull request's head;
  c. its tree is the tree a plain merge of those two parents gives (the merge commit adds nothing of its own);
  d. the pull request's head passed the pipeline: the newest `ci.yml` run for the event `pull_request` at that head
     completed with success, and so did its `ci-ok` job (a commit status is not used: anyone with write access can post one).
Anything else, an error, a timeout, a missing token or malformed data runs the pipeline (it fails closed).

Usage (the workflow's step; the token comes from the environment, never from an argument):
    python3 -I scripts/ci/merge_push.py --github-output "$GITHUB_OUTPUT"
Writes `skip=true|false`. On a skip it also writes every output `affected.py` writes for a change that affects nothing,
except for warming the protected proof cache. Prints one line naming the reason (and the HTTP status of a failed call).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

GIT = "/usr/bin/git"
TIMEOUT_SECONDS = 20
SHA = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]*/[A-Za-z0-9_-][A-Za-z0-9_.-]*")
WORKFLOW = "ci.yml"
CI_JOB = "ci-ok"
LIMIT = 100


class Doubt(Exception):
    """Something the skip needs is missing or wrong: the pipeline runs. The message is the reason."""


def fetch(url, token):
    """(HTTP status, parsed JSON or None) of a GET; status 0 for a network failure, timeout or a bad answer."""
    request = urllib.request.Request(url, headers={"Authorization": f"token {token}", "Accept": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT_SECONDS) as response:
            return response.status, json.loads(response.read().decode("utf-8"))
    except urllib.error.HTTPError as error:
        return error.code, None
    except (OSError, ValueError):
        return 0, None


def run_git(*args):
    return subprocess.run([GIT, *args], check=True, capture_output=True, text=True).stdout.strip()


def merged_pull_request(answer, sha, base="main"):
    """(number, head sha) of the pull request `answer` names as merged into `base` with merge commit `sha`, else None."""
    if not isinstance(answer, dict):
        return None
    number, target, head = answer.get("number"), answer.get("base"), answer.get("head")
    if answer.get("merged") is not True or isinstance(number, bool) or not isinstance(number, int):
        return None
    if answer.get("merge_commit_sha") != sha:
        return None
    if not isinstance(target, dict) or target.get("ref") != base:
        return None
    head_sha = head.get("sha") if isinstance(head, dict) else None
    if not isinstance(head_sha, str) or not SHA.fullmatch(head_sha):
        return None
    return number, head_sha


def latest_run(answer, head):
    """The newest run of `WORKFLOW` for the event `pull_request` at `head` that `answer` lists, else None."""
    runs = answer.get("workflow_runs") if isinstance(answer, dict) else None
    if not isinstance(runs, list):
        return None
    mine = [
        r for r in runs
        if isinstance(r, dict) and r.get("head_sha") == head and r.get("event") == "pull_request"
        and isinstance(r.get("path"), str) and r["path"].split("@")[0] == WORKFLOW
        and isinstance(r.get("id"), int) and not isinstance(r["id"], bool)
    ]
    return max(mine, key=lambda r: r["id"]) if mine else None


def passed(run, jobs, head):
    """True if `run` completed with success and `jobs` (its job list) holds a `ci-ok` job that completed with success."""
    if run is None or run.get("status") != "completed" or run.get("conclusion") != "success":
        return False
    listed = jobs.get("jobs") if isinstance(jobs, dict) else None
    if not isinstance(listed, list):
        return False
    gate = [j for j in listed if isinstance(j, dict) and j.get("name") == CI_JOB and j.get("run_id") == run["id"]
            and j.get("head_sha") == head]
    return len(gate) == 1 and gate[0].get("status") == "completed" and gate[0].get("conclusion") == "success"


def check_history(sha, before, head, git):
    """Raise `Doubt` unless `sha` is a merge of `before` and `head` that adds nothing of its own."""
    try:
        parents = git("rev-list", "--parents", "-n1", sha)
        if parents != f"{sha} {before} {head}":
            raise Doubt("the pushed commit is not a merge of the previous main and the pull request head")
        merged = git("merge-tree", "--write-tree", before, head).splitlines()[0]
        if not SHA.fullmatch(merged) or merged != git("rev-parse", f"{sha}^{{tree}}"):
            raise Doubt("the merge commit differs from a plain merge of its parents")
    except (subprocess.CalledProcessError, OSError, IndexError):
        raise Doubt("the history of the pushed commit could not be checked") from None


def decide(env, get=fetch, git=run_git):
    """(skip, reason) for a run described by the environment `env`; `get(url, token)` returns (status, JSON)."""
    if env.get("GITHUB_EVENT_NAME") != "push" or env.get("GITHUB_REF") != "refs/heads/main":
        return False, "not a push to main"
    sha, before = env.get("GITHUB_SHA", ""), env.get("BEFORE", "")
    repo, api, token = env.get("GITHUB_REPOSITORY", ""), env.get("API_URL", "").rstrip("/"), env.get("GITEA_TOKEN", "")
    if not SHA.fullmatch(sha) or not SHA.fullmatch(before) or not REPO.fullmatch(repo):
        return False, "the pushed commit, the commit before it or the repository is not recognised"
    if not token or not api.startswith(("http://", "https://")):
        return False, "no token or API address to ask the forge"
    root = f"{api}/repos/{urllib.parse.quote(repo.split('/')[0])}/{urllib.parse.quote(repo.split('/')[1])}"
    base, actions = f"{root}/commits", f"{root}/actions"
    try:
        status, answer = get(f"{base}/{sha}/pull", token)
        found = merged_pull_request(answer, sha)
        if found is None:
            raise Doubt(f"the forge does not name a merged pull request for this commit (HTTP {status})")
        number, head = found
        check_history(sha, before, head, git)
        status, answer = get(f"{actions}/runs?head_sha={head}&event=pull_request&limit={LIMIT}", token)
        run = latest_run(answer, head)
        if run is None:
            raise Doubt(f"pull request #{number}: no run of {WORKFLOW} for its head (HTTP {status})")
        status, jobs = get(f"{actions}/runs/{run['id']}/jobs?limit={LIMIT}", token)
        if not passed(run, jobs, head):
            raise Doubt(f"pull request #{number}: the run of {WORKFLOW} for its head did not pass `{CI_JOB}` (HTTP {status})")
    except Doubt as doubt:
        return False, str(doubt)
    return True, f"merge of pull request #{number}, whose head passed `{CI_JOB}`"


def workspace_crates(root):
    """The output names of the workspace members, as `affected.py` makes them."""
    with open(os.path.join(root, "Cargo.toml")) as f:
        members = re.search(r"^members\s*=\s*\[([^\]]*)\]", f.read(), re.M)
    names = re.findall(r'"([^"]+)"', members.group(1)) if members else []
    if not names:
        raise Doubt("the workspace members could not be read")
    return [name.replace("-", "_") for name in names]


def nothing_affected(crates, reason):
    """What `affected.py` publishes for a change that affects nothing."""
    out = {"any": "false", "everything": "false", "args": "", "packages": "", "crates": ""}
    out.update({"lint_any": "false", "lint_packages": "", "lint_crates": ""})
    out.update({crate: "false" for crate in crates})
    out.update({"miri": "false", "miri_matrix": '{"include":[]}', "miri_reasons": "", "reason": reason})
    return out


def warm_proofs(git=run_git):
    """Only protected jobs can publish proof actions for later pull requests."""
    changed = git("diff", "--name-only", "HEAD^", "HEAD", "--", "Cargo.*", "*/Cargo.toml", "mise.toml",
                  ".bazelversion", "scripts/ci/verus-version", "scripts/verus", "euhedral-weak-memory",
                  "euhedral-data-structures", "euhedral-hashing", "euhedral-hardware-utils", "euhedral-core",
                  "euhedral-ingest-proofs")
    return "true" if changed else "false"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--github-output", required=True)
    args = parser.parse_args(argv)
    try:
        skip, reason = decide(os.environ)
        lines = {"skip": "true"} if skip else {}
        if skip:
            root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
            lines.update(nothing_affected(workspace_crates(root), reason))
            lines["proofs"] = warm_proofs()
    except Exception as error:  # fail closed: whatever went wrong, the pipeline runs
        skip, reason, lines = False, f"the decision failed ({type(error).__name__})", {}
    with open(args.github_output, "a") as out:
        for key, value in ({"skip": "false"} if not skip else lines).items():
            out.write(f"{key}={value}\n")
    print(f"merge push: {'skipping CI, ' if skip else 'running CI: '}{reason}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
