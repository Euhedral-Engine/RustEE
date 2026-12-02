#!/usr/bin/env python3
"""Decide whether a push to main is only the merge of a pull request that CI already ran on.

The pull request ran the pipeline; the merge commit that lands on main adds nothing to it. A direct push to main is
different and must run. The decision fails closed: only a positive answer from the forge's API skips, and an answer
that names a merged pull request into main whose merge commit is exactly the pushed commit. Any other answer, an
error, a timeout, a missing token or malformed data runs the pipeline.

Usage (the workflow's step; the token comes from the environment, never from an argument):
    python3 scripts/ci/merge_push.py --github-output "$GITHUB_OUTPUT"
Writes `skip=true` or `skip=false` and prints one line naming the reason.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

TIMEOUT_SECONDS = 20
SHA = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]*/[A-Za-z0-9_-][A-Za-z0-9_.-]*")


def merged_pull_request(answer, sha, base="main"):
    """The number of the pull request `answer` names as merged into `base` with merge commit `sha`, else None."""
    if not isinstance(answer, dict):
        return None
    number = answer.get("number")
    merge_commit = answer.get("merge_commit_sha")
    target = answer.get("base")
    if answer.get("merged") is not True or isinstance(number, bool) or not isinstance(number, int):
        return None
    if not isinstance(merge_commit, str) or merge_commit != sha:
        return None
    if not isinstance(target, dict) or target.get("ref") != base:
        return None
    return number


def fetch(url, token):
    """The parsed JSON answer of a GET, or None for any failure (status, network, timeout, bad JSON)."""
    request = urllib.request.Request(url, headers={"Authorization": f"token {token}", "Accept": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT_SECONDS) as response:
            if response.status != 200:
                return None
            return json.loads(response.read().decode("utf-8"))
    except (OSError, ValueError, urllib.error.URLError):
        return None


def decide(env, get=fetch):
    """(skip, reason) for a run described by the environment `env`; `get(url, token)` answers the API call."""
    if env.get("GITHUB_EVENT_NAME") != "push" or env.get("GITHUB_REF") != "refs/heads/main":
        return False, "not a push to main"
    sha = env.get("GITHUB_SHA", "")
    repo = env.get("GITHUB_REPOSITORY", "")
    api = env.get("GITHUB_API_URL", "").rstrip("/")
    token = env.get("GITEA_TOKEN", "")
    if not SHA.fullmatch(sha) or not REPO.fullmatch(repo):
        return False, "the pushed commit or the repository is not recognised"
    if not token or not api.startswith(("http://", "https://")):
        return False, "no token or API address to ask the forge"
    owner, name = repo.split("/")
    url = f"{api}/repos/{urllib.parse.quote(owner)}/{urllib.parse.quote(name)}/commits/{sha}/pull"
    number = merged_pull_request(get(url, token), sha)
    if number is None:
        return False, "the forge does not name a merged pull request for this commit"
    return True, f"merge of pull request #{number}"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--github-output", required=True)
    args = parser.parse_args(argv)
    try:
        skip, reason = decide(os.environ)
    except Exception as error:  # fail closed: whatever went wrong, the pipeline runs
        skip, reason = False, f"the decision failed ({type(error).__name__})"
    with open(args.github_output, "a") as out:
        out.write(f"skip={'true' if skip else 'false'}\n")
    print(f"merge push: {'skipping CI, ' if skip else 'running CI: '}{reason}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
