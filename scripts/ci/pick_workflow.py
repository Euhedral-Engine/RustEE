#!/usr/bin/env python3
"""Validate the digest inventory and open the trusted selection path."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

CHECKED_PATHS = [
    ".gitea/workflows/ci.yml", "scripts/ci/action_graph.py", "scripts/ci/attest.py", "scripts/ci/catalog.py",
    "scripts/ci/digest.py", "scripts/ci/merge_push.py", "scripts/ci/pick.py",
    "scripts/ci/pick_workflow.py", "scripts/ci/run_selected.py",
]
GROUPS = {
    "linux-tests": ("Linux Bazel checks", "Run Bazel tests"),
    "linux-clippy": ("Linux Bazel checks", "Run Clippy with Bazel"),
    "linux-audio": ("Linux Bazel checks", "Bazel audio decoder tests (gitea)"),
    "release-core": ("Release stress and replay tests", "Run release stress tests (euhedral-core)"),
    "release-graph": ("Release stress and replay tests", "Run release stress tests (euhedral-graph)"),
    "release-gpu": ("Release stress and replay tests", "Run euhedral-gpu release replay tests"),
}
DIGEST = re.compile(r"[0-9a-f]{16}")


def git(*args):
    return subprocess.run(
        ["/usr/bin/git", *args], check=True, capture_output=True, text=True,
    ).stdout.strip()


def verified_inputs(env):
    event = env["EVENT"]
    if event not in {"push", "pull_request"} or env.get("DIGEST_RESULT") != "success":
        return None
    base = "refs/remotes/origin/" + env["DEFAULT_BRANCH"]
    base_sha = git("rev-parse", "--verify", f"{base}^{{commit}}")
    if event == "pull_request":
        for path in CHECKED_PATHS:
            if git("rev-parse", "--verify", f"{base_sha}:{path}") != git("rev-parse", "--verify", f"HEAD:{path}"):
                return None
    digests = json.loads(env["DIGESTS"])
    catalog = json.loads(env["CATALOG"])
    if not isinstance(digests, dict) or not isinstance(catalog, list):
        return None
    if any(not isinstance(key, str) or "\n" in key for key in catalog):
        return None
    if not set(digests) <= set(catalog):
        return None
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in digests.values()):
        return None
    keys = [key for key in catalog if key.split("/", 1)[0] in GROUPS]
    return base_sha, keys, {key: digests[key] for key in keys if key in digests}


def packed(value):
    return json.dumps(value, separators=(",", ":"))


def choose(env):
    inputs = verified_inputs(env)
    if inputs is None:
        return {}
    base_sha, keys, digests = inputs
    groups = {key: dict(zip(("job", "step"), GROUPS[key.split("/", 1)[0]])) for key in keys}
    revision = base_sha if env["EVENT"] == "pull_request" else "HEAD"
    with TemporaryDirectory() as directory:
        trusted = Path(directory)
        for script in ("pick.py", "merge_push.py"):
            (trusted / script).write_text(git("show", f"{revision}:scripts/ci/{script}") + "\n", encoding="utf-8")
        picker = subprocess.run(
            [
                sys.executable, "-E", str(trusted / "pick.py"), "--event", env["EVENT"],
                "--sha", git("rev-parse", "HEAD"), "--base-sha", base_sha,
                "--before", env.get("BEFORE", ""), "--digests", packed(digests), "--keys", packed(keys),
                "--groups", packed(groups), "--api-url", env["API_URL"], "--repository", env["REPOSITORY"],
            ], check=True, capture_output=True, text=True,
        )
    return {"digests": digests, "selection": json.loads(picker.stdout), "groups": groups}


def main():
    try:
        result = choose(os.environ)
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f"Running all Bazel targets after {type(error).__name__}", file=sys.stderr)
        result = {}
    with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf-8") as output:
        for name, value in result.items():
            output.write(f"{name}={packed(value)}\n")


if __name__ == "__main__":
    main()
