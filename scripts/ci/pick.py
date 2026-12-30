#!/usr/bin/env python3
"""Select logical Bazel checks using trusted Gitea history."""

import argparse
import json
import os
import re
import subprocess
import sys
from urllib.request import HTTPRedirectHandler, Request, build_opener

from merge_push import Doubt, REPO, SHA, check_history, merged_pull_request, run_git

DIGEST = re.compile(r"[0-9a-f]{16}")
DESCRIPTION = re.compile(r"(?:^| )key ([0-9a-f]{16})$")
PREFIX = "rustee/job/"
GATE_USER = "gate-rustee"
RUN_STEP = "Run selected targets"
FAILURES = frozenset(("failure", "error"))


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Gitea:
    def __init__(self, url, repository, token):
        if not url.startswith(("http://", "https://")) or not REPO.fullmatch(repository):
            raise ValueError("Invalid Gitea API address or repository")
        self.base = f"{url.rstrip('/')}/repos/{repository}"
        self.token = token
        self.opener = build_opener(NoRedirect())

    def request(self, path, body=None):
        headers = {"Authorization": f"token {self.token}"} if self.token else {}
        data = None
        if body is not None:
            data = json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
        with self.opener.open(Request(self.base + path, data, headers), timeout=20) as response:
            return json.load(response)

    def pages(self, path, field=None):
        records = []
        seen = set()
        separator = "&" if "?" in path else "?"
        for page in range(1, 21):
            batch = self.request(f"{path}{separator}limit=50&page={page}")
            if field is not None and isinstance(batch, dict):
                batch = batch.get(field)
            if not isinstance(batch, list):
                raise ValueError("Expected paginated records")
            if not batch:
                return records
            for item in batch:
                if not isinstance(item, dict) or type(item.get("id")) is not int:
                    raise ValueError("Missing record ID")
                if item["id"] in seen:
                    raise ValueError("Repeated record in pagination")
                seen.add(item["id"])
                records.append(item)
        raise ValueError("Record pagination limit reached")

    def statuses(self, sha):
        return self.pages(f"/commits/{sha}/statuses")


def evidence(statuses, digests):
    """Return the newest relevant trusted status per logical check."""
    relevant = {}
    for status in sorted(statuses, key=lambda item: item["id"], reverse=True):
        creator = status.get("creator")
        if not isinstance(creator, dict) or creator.get("login") != GATE_USER:
            continue
        context = status.get("context", "")
        if not isinstance(context, str) or not context.startswith(PREFIX):
            continue
        name = context.removeprefix(PREFIX)
        if name not in digests or name in relevant:
            continue
        state = status.get("status") or status.get("state")
        match = DESCRIPTION.search(status.get("description") or "")
        if match and match[1] == digests[name]:
            relevant[name] = state
        elif not match and state in FAILURES:
            relevant[name] = state
    return relevant


def match_history(digests, shas, api):
    remaining = dict(digests)
    carried = {}
    blocked = set()
    for sha in shas:
        if not remaining:
            break
        try:
            states = evidence(api.statuses(sha), remaining)
        except (OSError, ValueError, KeyError, TypeError) as error:
            print(f"Unable to read statuses at {sha[:8]} ({type(error).__name__})", file=sys.stderr)
            blocked.update(remaining)
            break
        for name, state in states.items():
            del remaining[name]
            if state == "success":
                carried[name] = sha
            else:
                blocked.add(name)
    return carried, blocked


def run_jobs(api, run_id, sha):
    jobs = {}
    for job in api.pages(f"/actions/runs/{run_id}/jobs", "jobs"):
        if job.get("run_id") != run_id or job.get("head_sha") != sha:
            raise ValueError("Job does not belong to the expected run")
        name = job["name"]
        if name in jobs:
            raise ValueError("Ambiguous job name")
        jobs[name] = job
    return jobs


def execution(job, step_name):
    if job.get("status") != "completed":
        return None
    steps = [step for step in job.get("steps", []) if step.get("name") == step_name]
    if len(steps) != 1:
        return None
    conclusion = job.get("conclusion")
    if conclusion == steps[0].get("conclusion"):
        return conclusion
    return None


def clean_merge(api, sha, before):
    """Find a green PR run for precisely the pushed tree."""
    found = merged_pull_request(api.request(f"/commits/{sha}/pull"), sha)
    if found is None:
        return None
    _, head = found
    check_history(sha, before, head, run_git)
    if run_git("rev-parse", f"{head}^{{tree}}") != run_git("rev-parse", f"{sha}^{{tree}}"):
        return None
    runs = api.pages(f"/actions/runs?head_sha={head}&event=pull_request", "workflow_runs")
    matching = [
        run for run in runs
        if run.get("event") == "pull_request" and run.get("head_sha") == head
        and run.get("path", "").split("@")[0] in ("ci.yml", ".gitea/workflows/ci.yml")
    ]
    if not matching:
        return None
    latest = max(matching, key=lambda run: run["id"])
    if latest.get("status") == "completed" and latest.get("conclusion") == "success":
        jobs = run_jobs(api, latest["id"], head)
        gate = jobs.get("ci-ok", {})
        if gate.get("status") == "completed" and gate.get("conclusion") == "success":
            return head, jobs
    return None


def valid_digests(value, names):
    if not isinstance(value, dict):
        return {}
    return {
        name: value[name] for name in names
        if isinstance(value.get(name), str) and DIGEST.fullmatch(value[name])
    }


def group_step(group):
    if isinstance(group, str):
        return group, RUN_STEP
    return group["job"], group["step"]


def merged_checks(names, groups, proof):
    if proof is None:
        return {}
    head, jobs = proof
    merged = {}
    for name in names:
        if name not in groups:
            continue
        job, step = group_step(groups[name])
        if execution(jobs.get(job, {}), step) == "success":
            merged[name] = head
    return merged


def plan(names, digests, event, sha, base_sha, api, before="", groups=None):
    carried = {}
    merged = {}
    start = sha if event == "push" else base_sha if event == "pull_request" else ""
    if api and SHA.fullmatch(start):
        try:
            shas = run_git("rev-list", "--first-parent", "--max-count=50", start).splitlines()
            carried, blocked = match_history(digests, shas, api)
            candidates = digests.keys() - carried.keys() - blocked
            if event == "push" and SHA.fullmatch(before) and candidates and groups:
                merged = merged_checks(candidates, groups, clean_merge(api, sha, before))
        except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError) as error:
            print(f"Unable to walk history ({type(error).__name__})", file=sys.stderr)
    return {
        "selected": [name for name in names if name not in carried and name not in merged],
        "carried": carried,
        "merged": merged,
    }


def add_arguments(parser):
    parser.add_argument("--api-url", default=os.environ.get("GITHUB_API_URL", ""))
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", ""))
    parser.add_argument("--sha", default=os.environ.get("GITHUB_SHA", ""))
    parser.add_argument("--before", default="")
    parser.add_argument("--groups", type=json.loads, default={})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_arguments(parser)
    parser.add_argument("--base-sha", default="")
    parser.add_argument("--keys", type=json.loads, required=True)
    parser.add_argument("--digests", default="")
    args = parser.parse_args()
    try:
        digests = valid_digests(json.loads(args.digests), args.keys)
    except ValueError:
        digests = {}
    api = None
    protected = os.environ.get("GITHUB_REF") == "refs/heads/main"
    if args.api_url and args.repository and (protected or args.event == "pull_request"):
        try:
            token = os.environ.get("PICK_READ_TOKEN", "") if protected else ""
            api = Gitea(args.api_url, args.repository, token)
        except ValueError:
            print("Invalid Gitea API configuration", file=sys.stderr)
    print(json.dumps(plan(args.keys, digests, args.event, args.sha, args.base_sha, api, args.before, args.groups)))


if __name__ == "__main__":
    main()
