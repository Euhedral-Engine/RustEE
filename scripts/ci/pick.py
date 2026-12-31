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
from selection_wire import TRUSTED_PICK_PATHS
from windows_wire import MAX_JSON_BYTES, PREFIX as WINDOWS_WIRE_PREFIX
from windows_wire import pack as pack_windows, unpack as unpack_windows

DIGEST = re.compile(r"[0-9a-f]{16}")
DESCRIPTION = re.compile(r"(?:^| )key ([0-9a-f]{16})$")
PREFIX = "rustee/job/"
GATE_USER = "gate-rustee"
RUN_STEP = "Run selected targets"
REPORT_STEP = "Report Bazel target evidence (gitea)"
FAILURES = frozenset(("failure", "error"))
DEVICE_FINGERPRINT = re.compile(r"[0-9a-f]{64}")
DEVICE_JOB = "GPU device tests"
DEVICE_STEP = "Run GPU device tests (gitea)"
WINDOWS_STEPS = {
    "windows-tests": "Run Bazel tests on Windows",
    "windows-clippy": "Run Clippy on Windows",
}
WINDOWS_LABEL = re.compile(r"[a-zA-Z0-9._+/:@=-]+")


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
        self._status_cache = {}

    def request(self, path, body=None):
        headers = {"Authorization": f"token {self.token}"} if self.token else {}
        data = None
        if body is not None:
            data = json.dumps(body).encode()
            headers["Content-Type"] = "application/json"
        with self.opener.open(Request(self.base + path, data, headers), timeout=20) as response:
            return json.load(response)

    def job_logs(self, job_id):
        if type(job_id) is not int or job_id <= 0:
            raise ValueError("Missing CI gate log ID")
        headers = {"Authorization": f"token {self.token}"} if self.token else {}
        request = Request(f"{self.base}/actions/jobs/{job_id}/logs", headers=headers)
        with self.opener.open(request, timeout=20) as response:
            limit = 512 * 1024
            content = response.read(limit + 1)
        if len(content) > limit:
            raise ValueError("CI gate log is too large")
        return content.decode("utf-8")

    def pages(self, path, field=None, page_limit=20):
        records = []
        seen = set()
        separator = "&" if "?" in path else "?"
        for page in range(1, page_limit + 1):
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
        if sha not in self._status_cache:
            self._status_cache[sha] = self.pages(f"/commits/{sha}/statuses", page_limit=64)
        return self._status_cache[sha]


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


def windows_group(key):
    if not isinstance(key, str):
        return None
    prefix, _, label = key.partition("/")
    if not WINDOWS_LABEL.fullmatch(label):
        return None
    step = WINDOWS_STEPS.get(prefix)
    return {"job": "Windows Bazel checks", "step": step} if step else None


def windows_history(names, shas, api, limit=MAX_JSON_BYTES):
    """Keep the newest complete ancestor batches that fit the trusted snapshot."""
    names = {name for name in names if windows_group(name)}
    history = {}
    seen = set()
    barriers = set()
    size = 2
    accepted = pack_windows(history)
    for sha in shas:
        if not names or names <= barriers:
            break
        try:
            statuses = sorted(api.statuses(sha), key=lambda item: item["id"], reverse=True)
            for status in statuses:
                creator = status.get("creator")
                if not isinstance(creator, dict) or creator.get("login") != GATE_USER:
                    continue
                context = status.get("context")
                if not isinstance(context, str) or not context.startswith(PREFIX):
                    continue
                name = context.removeprefix(PREFIX)
                if name not in names or name in barriers:
                    continue
                state = status.get("status") or status.get("state")
                if state != "success" and state not in FAILURES:
                    continue
                match = DESCRIPTION.search(status.get("description") or "")
                digest = match[1] if match else ""
                if not digest and state == "success":
                    continue
                association = name, digest
                if association in seen:
                    continue
                row = [digest, state, sha]
                # Account for both the per-key JSON and record delimiters using the wire encoding.
                extra = len(json.dumps(row, separators=(",", ":"))) + 1
                if name not in history:
                    extra += len(json.dumps(name)) + 3
                if size + extra > limit:
                    return unpack_windows(accepted)
                size += extra
                history.setdefault(name, []).append(row)
                seen.add(association)
                if not digest:
                    barriers.add(name)
            accepted = pack_windows(history)
        except (OSError, ValueError, KeyError, TypeError):
            break
    return unpack_windows(accepted)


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


def target_evidence(value):
    results = {}
    for entry in value.split(","):
        if not re.fullmatch(r"[a-z0-9-]+/[a-zA-Z0-9._+/:@=-]+ (success|failure)", entry):
            continue
        target, result = entry.split()
        if results.get(target) != "failure":
            results[target] = result
    return results


def device_runtime_matches(expected, executed):
    return DEVICE_FINGERPRINT.fullmatch(expected) is not None and expected == executed


def exact_tree_evidence(logs, jobs=None, groups=None):
    markers = {name: [] for name in (
        "rustee-bazel-evidence-v1", "rustee-bazel-digests-v1",
        "rustee-windows-evidence-v1", "rustee-windows-digests-v1", "rustee-device-identity-v1",
    )}
    for line in logs.splitlines():
        line = re.sub(r"^\d{4}-\d{2}-\d{2}T\S+ +", "", line)
        marker, _, value = line.partition(" ")
        if marker in markers:
            markers[marker].append(value)
    reports, digests, windows_reports, windows_digests, device_identities = markers.values()
    if len(reports) != 1 or len(digests) != 1:
        return {}
    device_matches = False
    if len(device_identities) == 1:
        identities = device_identities[0].split()
        if len(identities) == 2 and device_runtime_matches(*identities):
            device_matches = execution((jobs or {}).get(DEVICE_JOB, {}), DEVICE_STEP) == "success"
    passed = {
        name for name, result in target_evidence(reports[0]).items()
        if result == "success" and (not name.startswith("device/") or device_matches)
    }
    for name, group in (groups or {}).items():
        if name.startswith(("miri/", "verus/")) and check_execution(group, jobs or {}) == "success":
            passed.add(name)
    verified = valid_digests(json.loads(digests[0] or "{}"), (
        name for name in passed if not windows_group(name)
    ))
    if len(windows_reports) == len(windows_digests) == 1:
        observed = {}
        try:
            evidence = windows_reports[0]
            if evidence.startswith(WINDOWS_WIRE_PREFIX):
                evidence = unpack_windows(evidence)
            if not isinstance(evidence, str):
                return verified
            for name, result in target_evidence(evidence).items():
                group = windows_group(name)
                if result == "success" and group and check_execution(group, jobs or {}) == "success":
                    observed[name] = group
            verified.update(valid_digests(unpack_windows(windows_digests[0] or "{}"), observed))
        except ValueError:
            pass
    return verified


def clean_merge(api, sha, before, groups=None):
    """Find a green PR run for precisely the pushed tree."""
    found = merged_pull_request(api.request(f"/commits/{sha}/pull"), sha)
    if found is None:
        return None
    _, head = found
    check_history(sha, before, head, run_git)
    if run_git("rev-parse", f"{head}^{{tree}}") != run_git("rev-parse", f"{sha}^{{tree}}"):
        return None
    try:
        run_git("diff", "--quiet", before, head, "--", *TRUSTED_PICK_PATHS)
    except subprocess.CalledProcessError:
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
        if execution(gate, REPORT_STEP) == "success":
            return head, exact_tree_evidence(api.job_logs(gate.get("id")), jobs, groups)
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


def check_execution(group, jobs):
    """Pass only when every required step ran, and fail only on an observed required step."""
    job, step = group_step(group)
    record = jobs.get(job, {})
    required = group.get("required_steps", (step,)) if isinstance(group, dict) else (step,)
    results = [execution(record, name) for name in required]
    if results and all(result == "success" for result in results):
        return "success"
    if any(result in FAILURES for result in results):
        return "failure"
    return None


def merged_checks(digests, proof):
    if proof is None:
        return {}
    head, verified = proof
    return {name: head for name, digest in digests.items() if verified.get(name) == digest}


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
                merged = merged_checks({name: digests[name] for name in candidates}, clean_merge(api, sha, before, groups))
        except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError) as error:
            print(f"Unable to walk history ({type(error).__name__})", file=sys.stderr)
    return {
        "selected": [name for name in names if name not in carried and name not in merged],
        "carried": carried,
        "merged": merged,
    }


def decode_groups(raw):
    """Read grouped transport while accepting existing expanded pick receipts."""
    value = json.loads(raw)
    if isinstance(value, dict):
        return value
    groups = {}
    if not isinstance(value, list):
        raise ValueError("Invalid job group inventory")
    for entry in value:
        if not isinstance(entry, list) or len(entry) != 2:
            raise ValueError("Invalid job group entry")
        keys, group = entry
        if not isinstance(keys, list) or not isinstance(group, dict):
            raise ValueError("Invalid job group entry")
        for key in keys:
            if not isinstance(key, str) or key in groups:
                raise ValueError("Unknown or repeated check in job group")
            groups[key] = group
    return groups


def add_arguments(parser):
    parser.add_argument("--api-url", default=os.environ.get("GITHUB_API_URL", ""))
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", ""))
    parser.add_argument("--sha", default=os.environ.get("GITHUB_SHA", ""))
    parser.add_argument("--before", default="")
    parser.add_argument("--groups", type=decode_groups, default={})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_arguments(parser)
    parser.add_argument("--base-sha", default="")
    parser.add_argument("--keys", type=json.loads, required=True)
    parser.add_argument("--digests", default="")
    parser.add_argument("--windows-keys", type=json.loads)
    args = parser.parse_args()
    try:
        digests = valid_digests(json.loads(args.digests), args.keys)
    except ValueError:
        digests = {}
    api = None
    protected = os.environ.get("GITHUB_REF") == "refs/heads/main"
    if args.api_url and args.repository and (protected or args.event == "pull_request"):
        try:
            token = os.environ.get("PICK_READ_TOKEN", "")
            api = Gitea(args.api_url, args.repository, token)
        except ValueError:
            print("Invalid Gitea API configuration", file=sys.stderr)
    selection = plan(args.keys, digests, args.event, args.sha, args.base_sha, api, args.before, args.groups)
    if args.windows_keys is not None:
        history = {}
        start = args.sha if args.event == "push" else args.base_sha if args.event == "pull_request" else ""
        if api and SHA.fullmatch(start):
            try:
                shas = run_git("rev-list", "--first-parent", "--max-count=50", start).splitlines()
                history = windows_history(args.windows_keys, shas, api)
            except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError):
                pass
        selection = {"selection": selection, "windows_history": pack_windows(history)}
    print(json.dumps(selection))


if __name__ == "__main__":
    main()
