#!/usr/bin/env python3
"""Publish digest results from a protected Gitea Bazel run."""

import argparse
import json
import os
import subprocess
import sys

from pick import (
    Doubt, FAILURES, Gitea, PREFIX, SHA, add_arguments, clean_merge, evidence,
    check_execution, execution, group_step, merged_checks, run_jobs, target_evidence, valid_digests, windows_group,
)


def outcomes(selected, groups, jobs, digests, reported):
    results = {}
    selected = set(selected)
    observed_failures = {name for name, result in reported.items() if result == "failure"}
    for name in sorted(selected | observed_failures):
        if name not in groups or name not in digests:
            continue
        job, step = group_step(groups[name])
        record = jobs.get(job, {})
        if name.startswith(("miri/", "verus/")):
            result = check_execution(groups[name], jobs)
        elif execution(record, step) in ("success", "failure"):
            result = reported.get(name)
        else:
            continue
        if result == "success" and name in selected:
            results[name] = "success"
        elif result in FAILURES:
            results[name] = "failure"
    return results


def records(groups, jobs, digests, selection, standing, reported=None):
    selected = selection["selected"]
    fresh = outcomes(selected, groups, jobs, digests, reported or {})
    for name, result in fresh.items():
        yield name, result, f"key {digests[name]}"

    selected = set(selected)
    for name, base in (selection["carried"] | selection.get("merged", {})).items():
        if name in selected or name in fresh or name not in digests or standing.get(name) in FAILURES:
            continue
        if isinstance(base, str) and SHA.fullmatch(base):
            yield name, "success", f"carried from {base[:8]}; key {digests[name]}"


def windows_results(raw_digests, raw_selection):
    """Accept only keyed Windows results assigned a single execution decision."""
    empty = {}, {}, {"selected": [], "carried": {}}
    try:
        values = json.loads(raw_digests)
        selection = json.loads(raw_selection)
        if not isinstance(values, dict) or not isinstance(selection, dict):
            return empty
        groups = {name: group for name in values if (group := windows_group(name))}
        digests = valid_digests(values, groups)
        chosen = selection["selected"]
        carried = selection["carried"]
        if not isinstance(chosen, list) or not isinstance(carried, dict) or selection.get("merged"):
            return empty
        selected = [name for name in chosen if isinstance(name, str) and name in digests]
        carried = {
            name: base for name, base in carried.items()
            if name in digests and isinstance(base, str) and SHA.fullmatch(base) and name not in selected
        }
        return groups, digests, {"selected": selected, "carried": carried}
    except (ValueError, KeyError, TypeError):
        return empty


def exact_tree_windows(proof):
    if proof is None:
        return {}, {}, {}
    head, verified = proof
    groups = {name: group for name in verified if (group := windows_group(name))}
    digests = valid_digests(verified, groups)
    return groups, digests, dict.fromkeys(digests, head)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_arguments(parser)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--selection", type=json.loads, required=True)
    parser.add_argument("--digests", type=json.loads, required=True)
    args = parser.parse_args()
    if (
        args.event not in ("push", "workflow_dispatch")
        or os.environ.get("GITHUB_EVENT_NAME") != args.event
        or os.environ.get("GITHUB_REF") != "refs/heads/main"
        or os.environ.get("GITHUB_SHA") != args.sha
        or os.environ.get("GITHUB_RUN_ID") != str(args.run_id)
        or not SHA.fullmatch(args.sha)
    ):
        parser.error("Attestation requires this run of the protected main workflow")
    token = os.environ.get("ATTEST_WRITE_TOKEN")
    if not token:
        parser.error("ATTEST_WRITE_TOKEN is required")
    if args.api_url != os.environ.get("GITHUB_API_URL") or args.repository != os.environ.get("GITHUB_REPOSITORY"):
        parser.error("Attestation API must match the current workflow repository")
    digests = valid_digests(args.digests, args.groups)
    if not digests:
        return 0
    try:
        api = Gitea(args.api_url, args.repository, token)
        jobs = run_jobs(api, args.run_id, args.sha)
        standing = evidence(api.statuses(args.sha), digests)
        selection = args.selection
        if args.event == "workflow_dispatch":
            selection = {"selected": list(args.groups), "carried": {}}
        if args.event == "push" and selection.get("merged"):
            verified = {}
            if SHA.fullmatch(args.before):
                verified = merged_checks(
                    {name: digests[name] for name in selection["merged"] if name in digests},
                    clean_merge(api, args.sha, args.before, args.groups),
                )
            selection = selection | {"merged": verified}
        report = target_evidence(",".join(os.environ.get(name, "") for name in ("BAZEL_EVIDENCE", "RELEASE_EVIDENCE", "DEVICE_EVIDENCE")))
        for name, state, description in records(args.groups, jobs, digests, selection, standing, report):
            api.request(f"/statuses/{args.sha}", {
                "context": PREFIX + name,
                "state": state,
                "description": description,
            })
    except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError) as error:
        print(f"Unable to publish Bazel job statuses ({type(error).__name__})", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
