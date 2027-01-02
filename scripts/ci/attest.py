#!/usr/bin/env python3
"""Publish digest results from a protected Gitea Bazel run."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from pick import (
    DEVICE_FINGERPRINT, DEVICE_JOB, DEVICE_STEP, Doubt, FAILURES, Gitea, PREFIX, SHA,
    add_arguments, check_execution, clean_merge, device_runtime_matches, evidence, execution,
    group_step, match_history, merged_checks, run_git, run_jobs, target_evidence, valid_digests, windows_group,
)
from pick_workflow import discover, verus_groups
from selection_wire import decode as decode_selection
from windows_wire import unpack as unpack_windows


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
        job, _ = group_step(groups[name])
        record = jobs.get(job, {})
        if "cancelled" in (record.get("status"), record.get("conclusion")):
            continue
        if isinstance(base, str) and SHA.fullmatch(base):
            yield name, "success", f"carried from {base[:8]}; key {digests[name]}"


def windows_results(raw_digests, raw_selection):
    """Accept only keyed Windows results assigned a single execution decision."""
    empty = {}, {}, {"selected": [], "carried": {}}
    try:
        values = unpack_windows(raw_digests)
        selection = unpack_windows(raw_selection)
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


def first_parent(sha):
    shas = run_git("rev-list", "--first-parent", "--max-count=50", sha).splitlines()
    if not shas or shas[0] != sha or any(not SHA.fullmatch(ancestor) for ancestor in shas):
        raise ValueError("Unverified first-parent ancestry")
    return shas


def verify_windows_carries(api, sha, carried, digests):
    if not carried:
        return {}
    current, _ = match_history({name: digests[name] for name in carried}, first_parent(sha), api)
    return {name: base for name, base in carried.items() if current.get(name) == base}


def verify_merge_history(api, before, merged, digests):
    if not merged:
        return {}
    try:
        _, blocked = match_history({name: digests[name] for name in merged}, first_parent(before), api)
    except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError):
        return {}
    return {name: source for name, source in merged.items() if name not in blocked}


def eligible_device_evidence(jobs, expected, executed, explicitly_skipped):
    device = jobs.get(DEVICE_JOB, {})
    if explicitly_skipped:
        consistent = not device or "skipped" in (device.get("status"), device.get("conclusion"))
        return consistent and DEVICE_FINGERPRINT.fullmatch(expected) is not None
    return device_runtime_matches(expected, executed) and execution(device, DEVICE_STEP) in ("success", "failure")


def prepare_records(api, args, jobs, env):
    groups = args.groups.copy()
    digests = valid_digests(args.digests, groups)
    selection = args.selection.copy()
    windows_job = jobs.get("Windows Bazel checks", {})
    if windows_job.get("status") == "completed" and windows_job.get("conclusion") in ("success", "failure"):
        windows_groups, windows_digests, receipt = windows_results(
            env.get("WINDOWS_DIGESTS", ""), env.get("WINDOWS_SELECTION", ""),
        )
        groups.update(windows_groups)
        digests.update(windows_digests)
        windows_carried = {}
        if args.event == "push":
            try:
                windows_carried = verify_windows_carries(api, args.sha, receipt["carried"], windows_digests)
            except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError):
                pass
        selection["selected"] = selection["selected"] + receipt["selected"]
        selection["carried"] = selection["carried"] | windows_carried

    verified_merge = env.get("VERIFIED_MERGE") == "true"
    if args.event == "push" and SHA.fullmatch(args.before) and (selection["merged"] or verified_merge):
        try:
            proof = clean_merge(api, args.sha, args.before, groups)
        except (Doubt, OSError, subprocess.CalledProcessError, ValueError, KeyError, TypeError):
            proof = None
        selection["merged"] = merged_checks(
            {name: digests[name] for name in selection["merged"] if name in digests}, proof,
        )
        if verified_merge and not windows_job.get("conclusion") in ("success", "failure", "cancelled"):
            inherited_groups, inherited_digests, inherited = exact_tree_windows(proof)
            groups.update(inherited_groups)
            digests.update(inherited_digests)
            selection["merged"].update(inherited)
        selection["merged"] = verify_merge_history(api, args.before, selection["merged"], digests)
    else:
        selection["merged"] = {}

    if args.event == "workflow_dispatch":
        selection = {"selected": list(digests), "carried": {}, "merged": {}}

    if not eligible_device_evidence(
        jobs, env.get("DEVICE_EXPECTED", ""), env.get("DEVICE_EXECUTED", ""), env.get("DEVICE_SKIPPED") == "true",
    ):
        digests = {name: digest for name, digest in digests.items() if not name.startswith("device/")}

    windows_report = ""
    try:
        decoded_report = unpack_windows(env.get("WINDOWS_EVIDENCE", ""))
        if isinstance(decoded_report, str):
            windows_report = decoded_report
    except ValueError:
        pass
    report = target_evidence(",".join((
        env.get("BAZEL_EVIDENCE", ""), env.get("RELEASE_EVIDENCE", ""),
        env.get("DEVICE_EVIDENCE", ""), windows_report,
    )))
    standing = evidence(api.statuses(args.sha), digests) if digests else {}
    return records(groups, jobs, digests, selection, standing, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_arguments(parser)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--selection", type=decode_selection, required=True)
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
    try:
        api = Gitea(args.api_url, args.repository, token)
        expected = verus_groups(f"verus/{proof.package}" for proof in discover(Path.cwd()).values())
        actual = {name: group for name, group in args.groups.items() if name.startswith("verus/")}
        if any(expected.get(name) != group for name, group in actual.items()):
            raise ValueError("Attestation proof groups disagree with workspace discovery")
        jobs = run_jobs(api, args.run_id, args.sha)
        for name, state, description in prepare_records(api, args, jobs, os.environ):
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
