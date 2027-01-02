#!/usr/bin/env python3
"""Validate the digest inventory and open the trusted selection path."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from selection_wire import MAX_SELECTION_BYTES, TRUSTED_PICK_PATHS, encode as encode_selection

# The PR picker receives its inventory module from the trusted revision.
if Path(__file__).resolve().parent.name == "ci":
    sys.path.append(str(Path(__file__).resolve().parents[1] / "verus"))
from inventory import discover, matrix as proof_matrix


GROUPS = {
    "linux-tests": ("Linux Bazel checks", "Run Bazel tests"),
    "linux-clippy": ("Linux Bazel checks", "Run Clippy with Bazel"),
    "linux-audio": ("Linux Bazel checks", "Bazel audio decoder tests (gitea)"),
    "release-core": ("Release stress and replay tests", "Run release stress tests (euhedral-core)"),
    "release-graph": ("Release stress and replay tests", "Run release stress tests (euhedral-graph)"),
    "release-gpu": ("Release stress and replay tests", "Run euhedral-gpu release replay tests"),
    "device": ("GPU device tests", "Run GPU device tests (gitea)"),
}
DIGEST = re.compile(r"[0-9a-f]{16}")
MAX_OUTPUT_BYTES = MAX_SELECTION_BYTES
RELEASE_KEYS = {
    "release-core/euhedral-core:unit_test",
    "release-graph/euhedral-graph:unit_test",
    "release-gpu/euhedral-gpu:unit_test",
}


def git(*args):
    return subprocess.run(
        ["/usr/bin/git", *args], check=True, capture_output=True, text=True,
    ).stdout.strip()


def catalog_names(value):
    if isinstance(value, dict):
        catalog = []
        for step, targets in value.items():
            if not re.fullmatch(r"[a-z0-9-]+", step) or not isinstance(targets, list):
                raise ValueError("Invalid configured target catalog")
            for target in targets:
                if not isinstance(target, str) or not target:
                    raise ValueError("Invalid configured target name")
                catalog.append(f"{step}/{target}")
        return catalog
    if isinstance(value, list):
        return value
    raise ValueError("Invalid configured target catalog")


def verified_inputs(env):
    event = env["EVENT"]
    if event not in {"push", "pull_request", "workflow_dispatch"} or env.get("DIGEST_RESULT") != "success":
        return None
    base = "refs/remotes/origin/" + env["DEFAULT_BRANCH"]
    base_sha = git("rev-parse", "--verify", f"{base}^{{commit}}")
    if event == "pull_request":
        for path in TRUSTED_PICK_PATHS:
            if git("rev-parse", "--verify", f"{base_sha}:{path}") != git("rev-parse", "--verify", f"HEAD:{path}"):
                return None
    digests = json.loads(env["DIGESTS"])
    catalog = catalog_names(json.loads(env["CATALOG"]))
    if not isinstance(digests, dict):
        return None
    if any(not isinstance(key, str) or "\n" in key for key in catalog):
        return None
    if not set(digests) <= set(catalog):
        return None
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in digests.values()):
        return None
    try:
        device_digests = json.loads(env.get("DEVICE_DIGESTS") or "{}")
    except ValueError:
        device_digests = {}
    digests = {key: value for key, value in digests.items() if not key.startswith(("device/", "windows-"))}
    if isinstance(device_digests, dict):
        digests.update({
            key: value for key, value in device_digests.items()
            if key.startswith("device/") and key in catalog and isinstance(value, str) and DIGEST.fullmatch(value)
        })
    return base_sha, set(catalog), digests


def packed(value):
    return json.dumps(value, separators=(",", ":"))


def compact_groups(groups):
    buckets = {}
    for key, group in groups.items():
        keys, _ = buckets.setdefault(packed(group), ([], group))
        keys.append(key)
    return list(buckets.values())


def bounded_selection(selection, digests):
    """Keep statuses only for keyed work and honor the receipt's transport limit."""
    result = {"selected": list(digests), "carried": {}, "merged": {}}
    bytes_left = MAX_OUTPUT_BYTES - len(f"selection={packed(result)}\n".encode("utf-8")) - 1
    reused = set()
    for source in ("carried", "merged"):
        # Keep complete resource-intensive groups ahead of individual Linux tests and lint targets.
        ordered = sorted(selection[source], key=lambda key: (key.startswith("linux-"), key))
        for key in ordered:
            if key in reused or key not in digests:
                continue
            ancestor = selection[source][key]
            cost = 1 + len(packed(ancestor).encode("utf-8"))
            if cost > bytes_left:
                continue
            result[source][key] = ancestor
            bytes_left -= cost
            reused.add(key)
    result["selected"] = [key for key in result["selected"] if key not in reused]
    return result


def miri_groups(trusted, catalog):
    sys.path.insert(0, str(trusted))
    from run_miri_shard import test_arguments
    from select_checks import load_shards, miri_matrix

    shards = load_shards(Path("scripts/ci/miri-shards.json").read_text(encoding="utf-8"))
    groups = {}
    for row in miri_matrix([(shard, "current definition") for shard in shards])["include"]:
        target = test_arguments(row, shards)[0]
        key = "miri/" + target.rsplit(":", 1)[1]
        if key in catalog:
            groups[key] = {"job": f'Miri ({row["name"]})', "step": "Run the Miri shard"}
    return groups


def verus_groups(catalog):
    verify = "Verify release proofs"
    audit = "Audit release VIR"
    groups = {}
    for key in sorted(name for name in catalog if name.startswith("verus/")):
        crate = key.removeprefix("verus/")
        groups[key] = {"job": f"verus ({crate})", "step": verify, "required_steps": [verify, audit]}
    return groups


def remaining_verus_rows(matrix, carried):
    rows = matrix["include"]
    return [row for row in rows if f'verus/{row["crate"]}' not in carried]


def remaining_work(selection, miri_matrix, miri_target, verus_matrix=None):
    carried = selection["carried"].keys() | selection["merged"].keys()
    miri = []
    for row in (miri_matrix or {"include": []})["include"]:
        arguments = miri_target(row)
        key = "miri/" + arguments[0].rsplit(":", 1)[1]
        if len(arguments) != 1 or key not in carried:
            miri.append(row)
    schedule = {"release_run": not RELEASE_KEYS <= carried}
    if miri_matrix is not None:
        schedule["miri_run"] = bool(miri)
    if miri:
        schedule["miri_matrix"] = {"include": miri}
    if verus_matrix is not None:
        verus = remaining_verus_rows(verus_matrix, carried)
        schedule["verus_run"] = bool(verus)
        if verus:
            schedule["verus_matrix"] = {"include": verus}
    return schedule


def choose(env):
    inputs = verified_inputs(env)
    if inputs is None:
        return {}
    base_sha, catalog, digests = inputs
    verus_matrix = proof_matrix(discover(Path.cwd()))
    expected_proofs = {f'verus/{row["crate"]}' for row in verus_matrix["include"]}
    if expected_proofs != set(verus_groups(catalog)) or json.loads(env.get("VERUS_MATRIX", "")) != verus_matrix:
        raise ValueError("Verus matrix and digest catalog disagree with workspace discovery")
    groups = {
        key: dict(zip(("job", "step"), GROUPS[key.split("/", 1)[0]]))
        for key in sorted(catalog) if key.split("/", 1)[0] in GROUPS
    }
    revision = base_sha if env["EVENT"] == "pull_request" else "HEAD"
    with TemporaryDirectory() as directory:
        trusted = Path(directory)
        for script in ("pick.py", "merge_push.py", "select_checks.py", "run_miri_shard.py", "run_selected.py", "windows_wire.py", "selection_wire.py"):
            (trusted / script).write_text(git("show", f"{revision}:scripts/ci/{script}") + "\n", encoding="utf-8")
        groups.update(miri_groups(trusted, catalog))
        groups.update(verus_groups(catalog))
        keys = list(groups)
        encoded_groups = compact_groups(groups)
        digests = {key: digests[key] for key in keys if key in digests}
        picker = subprocess.run(
            [
                sys.executable, "-E", str(trusted / "pick.py"), "--event", env["EVENT"],
                "--sha", git("rev-parse", "HEAD"), "--base-sha", base_sha,
                "--before", env.get("BEFORE", ""), "--digests", packed(digests), "--keys", packed(keys),
                "--groups", packed(encoded_groups), "--api-url", env["API_URL"], "--repository", env["REPOSITORY"],
                "--windows-keys", packed(sorted(key for key in catalog if key.startswith(("windows-tests/", "windows-clippy/")))),
            ], check=True, capture_output=True, text=True,
        )
        result = json.loads(picker.stdout)
        selection = result["selection"]
        selection["selected"] = [name for name in selection["selected"] if name in digests]
        encoded_selection = encode_selection(selection)
        if len(f"selection={packed(encoded_selection)}\n".encode()) > MAX_OUTPUT_BYTES:
            selection = bounded_selection(selection, digests)
            encoded_selection = encode_selection(selection)
        from run_miri_shard import test_arguments
        from select_checks import load_shards

        shards = load_shards(Path("scripts/ci/miri-shards.json").read_text(encoding="utf-8"))
        matrix = json.loads(env["MIRI_MATRIX"]) if env.get("MIRI_MATRIX") else None
        schedule = remaining_work(selection, matrix, lambda row: test_arguments(row, shards), verus_matrix)
    device_keys = {key for key in groups if key.startswith("device/")}
    carried = selection["carried"].keys() | selection["merged"].keys()
    schedule["device_run"] = not device_keys or not device_keys <= carried
    return {
        "digests": digests, "selection": encoded_selection, "groups": encoded_groups,
        "windows_history": result["windows_history"], **schedule,
    }


def main():
    try:
        result = choose(os.environ)
    except (KeyError, ValueError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Running all Bazel targets after {type(error).__name__}", file=sys.stderr)
        result = {}
    lines = [
        f"{name}={value if name == 'windows_history' else packed(value)}\n" for name, value in result.items()
    ]
    if any(len(line.encode("utf-8")) > MAX_OUTPUT_BYTES for line in lines):
        print("Picker output is too large; running all targets", file=sys.stderr)
        return
    with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf-8") as output:
        output.writelines(lines)


if __name__ == "__main__":
    main()
