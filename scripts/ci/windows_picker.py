"""Analyze and select Bazel targets inside the Windows execution VM."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile

sys.path.insert(0, str(Path(__file__).resolve().parent))

from catalog import inventory
from digest import Bazel, compute
from windows_wire import pack, unpack

IMAGE = re.compile(r"sha256:[0-9a-f]{64}")
DIGEST = re.compile(r"[0-9a-f]{16}")
SHA = re.compile(r"[0-9a-f]{40}")


def carried_targets(digests, raw_history):
    """Select the closest trusted pass that has no intervening revocation."""
    try:
        history = unpack(raw_history)
        carried = {}
        for key, digest in digests.items():
            records = history.get(key, [])
            if not isinstance(records, list):
                return {}
            for record in records:
                if not isinstance(record, list) or len(record) != 3:
                    return {}
                previous, state, ancestor = record
                if (not isinstance(previous, str) or (previous and not DIGEST.fullmatch(previous))
                        or state not in ("success", "failure", "error")
                        or not isinstance(ancestor, str) or not SHA.fullmatch(ancestor)):
                    return {}
                if not previous and state == "success":
                    return {}
                if previous == digest or not previous:
                    if state == "success":
                        carried[key] = ancestor
                    break
        return carried
    except (AttributeError, ValueError):
        return {}


def plan(digests, raw_history, event):
    carried = carried_targets(digests, raw_history) if event in {"push", "pull_request"} else {}
    return {"selected": sorted(digests.keys() - carried.keys()), "carried": carried}


def emit_selection(digests, selection, env):
    # Compute both frames before publishing a decision workers could act on.
    packed_digests = pack(digests)
    try:
        packed_selection = pack(selection)
    except ValueError:
        selection = {"selected": sorted(digests), "carried": {}}
        packed_selection = pack(selection)
    with Path(env["GITHUB_OUTPUT"]).open("a", encoding="ascii", newline="\n") as output:
        output.write(f"digests={packed_digests}\nselection={packed_selection}\n")
    if selection["carried"]:
        with NamedTemporaryFile(mode="w", encoding="ascii", dir=env["RUNNER_TEMP"], delete=False) as local:
            json.dump(selection, local, separators=(",", ":"))
        with Path(env["GITHUB_ENV"]).open("a", encoding="utf-8") as stream:
            stream.write(f"BAZEL_SELECTION_FILE={local.name}\n")


def main():
    image = os.environ.get("FORGE_WINDOWS_IMAGE", "")
    if os.name != "nt" or not IMAGE.fullmatch(image):
        return
    workspace = Path.cwd()
    bazel = Bazel(workspace)
    try:
        rows = inventory(workspace, bazel.query, windows_only=True)
        # CUDA and IoRing can vary with the VM's live runtime independently of the base image.
        reusable = {key: row for key, row in rows.items() if row["step"] in {"windows-tests", "windows-clippy"}}
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
            digests = compute(workspace, bazel, reusable, f"windows-vm@{image}", source_pool=pool)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"Running all Windows targets after {type(error).__name__}: {error}", file=sys.stderr)
        return
    selection = plan(digests, os.environ.get("WINDOWS_HISTORY") or "{}", os.environ.get("GITHUB_EVENT_NAME"))
    try:
        emit_selection(digests, selection, os.environ)
    except ValueError:
        print("Windows evidence exceeds the transport limit. Running all Windows targets.", file=sys.stderr)


if __name__ == "__main__":
    main()
