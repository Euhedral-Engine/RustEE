"""Analyze and select Bazel targets inside the Windows execution VM."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from catalog import inventory
from digest import Bazel, compute, emit

IMAGE = re.compile(r"sha256:[0-9a-f]{64}")
DIGEST = re.compile(r"[0-9a-f]{16}")
SHA = re.compile(r"[0-9a-f]{40}")
HISTORY_LIMIT = 24 * 1024


def carried_targets(digests, raw_history):
    """Select the closest trusted pass that has no intervening revocation."""
    if len(raw_history.encode("utf-8")) > HISTORY_LIMIT:
        return {}
    try:
        history = json.loads(raw_history)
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
    selection = {"selected": sorted(digests.keys() - carried.keys()), "carried": carried}
    if len(json.dumps(selection, separators=(",", ":")).encode("utf-8")) > HISTORY_LIMIT:
        return {"selected": sorted(digests), "carried": {}}
    return selection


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
        digests = compute(workspace, bazel, reusable, f"windows-vm@{image}")
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"Running all Windows targets after {type(error).__name__}: {error}", file=sys.stderr)
        return
    selection = plan(digests, os.environ.get("WINDOWS_HISTORY") or "{}", os.environ.get("GITHUB_EVENT_NAME"))
    packed_selection = json.dumps(selection, separators=(",", ":"))
    packed_digests = json.dumps(digests, separators=(",", ":"))
    if max(len(packed_selection.encode("utf-8")), len(packed_digests.encode("utf-8"))) > HISTORY_LIMIT:
        print("Windows evidence exceeds the transport limit. Running all Windows targets.", file=sys.stderr)
        return
    emit("digests", digests)
    emit("selection", selection)
    if selection["carried"]:
        with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as stream:
            stream.write(f"BAZEL_SELECTION={packed_selection}\n")


if __name__ == "__main__":
    main()
