#!/usr/bin/env python3
"""Run one Bazel test from a row emitted by the default branch's selector."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys

SHARDS_FILE = Path(__file__).with_name("miri-shards.json")
BASE_DEFINITION_TAG = " (base definition)"


def test_arguments(row, shards):
    """Use the configured target when its definition matches; otherwise replay the base row."""
    seed_range = row["seed_range"]
    if not re.fullmatch(r"(0|[1-9][0-9]*)\.\.(0|[1-9][0-9]*)", seed_range):
        raise ValueError(f"invalid Miri seed range: {seed_range!r}")
    lo, hi = map(int, seed_range.split(".."))
    if not 1 <= hi - lo <= 8 or row["seeds"] != hi - lo:
        raise ValueError(f"invalid Miri seed count: {row['seeds']!r} for {seed_range}")
    if row["miriflags"] != f"-Zmiri-many-seeds={seed_range} -Zmiri-ignore-leaks":
        raise ValueError(f"invalid Miri flags: {row['miriflags']!r}")
    name = row["name"].removesuffix(f" (seeds {seed_range})")
    commands = row["commands"]
    shard = next((s for s in shards if s["name"] == name), None)
    if name.endswith(BASE_DEFINITION_TAG) or shard is None or commands != "\n".join(shard["commands"]):
        paired = name.endswith(BASE_DEFINITION_TAG) and any(
            s["name"] == name.removesuffix(BASE_DEFINITION_TAG) for s in shards
        )
        payload = json.dumps([commands, seed_range, not paired], separators=(",", ":"))
        return ["@miri//:historical", f"--test_arg={payload}"]

    label = re.sub(r"[^a-z0-9]+", "_", name.lower(), flags=re.ASCII).strip("_")
    if not label:
        raise ValueError(f"invalid Miri shard name: {name!r}")
    return [f"@miri//:{label}_seeds_{lo}_{hi}"]


def gitea_bazel_options(row):
    memory = row.get("bazel_mem", "4096M")
    if not re.fullmatch(r"[1-9][0-9]*M", memory):
        raise ValueError(f"invalid Bazel memory lease: {memory!r}")
    memory_mib = int(memory[:-1])
    # Forge reserves 30% of the container lease for the Bazel server and runner.
    return [f"--local_resources=memory={memory_mib * 7 // 10}", "--test_timeout=360"]


def main():
    row = json.loads(os.environ["MIRI_ROW"])
    shards = json.loads(SHARDS_FILE.read_text(encoding="utf-8"))
    from run_selected import carried_keys

    targets = test_arguments(row, shards)
    key = "miri/" + targets[0].rsplit(":", 1)[1]
    if sys.argv[1:] == ["--check-carried"]:
        skip = len(targets) == 1 and key in carried_keys(os.environ.get("BAZEL_SELECTION"))
        with Path(os.environ["GITHUB_OUTPUT"]).open("a", encoding="utf-8") as output:
            output.write(f"skip={str(skip).lower()}\n")
        return 0
    args = ["bazel", "test", "--config=ci", "--test_tag_filters=miri"]
    if os.environ.get("MIRI_BAZEL_CI") == "true":
        args.extend(gitea_bazel_options(row))
    if disk_cache := os.environ.get("MIRI_DISK_CACHE"):
        args.append(f"--disk_cache={Path(disk_cache).expanduser()}")
    return subprocess.call(args + targets)


if __name__ == "__main__":
    sys.exit(main())
