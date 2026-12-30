#!/usr/bin/env python3
"""Select the non-digest gate and retain historical Miri definitions."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tomllib

SHARDS_FILE = "scripts/ci/miri-shards.json"

BASE_DEFINITION_TAG = " (base definition)"


def shard_problems(shards):
    """What is wrong with the shard list: a shard needs a unique name, a crate, `seeds` (a positive whole number) and
    commands that are `cargo miri test` runs (the toolchain is the job's)."""
    problems, names = [], set()
    for s in shards:
        name = s.get("name")
        if not name or name in names:
            problems.append(f"shard name missing or repeated: {name!r}")
        if isinstance(name, str) and BASE_DEFINITION_TAG in name:
            problems.append(f"{name!r}: shard name may not contain reserved tag {BASE_DEFINITION_TAG!r}")
        names.add(name)
        if not s.get("crate"):
            problems.append(f"{name}: no crate")
        seeds = s.get("seeds")
        if type(seeds) is not int or seeds < 1:
            problems.append(f"{name}: seeds must be a positive whole number, not {seeds!r}")
        if "mem" in s and not (isinstance(s["mem"], str) and s["mem"][:-1].isdigit() and s["mem"][-1] in "MG"):
            problems.append(f"{name}: mem is a size such as 2G, not {s['mem']!r}")
        if "canary" in s and s["canary"] is not True:
            problems.append(f"{name}: canary is true or absent")
        commands = s.get("commands")
        if not commands or not all(c.startswith("cargo miri test ") for c in commands):
            problems.append(f"{name}: commands must be `cargo miri test ...` runs")
    if sum(1 for s in shards if s.get("canary")) > 1:
        problems.append("more than one canary shard")
    return problems


# Miri runs the seeds of one job on one thread each (RAYON_NUM_THREADS does not limit it), so a job's seeds are the
# cores it uses: a shard with more seeds than this is split into jobs that each take a part of the range.
SEEDS_PER_JOB = 8
# The memory a Miri job asks for when its shard does not say (`"mem"`): the peak of a job measured at 0.5 GB and of
# eight seeds at 1 GB, with a margin.
MIRI_MEM = "2G"
# The minimum covers cold sysroot setup and the Bazel server.
MIRI_BAZEL_MIN_MEM_MIB = 4096
# Leaks are ignored: the lock-free sources park frames on purpose. (Running the tests one at a time made no difference
# to the time: Miri interleaves a process's threads on one core either way.)
MIRIFLAGS = "-Zmiri-ignore-leaks"


def seed_ranges(seeds):
    """`[(from, to)]`: `seeds` seeds in as few jobs of at most SEEDS_PER_JOB as are needed, of equal size."""
    jobs = -(-seeds // SEEDS_PER_JOB)
    size = -(-seeds // jobs)
    return [(lo, min(lo + size, seeds)) for lo in range(0, seeds, size)]


def miri_memory_mib(size):
    return int(size[:-1]) * (1024 if size.endswith("G") else 1)


def miri_matrix(selection):
    """The matrix for the Miri jobs: one entry per selected (shard, why) and seed range."""
    include = []
    for s, why in selection:
        ranges = seed_ranges(s["seeds"])
        memory = s.get("mem", MIRI_MEM)
        bazel_memory = max(MIRI_BAZEL_MIN_MEM_MIB, miri_memory_mib(memory))
        for lo, hi in ranges:
            include.append({
                "name": s["name"] if len(ranges) == 1 else f"{s['name']} (seeds {lo}..{hi})",
                "seeds": hi - lo,
                "seed_range": f"{lo}..{hi}",
                "miriflags": f"-Zmiri-many-seeds={lo}..{hi} {MIRIFLAGS}",
                "cpu": hi - lo,
                "mem": memory,
                "bazel_mem": f"{bazel_memory}M",
                "commands": "\n".join(s["commands"]),
                "reason": why,
            })
    return {"include": include}



def load_shards(text):
    shards = json.loads(text)
    problems = shard_problems(shards)
    if problems:
        raise ValueError("; ".join(problems))
    return shards


def gate_outputs(root, base):
    members = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))["workspace"]["members"]
    names = sorted(members)
    if not names or any(not re.fullmatch(r"[a-z][a-z0-9-]*", name) for name in names):
        raise ValueError(f"invalid workspace members: {members!r}")
    current = load_shards((root / SHARDS_FILE).read_text(encoding="utf-8"))
    selection = [(shard, "current definition") for shard in current]
    if base:
        old_text = subprocess.run(
            ["/usr/bin/git", "show", f"{base}:{SHARDS_FILE}"],
            cwd=root, check=True, capture_output=True, text=True,
        ).stdout
        by_name = {shard["name"]: shard for shard in current}
        for shard in load_shards(old_text):
            name = shard["name"]
            if by_name.get(name) != shard:
                retained = dict(shard, name=name + BASE_DEFINITION_TAG) if name in by_name else shard
                selection.append((retained, "base definition changed or was removed"))

    outputs = {name.replace("-", "_"): "true" for name in names}
    matrix = miri_matrix(selection)
    outputs.update({
        "any": "true",
        "everything": "true",
        "args": "--workspace",
        "crates": " ".join(names),
        "lint_any": "false",
        "lint_packages": "",
        "lint_crates": "",
        "miri": str(bool(matrix["include"])).lower(),
        "miri_matrix": json.dumps(matrix, separators=(",", ":")),
    })
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base")
    parser.add_argument("--github-output", type=Path, required=True)
    args = parser.parse_args()
    outputs = gate_outputs(Path.cwd(), args.base)
    with args.github_output.open("a", encoding="utf-8") as output:
        for name, value in outputs.items():
            output.write(f"{name}={value}\n")


if __name__ == "__main__":
    main()
