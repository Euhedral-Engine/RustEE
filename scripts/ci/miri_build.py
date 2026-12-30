#!/usr/bin/env python3
"""The commands that build what the Miri shards run, each once.

A shard command is `cargo miri test <selection> [-- <test filters>]`. Its build depends on the selection only (the
packages, features and test targets), so shards that select the same build share one `cargo miri test --no-run
<selection>`. The `miri-build` job runs these commands once and hands its target directory, Miri sysroot, and Cargo
registry to every shard, which then only runs tests offline.

Usage:
  miri_build.py --matrix JSON    the commands of the matrix `affected.py` published (`{"include": [{"commands": ...}]}`)
  miri_build.py --all            the commands of every shard in miri-shards.json (the cache-warming job)
  miri_build.py --check-names --matrix JSON
                                 runs each command's selection with `-- --list` (after the build) and fails if a name
                                 the command gives (`--exact` names, `--skip` names, filters) matches no test
Prints one command per line.
"""

import argparse
import json
import os
import re
import shlex
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PREFIX = ["cargo", "miri", "test"]
BASE_DEFINITION_TAG = " (base definition)"
SEEDS_SUFFIX_RE = re.compile(r" \(seeds \d+\.\.\d+\)$")


def strip_seeds_suffix(name):
    """Removes a trailing ` (seeds lo..hi)` suffix appended by `affected.py`."""
    return SEEDS_SUFFIX_RE.sub("", name)


def is_base_definition_entry(entry, non_base_names):
    """True only for genuine base-definition entries synthesized by `affected.py`."""
    stripped = strip_seeds_suffix(entry.get("name", ""))
    if not stripped.endswith(BASE_DEFINITION_TAG):
        return False
    base_name = stripped[: -len(BASE_DEFINITION_TAG)]
    return (
        bool(base_name)
        and BASE_DEFINITION_TAG not in base_name
        and base_name in non_base_names
    )


def matrix_commands(matrix, skip_base_definitions=False):
    """Commands from an `affected.py` matrix, optionally skipping base-definition shards."""
    entries = matrix["include"]
    if skip_base_definitions:
        non_base_names = {
            strip_seeds_suffix(entry.get("name", ""))
            for entry in entries
            if BASE_DEFINITION_TAG not in strip_seeds_suffix(entry.get("name", ""))
        }
        entries = [
            entry for entry in entries if not is_base_definition_entry(entry, non_base_names)
        ]
    return [c for entry in entries for c in entry["commands"].split("\n")]


def reserved_name_problems(shards):
    """Rejects any shard in `miri-shards.json` whose name contains the reserved base-definition tag."""
    return [
        f"shard name {shard.get('name')!r} may not contain reserved tag {BASE_DEFINITION_TAG!r}"
        for shard in shards
        if isinstance(shard.get("name"), str) and BASE_DEFINITION_TAG in shard["name"]
    ]


def build_command(command):
    """`cargo miri test --no-run <selection>` for a shard command."""
    words = shlex.split(command)
    if words[:3] != PREFIX:
        raise ValueError(f"not a `cargo miri test` command: {command}")
    selection = words[3:]
    if "--" in selection:
        selection = selection[: selection.index("--")]
    return shlex.join(PREFIX + ["--no-run"] + selection)


def build_commands(commands):
    """The build commands of `commands`, in order, without repeats."""
    seen = []
    for command in commands:
        built = build_command(command)
        if built not in seen:
            seen.append(built)
    return seen


def list_command(command):
    """`cargo miri test <selection> -- --list`: the tests the selection has."""
    words = shlex.split(command)
    if words[:3] != PREFIX:
        raise ValueError(f"not a `cargo miri test` command: {command}")
    selection = words[3:]
    if "--" in selection:
        selection = selection[: selection.index("--")]
    return PREFIX + selection + ["--", "--list", "--format", "terse"]


def listed_tests(command):
    """The names of the tests `command`'s selection lists (every test binary of the selection)."""
    env = {k: v for k, v in os.environ.items() if k != "MIRIFLAGS"}
    # The pinned toolchain, whatever a hook of the job's shell has set (a stable one has no Miri).
    with open(os.path.join(HERE, "miri-toolchain")) as f:
        env["RUSTUP_TOOLCHAIN"] = f.read().strip()
    done = subprocess.run(list_command(command), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if done.returncode:
        raise SystemExit(f"listing the tests of `{shlex.join(list_command(command))}` failed "
                         f"(RUSTUP_TOOLCHAIN={env.get('RUSTUP_TOOLCHAIN')}):\n{done.stderr[-2000:]}")
    out = done.stdout
    return {line[: -len(": test")] for line in out.splitlines() if line.endswith(": test")}


def name_problems(command, tests):
    """What in `command`'s test arguments matches nothing in `tests` (a stale name): a list of messages.

    With `--exact` a name must be a test; without it a filter, and a `--skip`, must be a part of some test's name.
    """
    words = shlex.split(command)
    args = words[words.index("--") + 1:] if "--" in words else []
    exact = "--exact" in args
    names, skipped, i = [], [], 0
    while i < len(args):
        if args[i] == "--skip":
            skipped.append(args[i + 1])
            i += 2
            continue
        if not args[i].startswith("-"):
            names.append(args[i])
        i += 1
    matches = (lambda n: n in tests) if exact else (lambda n: any(n in t for t in tests))
    problems = [
        f"{kind} {name!r} matches no test in: {command}"
        for kind, group in (("name", names), ("--skip", skipped))
        for name in group
        if not matches(name)
    ]

    if not problems and not any(
        (not names or any(name == test if exact else name in test for name in names))
        and not any(name == test if exact else name in test for name in skipped)
        for test in tests
    ):
        problems.append(f"test selection is empty after applying filters: {command}")
    return problems


def check_names(commands, lister=listed_tests):
    """Every message `name_problems` has for `commands`; a selection is listed once."""
    listed, problems = {}, []
    for command in commands:
        key = build_command(command)
        if key not in listed:
            listed[key] = lister(command)
        problems += name_problems(command, listed[key])
    return problems


def shard_targets(shards):
    from affected import seed_ranges

    lines = ["# Generated by scripts/ci/miri_build.py --print-targets.", "", "SHARD_TARGETS = ["]
    names = set()
    for shard in shards:
        stem = re.sub(r"[^a-z0-9]+", "_", shard["name"].lower()).strip("_")
        for lo, hi in seed_ranges(shard["seeds"]):
            name = f"{stem}_seeds_{lo}_{hi}"
            if name in names:
                raise ValueError(f"duplicate Miri target: {name}")
            names.add(name)
            fields = (name, shard["name"], f"{lo}..{hi}")
            lines.append("    (" + ", ".join(map(json.dumps, fields)) + "),")
    return "\n".join(lines + ["]", ""])


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--matrix")
    group.add_argument("--all", action="store_true")
    group.add_argument("--print-targets", action="store_true")
    ap.add_argument("--check-names", action="store_true")
    ap.add_argument("--miri-shards", default=os.path.join(HERE, "miri-shards.json"))
    args = ap.parse_args(argv)
    if args.print_targets:
        with open(args.miri_shards) as f:
            print(shard_targets(json.load(f)), end="")
        return 0
    if args.all:
        with open(args.miri_shards) as f:
            commands = [c for shard in json.load(f) for c in shard["commands"]]
    else:
        commands = matrix_commands(json.loads(args.matrix), skip_base_definitions=args.check_names)
    if args.check_names:
        with open(args.miri_shards) as f:
            reserved_errors = reserved_name_problems(json.load(f))
        if reserved_errors:
            print("\n".join(reserved_errors))
            return 1
        problems = check_names(commands)
        print("\n".join(problems))
        return 1 if problems else 0
    print("\n".join(build_commands(commands)))


if __name__ == "__main__":
    sys.exit(main())
