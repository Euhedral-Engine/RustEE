#!/usr/bin/env python3
"""Emit logical CI target digests from configured Bazel actions."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

from action_graph import ActionGraph, SourceInputs, file_key, label
from catalog import GPU, MANUAL, TESTS, WINDOWS, inventory


class Bazel:
    def __init__(self, workspace, startup=()):
        self._workspace = workspace
        self._startup = startup

    def _run(self, command, *arguments):
        result = subprocess.run(
            ["bazel", *self._startup, command, *arguments],
            cwd=self._workspace, stdout=subprocess.PIPE, text=True, check=True, timeout=600,
        )
        return result.stdout

    def query(self, expression):
        return [label(target) for target in self._run("query", "--consistent_labels", "--output=label", expression).splitlines()]

    def output_base(self):
        return Path(self._run("info", "output_base").strip())

    def graph(self, flags, targets):
        expression = f"deps(set({' '.join(sorted(targets))}))"
        return ActionGraph(json.loads(self._run(
            "aquery", *flags, "--include_aspects", "--include_param_files", "--output=jsonproto", expression,
        )))


def gpu_identity():
    result = subprocess.run(
        ["nvidia-smi", "--query-gpu=name,driver_version", "--format=csv,noheader"],
        stdout=subprocess.PIPE, text=True, check=True, timeout=15,
    )
    devices = sorted(line.strip() for line in result.stdout.splitlines() if line.strip())
    if not devices:
        raise ValueError("no GPU identity available")
    return devices


def metadata(workspace, row, image, hardware):
    return {
        "schema": 1,
        "image": image,
        "hardware": hardware,
        "kind": row["kind"],
        "targets": tuple(row["targets"]),
        "flags": tuple(row["flags"]),
        "miri": row.get("miri_row"),
        "inputs": {path: file_key(workspace / path) for path in row.get("inputs", ())},
        "harness": {
            path: file_key(workspace / path)
            for path in (*row.get("harness", ()), ".bazelversion", ".bazelrc")
        },
    }


def compute(workspace, bazel, rows, image):
    if not re.search(r"@sha256:[0-9a-f]{64}$", image):
        raise ValueError("GATE_IMAGE must identify the pinned Bazel runner image")
    sources = SourceInputs(workspace, bazel.output_base())
    groups = defaultdict(dict)
    digests = {}
    hardware = None
    # Ordinary Linux Bazel has no GPU, and Windows actions need the Windows execution host.
    if os.environ.get("CI_DIGEST_DEVICE") == "1":
        try:
            hardware = gpu_identity()
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            print(f"Device digests unavailable: {error}", file=sys.stderr)
    for name, row in rows.items():
        flags = tuple(row["flags"])
        if WINDOWS in flags and os.name != "nt":
            continue
        if row["step"] == "device" and not hardware:
            continue
        groups[flags][name] = row

    miri_roots = {row["targets"][0] for row in rows.values() if row["step"] == "miri"}
    miri_labels = {}
    if miri_roots:
        try:
            expression = "set(" + " ".join(sorted(miri_roots)) + ")"
            matches = bazel.query(f"kind('.*_test rule', {expression})")
            miri_labels = {target.rsplit(":", 1)[1]: target for target in matches}
        except (OSError, subprocess.SubprocessError) as error:
            print(f"Miri digests unavailable: {error}", file=sys.stderr)

    test_targets = set(bazel.query(TESTS)) | set(miri_labels.values())
    manual = set(bazel.query(MANUAL))
    gpu = set(bazel.query(GPU))
    for flags, group in groups.items():
        valid = {}
        roots = {}
        for name, row in group.items():
            try:
                targets = row["targets"]
                if row["step"] == "miri":
                    targets = [miri_labels[target.rsplit(":", 1)[1]] for target in targets]
                for target in targets:
                    if row["kind"] == "test" and (
                        target not in test_targets
                        or (target in manual and row["step"] != "miri")
                        or (row["step"] == "device" and target not in gpu)
                    ):
                        raise ValueError(f"unexpected test target {target}")
                identity = hardware if row["step"] == "device" else None
                valid[name] = metadata(workspace, row, image, identity)
                roots[name] = targets
            except (OSError, ValueError, KeyError) as error:
                print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
        targets = {target for labels in roots.values() for target in labels}
        if not targets:
            continue
        try:
            graph = bazel.graph(flags, targets)
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
            print(f"Bazel action graph unavailable for {flags}: {error}", file=sys.stderr)
            continue
        for name, extra in valid.items():
            row = group[name]
            expected = "TestRunner" if row["kind"] == "test" else "Clippy"
            try:
                digests[name] = graph.digest(roots[name], sources, extra, expected)
            except (OSError, ValueError, KeyError) as error:
                print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
        graph.clear_cache()
    return digests


def emit(name, value):
    payload = json.dumps(value, sort_keys=True, separators=(",", ":"))
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a", encoding="utf-8") as stream:
            stream.write(f"{name}={payload}\n")
    elif name == "digests":
        print(payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-base", type=Path)
    parser.add_argument("--only", action="append", help="Limit diagnostics to the named logical target")
    args = parser.parse_args()
    flags = shlex.split(os.environ.get("BAZEL_STARTUP_FLAGS", ""))
    if args.output_base:
        flags.append(f"--output_base={args.output_base.resolve()}")
    workspace = Path.cwd()
    bazel = Bazel(workspace, flags)
    rows = inventory(workspace, bazel.query)
    emit("catalog", sorted(rows))
    if args.only:
        rows = {name: rows[name] for name in args.only}
    emit("digests", compute(workspace, bazel, rows, os.environ.get("GATE_IMAGE", "")))


if __name__ == "__main__":
    main()
