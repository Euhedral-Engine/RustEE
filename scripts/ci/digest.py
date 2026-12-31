#!/usr/bin/env python3
"""Emit logical CI target digests from configured Bazel actions."""

import argparse
from collections import defaultdict
import csv
import json
import os
from pathlib import Path
import re
import shlex
import stat
import subprocess
import sys
from time import perf_counter

from action_graph import ActionGraph, MissingAction, SourceInputs, file_key, label
from catalog import TESTS, WINDOWS, inventory
from proof_digest import proof_digests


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

    def for_proofs(self, package):
        startup = []
        for option in self._startup:
            if option.startswith("--output_base="):
                startup.append(option + "-verus")
            else:
                startup.append(option)
        if not any(option.startswith("--output_base=") for option in startup):
            startup.append(f"--output_base={package / '.bazel-output'}")
        return Bazel(package, startup)

    def shutdown(self):
        self._run("shutdown")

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
    visible = os.environ.get("CUDA_VISIBLE_DEVICES", "").split(",")
    uuid = r"GPU-[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}"
    if len(set(visible)) != len(visible) or not all(re.fullmatch(uuid, value) for value in visible):
        raise ValueError("CUDA_VISIBLE_DEVICES must name an unambiguous GPU UUID set")
    result = subprocess.run(
        ["nvidia-smi", "--query-gpu=uuid,name,driver_version", "--format=csv,noheader"],
        stdout=subprocess.PIPE, text=True, check=True, timeout=15,
    )
    devices = {}
    for row in csv.reader(result.stdout.splitlines(), strict=True):
        if len(row) != 3:
            raise ValueError("invalid nvidia-smi GPU row")
        identifier, model, driver = (field.strip() for field in row)
        if (not re.fullmatch(uuid, identifier) or identifier in devices
                or not model or model.casefold().strip("[]") in {"n/a", "unknown", "not supported", "not available"}
                or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)+", driver)):
            raise ValueError("invalid nvidia-smi GPU identity")
        devices[identifier] = (model, driver)
    if not set(visible) <= devices.keys():
        raise ValueError("nvidia-smi cannot identify every visible GPU")
    return [devices[identifier] for identifier in visible]


def option_values(options):
    """Normalize separate option values before comparing effective settings."""
    index = 0
    while index < len(options):
        option = options[index]
        index += 1
        if option.startswith("--") and "=" not in option and index < len(options):
            value = options[index]
            if not value.startswith("--") or option == "--test_arg":
                option += "=" + value
                index += 1
        yield option


def test_settings(workspace, flags):
    """Read the test behavior that can be absent from configured action records."""
    commands = ("common", "build", "test")
    sections = defaultdict(list)
    for line in (workspace / ".bazelrc").read_text().splitlines():
        tokens = shlex.split(line, comments=True)
        if tokens:
            sections[tokens[0]].extend(option_values(tokens[1:]))

    selected = []
    active = set()

    def expand(options):
        for option in options:
            if option.startswith("--config="):
                config = option.partition("=")[2]
                if config in active:
                    raise ValueError(f"cyclic Bazel config {config}")
                active.add(config)
                expand(option for command in commands for option in sections[f"{command}:{config}"])
                active.remove(config)
            elif option.startswith(("--test_", "--run_under=", "--runs_per_test=", "--flaky_test_attempts=")):
                if not option.startswith(("--test_output=", "--test_summary=", "--test_timeout=")):
                    selected.append(option)

    expand(option for command in commands for option in sections[command])
    platform = "windows" if WINDOWS in flags else "linux"
    if "--enable_platform_specific_config" in sections["common"]:
        expand((f"--config={platform}",))
    expand(option_values(flags))
    return tuple(selected)


def validate_targets(bazel, rows, settings):
    tests = set(bazel.query(TESTS))
    miri_roots = {target for row in rows.values() if row["step"] == "miri" for target in row["targets"]}
    miri_labels = {}
    if miri_roots:
        expression = "set(" + " ".join(sorted(miri_roots)) + ")"
        miri_tag = rf"attr(tags, '(\[|, )miri(,|\])', {expression})"
        matches = bazel.query(f"kind('.*_test rule', {expression}) intersect {miri_tag}")
        miri_labels = {target.rsplit(":", 1)[1]: target for target in matches}

    tags = {"manual"}
    for options in settings.values():
        tags.update(option.lstrip("+-") for option in test_tags(options))
    tagged = {}
    for tag in sorted(tags):
        if not re.fullmatch(r"[A-Za-z0-9_./-]+", tag):
            raise ValueError(f"unsupported Bazel test tag filter {tag!r}")
        pattern = re.escape(tag)
        tagged[tag] = set(bazel.query(rf"attr(tags, '(\[|, ){pattern}(,|\])', //...)"))

    resolved = {}
    for name, row in rows.items():
        targets = row["targets"]
        if row["step"] == "miri":
            targets = [miri_labels.get(target.rsplit(":", 1)[1]) for target in targets]
            if None in targets:
                raise ValueError(f"{name}: configured Miri allowlist target is missing or is not a test")
        elif row["kind"] == "test":
            filters = test_tags(settings[tuple(row["flags"])])
            required = [tag.lstrip("+") for tag in filters if not tag.startswith("-")]
            excluded = ["manual", *(tag[1:] for tag in filters if tag.startswith("-"))]
            for target in targets:
                if (target not in tests or any(target in tagged[tag] for tag in excluded)
                        or (required and not any(target in tagged[tag] for tag in required))):
                    raise ValueError(f"{name}: {target} must be a non-manual test matching {filters}")
        resolved[name] = targets
    return resolved


def test_tags(options):
    value = next((option.partition("=")[2] for option in reversed(options)
                  if option.startswith("--test_tag_filters=")), "")
    return [tag for tag in value.split(",") if tag]


def metadata(workspace, row, image, hardware, settings=()):
    result = {
        "schema": 2,
        "image": image,
        "hardware": hardware,
        "kind": row["kind"],
        "targets": tuple(row["targets"]),
        "flags": tuple(row["flags"]),
        "test_settings": settings,
        "miri": row.get("miri_row"),
        "inputs": {path: file_key(workspace / path) for path in row.get("inputs", ())},
        "harness": {
            path: file_key(workspace / path)
            for path in (*row.get("harness", ()), ".bazelversion")
        },
    }
    if executables := row.get("executable_inputs"):
        result["executable_inputs"] = {path: stat.S_IMODE((workspace / path).stat().st_mode) & 0o111
                                       for path in executables}
    return result


def compute(workspace, bazel, rows, image, device_identity=None, *, source_pool=None):
    if not re.search(r"@sha256:[0-9a-f]{64}$", image):
        raise ValueError("GATE_IMAGE must identify the pinned Bazel runner image")
    settings = {
        flags: test_settings(workspace, flags)
        for flags in {tuple(row["flags"]) for row in rows.values() if row["kind"] == "test"}
    }
    ordinary = {name: row for name, row in rows.items() if row["step"] != "verus"}
    proofs = {}
    for name, row in rows.items():
        if row["step"] != "verus":
            continue
        try:
            proofs[name] = (row["targets"], metadata(workspace, row, image, None))
        except OSError as error:
            print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
    digests = {}
    if proofs:
        try:
            digests.update(proof_digests(workspace, bazel, proofs))
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
            print(f"Verus digests unavailable: {error}", file=sys.stderr)
    if not ordinary:
        return digests
    resolved = validate_targets(bazel, ordinary, settings)
    sources = SourceInputs(workspace, bazel.output_base(), source_pool)
    groups = defaultdict(dict)
    hardware = device_identity
    # Ordinary Linux Bazel has no GPU, and Windows actions need the Windows execution host.
    if not hardware and os.environ.get("CI_DIGEST_DEVICE") == "1":
        try:
            hardware = gpu_identity()
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            print(f"Device digests unavailable: {error}", file=sys.stderr)
    for name, row in ordinary.items():
        flags = tuple(row["flags"])
        if WINDOWS in flags and os.name != "nt":
            continue
        if row["step"] == "device" and not hardware:
            continue
        groups[flags][name] = row

    for flags, group in groups.items():
        valid = {}
        roots = {}
        for name, row in group.items():
            try:
                identity = hardware if row["step"] == "device" else None
                valid[name] = metadata(workspace, row, image, identity, settings.get(flags, ()))
                roots[name] = resolved[name]
            except (OSError, ValueError, KeyError) as error:
                print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
        targets = {target for labels in roots.values() for target in labels}
        if not targets:
            continue
        windows_wildcards = all(row["step"] in ("windows-clippy", "windows-tests") for row in group.values())
        analysis_flags = (*flags, "--skip_incompatible_explicit_targets") if windows_wildcards else flags
        if source_pool is not None:
            graph_start = perf_counter()
        try:
            graph = bazel.graph(analysis_flags, targets)
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
            if WINDOWS in flags:
                print(f"Windows action graph unavailable for {flags}: {error}", file=sys.stderr)
                continue
            raise ValueError(f"Bazel action graph unavailable for {flags}: {error}") from error
        if source_pool is not None:
            digest_start = perf_counter()
            read_start = sources.read_seconds
        for name, extra in valid.items():
            row = group[name]
            expected = "TestRunner" if row["kind"] == "test" else "Clippy"
            try:
                digests[name] = graph.digest(roots[name], sources, extra, expected)
            except MissingAction as error:
                if expected == "TestRunner" and not windows_wildcards:
                    raise ValueError(f"{name}: {error}") from error
                print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
            except (OSError, ValueError, KeyError) as error:
                print(f"Digest unavailable for {name}: {error}", file=sys.stderr)
        graph.clear_cache()
        if source_pool is not None:
            print(f"Windows picker for {len(targets)} targets: graph {digest_start - graph_start:.2f}s, "
                  f"digests {perf_counter() - digest_start:.2f}s "
                  f"(including {sources.read_seconds - read_start:.2f}s reading sources)", file=sys.stderr)
    return digests


def compact_catalog(keys):
    by_step = defaultdict(list)
    for key in sorted(keys):
        step, _, target = key.partition("/")
        by_step[step].append(target)
    return dict(by_step)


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
    emit("catalog", compact_catalog(rows))
    if args.only:
        rows = {name: rows[name] for name in args.only}
    try:
        digests = compute(workspace, bazel, rows, os.environ.get("GATE_IMAGE", ""))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f"digest: {error}\n")
    emit("digests", digests)


if __name__ == "__main__":
    main()
