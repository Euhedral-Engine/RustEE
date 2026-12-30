#!/usr/bin/env python3
"""Run a normal Bazel invocation after dropping individually carried targets."""

from collections.abc import Callable
import json
import os
import re
import subprocess
import sys

LABEL = re.compile(r"//[a-zA-Z0-9._+/-]*:[a-zA-Z0-9._+/@=-]+")
ANCESTOR = re.compile(r"[0-9a-f]{40}")
TEST_RULES = r'kind(".*_test rule", {pattern}) except attr(tags, "(\[|, )(manual|gpu|exclusive)(,|\])", {pattern})'
BUILD_RULES = r'kind(".* rule", {pattern}) except attr(tags, "(\[|, )manual(,|\])", {pattern})'


def carried_keys(selection):
    try:
        result = json.loads(selection)
        carried = result["carried"]
        selected = result["selected"]
        merged = result.get("merged", {})
        if not isinstance(carried, dict) or not isinstance(selected, list) or not isinstance(merged, dict):
            return frozenset()
        if set(merged) & set(carried):
            return frozenset()
        carried = carried | merged
        if any(not isinstance(value, str) or not ANCESTOR.fullmatch(value) for value in carried.values()):
            return frozenset()
        if any(not isinstance(key, str) or key in carried for key in selected):
            return frozenset()
        return frozenset(carried)
    except (KeyError, TypeError, ValueError):
        return frozenset()


def targets_to_run(
    step: str, kind: str, targets: list[str], carried: frozenset[str],
    discover: Callable[[str], list[str]],
):
    prefix = step + "/"
    if not any(key.startswith(prefix) for key in carried):
        return targets
    selected = []
    for target in targets:
        if LABEL.fullmatch(target) and not target.endswith(":all"):
            candidates = [target]
        else:
            expression = TEST_RULES if kind == "test" else BUILD_RULES
            try:
                candidates = discover(expression.format(pattern=target))
            except subprocess.CalledProcessError:
                return targets
            if not candidates or any(not LABEL.fullmatch(label) for label in candidates):
                return targets
        selected.extend(label for label in candidates if prefix + label[2:] not in carried)
    return list(dict.fromkeys(selected))


def discover(expression):
    result = subprocess.run(["bazel", "query", expression], check=True, capture_output=True, text=True)
    return result.stdout.splitlines()


def main():
    step, kind, *arguments = sys.argv[1:]
    separator = arguments.index("--")
    targets = arguments[:separator]
    flags = arguments[separator + 1:]
    carried = carried_keys(os.environ.get("BAZEL_SELECTION"))
    selected = targets_to_run(step, kind, targets, carried, discover)
    if not selected:
        print(f"Reused passes for all {step} targets")
        return 0
    if selected != targets and any(not LABEL.fullmatch(target) or target.endswith(":all") for target in targets):
        flags = [*flags, "--skip_incompatible_explicit_targets"]
    return subprocess.call(["bazel", kind, *selected, *flags])


if __name__ == "__main__":
    sys.exit(main())
