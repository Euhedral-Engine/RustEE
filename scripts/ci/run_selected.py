#!/usr/bin/env python3
"""Run a normal Bazel invocation after dropping individually carried targets."""

from collections.abc import Callable
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from selection_wire import decode as decode_selection, decode_value as decode_selection_value
from windows_wire import MAX_JSON_BYTES, PREFIX as WINDOWS_WIRE_PREFIX, unpack as unpack_windows

LABEL = re.compile(r"//[a-zA-Z0-9._+/-]*:[a-zA-Z0-9._+/@=-]+")
TEST_RULES = r'kind(".*_test rule", {pattern}) except attr(tags, "(\[|, )(manual|gpu|exclusive)(,|\])", {pattern})'
DEVICE_RULES = r'kind(".*_test rule", {pattern}) intersect attr(tags, "(\[|, )gpu(,|\])", {pattern}) except attr(tags, "(\[|, )manual(,|\])", {pattern})'
BUILD_RULES = r'kind(".* rule", {pattern}) except attr(tags, "(\[|, )manual(,|\])", {pattern})'


def carried_keys(selection):
    try:
        if isinstance(selection, dict):
            result = decode_selection_value(selection)
        elif selection.startswith(WINDOWS_WIRE_PREFIX):
            result = decode_selection_value(unpack_windows(selection))
        else:
            result = decode_selection(selection)
        return frozenset(result["carried"] | result["merged"])
    except (AttributeError, KeyError, TypeError, ValueError):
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
            expression = DEVICE_RULES if step == "device" else TEST_RULES if kind == "test" else BUILD_RULES
            try:
                candidates = discover(expression.format(pattern=target))
            except subprocess.CalledProcessError:
                return targets
            if not candidates or any(not LABEL.fullmatch(label) for label in candidates):
                return targets
        selected.extend(label for label in candidates if prefix + label[2:] not in carried)
    return list(dict.fromkeys(selected))


def discover(expression, startup=()):
    result = subprocess.run(["bazel", *startup, "query", expression], check=True, capture_output=True, text=True)
    return result.stdout.splitlines()


def target_results(events, step, kind):
    """Only completed Bazel targets can provide evidence for this invocation."""
    results = {}
    for line in events:
        event = json.loads(line)
        event_id = event.get("id", {})
        if kind == "test":
            target = event_id.get("testSummary", {}).get("label", "")
            status = event.get("testSummary", {}).get("overallStatus")
            result = {
                "PASSED": "success", "FAILED": "failure", "TIMEOUT": "failure",
                "FAILED_TO_BUILD": "failure",
            }.get(status)
        else:
            completed = event_id.get("targetCompleted", {})
            if not completed.get("aspect", "").endswith("%rust_clippy_aspect"):
                continue
            target = completed.get("label", "")
            summary = event.get("completed")
            result = None if not isinstance(summary, dict) else "success" if summary.get("success") is True else "failure"
        if not LABEL.fullmatch(target) or not result:
            continue
        key = step + "/" + target[2:]
        if key in results and results[key] != result:
            results[key] = "failure"
        else:
            results[key] = result
    return results


def run(step, kind, selected, flags, startup=()):
    command = ["bazel", *startup, kind, *selected, *flags]
    output = os.environ.get("BAZEL_RESULTS")
    if not output:
        return subprocess.call(command)
    with TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        path = Path(directory) / "events.json"
        result = subprocess.call([*command, f"--build_event_json_file={path}"])
        try:
            with path.open(encoding="utf-8") as events:
                report = target_results(events, step, kind)
            with Path(output).open("a", encoding="utf-8", newline="\n") as file:
                for key, status in sorted(report.items()):
                    file.write(f"{key} {status}\n")
        except (OSError, ValueError, TypeError, AttributeError) as error:
            print(f"Bazel target evidence unavailable ({type(error).__name__})", file=sys.stderr)
        return result


def selection_input(step):
    if step.startswith("windows-") and (path := os.environ.get("BAZEL_SELECTION_FILE")):
        try:
            with Path(path).open(encoding="ascii") as stream:
                payload = stream.read(MAX_JSON_BYTES + 1)
            if len(payload) <= MAX_JSON_BYTES:
                return json.loads(payload)
            return None
        except (OSError, ValueError, RecursionError):
            return None
    return os.environ.get("BAZEL_SELECTION")


def main():
    arguments = sys.argv[1:]
    startup = [arguments.pop(0)] if arguments[0].startswith("--output_base=") else []
    step, kind, *arguments = arguments
    separator = arguments.index("--")
    targets = arguments[:separator]
    flags = arguments[separator + 1:]
    carried = carried_keys(selection_input(step))
    selected = targets_to_run(step, kind, targets, carried, lambda expression: discover(expression, startup))
    if not selected:
        print(f"Reused passes for all {step} targets")
        return 0
    if selected != targets and any(not LABEL.fullmatch(target) or target.endswith(":all") for target in targets):
        flags = [*flags, "--skip_incompatible_explicit_targets"]
    return run(step, kind, selected, flags, startup)


if __name__ == "__main__":
    sys.exit(main())
