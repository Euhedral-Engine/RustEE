"""Bazel target inventory and CI execution parameters."""

import json
from pathlib import Path
import tomllib

from action_graph import label
from run_miri_shard import test_arguments
from proof_digest import proof_inventory

WINDOWS = "--platforms=@euhedral_build//platforms:windows_x86_64"
TESTS = "kind('.*_test rule', //...)"
MANUAL = r"attr(tags, '(\[|, )manual(,|\])', //...)"
GPU = r"attr(tags, '(\[|, )gpu(,|\])', //...)"
EXCLUSIVE = r"attr(tags, '(\[|, )exclusive(,|\])', //...)"
NORMAL_TESTS = f"{TESTS} except {MANUAL} except {GPU} except {EXCLUSIVE}"
TARGET_WRAPPER = "scripts/ci/run_selected.py"
AUDIO_LIBS = (
    "/ci-dependencies/audio/lib/libfdk-aac.so.2",
    "/ci-dependencies/audio/lib/libopus.so.0",
)
JOBS = {
    "linux-tests": "bazel", "linux-clippy": "bazel", "linux-audio": "bazel",
    "windows-tests": "windows-bazel", "windows-clippy": "windows-bazel",
    "windows-ioring": "windows-bazel", "windows-cuda": "windows-bazel",
    "release-core": "bazel-release", "release-graph": "bazel-release", "release-gpu": "bazel-release",
    "device": "device-bazel", "miri": "miri",
}


def key(step, target):
    if step == "miri":
        return f"miri/{target.rsplit(':', 1)[1]}"
    return f"{step}/{label(target).removeprefix('//')}"


def inventory(workspace, query, *, windows_only=False):
    rows = {}

    def add(step, target, *flags, kind="test", **details):
        if windows_only and not step.startswith("windows-"):
            return
        if windows_only:
            runner = "windows_clippy.sh" if step == "windows-clippy" else "run_windows_selected.sh"
            details["harness"] = (
                TARGET_WRAPPER, "scripts/ci/windows_picker.py", "scripts/ci/analyze_windows.sh", f"scripts/ci/{runner}",
            )
        elif step.startswith(("linux-", "release-")):
            details["harness"] = (TARGET_WRAPPER,)
        elif step == "device":
            details["harness"] = (TARGET_WRAPPER, "scripts/ci/native_identity.py", ".gitea/workflows/ci.yml")
        rows[key(step, target)] = {
            "job": JOBS[step], "step": step, "kind": kind,
            "targets": [target], "flags": ["--config=ci", *flags], **details,
        }

    for target in query(NORMAL_TESTS):
        add("linux-tests", target)
        add("windows-tests", target, WINDOWS)

    members = tomllib.loads((workspace / "Cargo.toml").read_text())["workspace"]["members"]
    members_query = "set(" + " ".join(f"//{member}:all" for member in members) + ")"
    lint_targets = {}
    for target in query(f"kind('.* rule', {members_query}) except {MANUAL}"):
        package = target.split(":", 1)[0].removeprefix("//")
        lint_targets.setdefault(package, []).append(target)
    for member in members:
        clippy_file = f"{member}/clippy.toml"
        lint_config = f"//{member}:clippy.toml" if (workspace / clippy_file).is_file() else "//:clippy.toml"
        lint_flag = f"--@rules_rust//rust/settings:clippy.toml={lint_config}"
        for target in lint_targets.get(member, ()):
            add("linux-clippy", target, "--config=clippy", lint_flag, kind="build")
            add("windows-clippy", target, "--config=clippy", WINDOWS, lint_flag, kind="build")

    add("linux-audio", "//euhedral-media:audio_decoders_test", "--config=audio", inputs=AUDIO_LIBS)
    add("release-core", "//euhedral-core:unit_test", "--config=release",
        "--test_arg=flow_control::vertex", "--test_arg=generics::", "--test_arg=ingest::",
        "--test_arg=flow_control::hot_source", "--test_arg=utils::stop_watch",
        "--test_arg=flow_control::edge", "--test_arg=control_plane::cache",
        "--test_arg=flow_control::views")
    add("release-graph", "//euhedral-graph:unit_test", "--config=release", "--test_arg=sequencer")
    add("release-gpu", "//euhedral-gpu:unit_test", "--config=release",
        "--test_arg=graph_cache::shared::replay_tests::a_hit_replayed_as_recorded")
    add("windows-ioring", "//euhedral-io:unit_test", WINDOWS, "--test_output=all",
        "--test_arg=win::live::the_machines_ring_is_reported", "--test_arg=--exact", "--test_arg=--nocapture")
    for crate, args in (("memory", ("--test_arg=loader::tests",)),
                        ("gpu", ("--test_arg=cuda::",)), ("media", ())):
        add("windows-cuda", f"//euhedral-{crate}:unit_cuda_test", WINDOWS, "--test_tag_filters=gpu", *args)

    if windows_only:
        return rows

    device = "set(//euhedral-memory/... //euhedral-gpu/... //euhedral-media/...)"
    for target in query(f"({TESTS} intersect {GPU} intersect {device}) except {MANUAL}"):
        add("device", target, "--config=gpu", "--local_test_jobs=1")

    shards = json.loads((workspace / "scripts/ci/miri-shards.json").read_text())
    for shard in shards:
        seeds = shard["seeds"]
        jobs = (seeds + 7) // 8
        size = (seeds + jobs - 1) // jobs
        for lo in range(0, seeds, size):
            hi = min(seeds, lo + size)
            seed_range = f"{lo}..{hi}"
            row = {
                "name": f"{shard['name']} (seeds {seed_range})",
                "commands": "\n".join(shard["commands"]),
                "seeds": hi - lo,
                "seed_range": seed_range,
                "miriflags": f"-Zmiri-many-seeds={seed_range} -Zmiri-ignore-leaks",
            }
            [target] = test_arguments(row, shards)
            add("miri", target, "--test_tag_filters=miri", miri_row=row,
                harness=("scripts/ci/run_miri_shard.py", TARGET_WRAPPER))
    return rows | proof_inventory(workspace)


if __name__ == "__main__":
    from digest import Bazel

    print(json.dumps(inventory(Path.cwd(), Bazel(Path.cwd()).query), separators=(",", ":")))
