"""Run one Miri shard with the pinned Bazel inputs."""

import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys


def command_arguments(command):
    words = shlex.split(command)
    if words[:3] != ["cargo", "miri", "test"] or "--" not in words:
        raise ValueError(f"Invalid Miri test command: {command}")

    separator = words.index("--")
    selection = iter(words[3:separator])
    for option in selection:
        if option == "--lib":
            continue
        if option not in {"-p", "--test", "--features"} or not re.fullmatch(
            r"[a-zA-Z0-9_][a-zA-Z0-9_,-]*", next(selection, "")
        ):
            raise ValueError(f"Invalid Cargo selection: {command}")

    filters = iter(words[separator + 1:])
    for token in filters:
        if token == "--exact":
            continue
        if token == "--skip":
            token = next(filters, "")
        if not re.fullmatch(r"[a-zA-Z0-9_:]+", token):
            raise ValueError(f"Invalid test filter: {command}")
    return words[3:separator], words[separator + 1:]


def shard_arguments(shard_file, shard, seed_range, extra):
    if not shard:
        if len(extra) != 1:
            raise ValueError("Historical shards require one JSON argument with commands, seed range, and validation mode")
        payload = json.loads(extra[0])
        if not isinstance(payload, list) or len(payload) != 3:
            raise ValueError("Historical shard arguments must be a three-element array")
        commands, seed_range, validate_names = payload
        if not isinstance(commands, str) or not isinstance(seed_range, str) or type(validate_names) is not bool:
            raise ValueError("Historical shards require two strings and a boolean validation mode")
        return commands.splitlines(), seed_range, validate_names

    if extra:
        raise ValueError("Named shards take no test arguments")
    shards = json.loads(shard_file.read_text())
    return next(entry["commands"] for entry in shards if entry["name"] == shard), seed_range, True


def main(argv):
    workspace, cargo, rustc, miri, sysroot, vendor = map(Path, argv[:6])
    shard, seed_range, *extra = argv[6:]
    rules_directory = Path(__file__).parent
    commands, seed_range, validate_names = shard_arguments(rules_directory / "miri-shards.json", shard, seed_range, extra)
    if not commands or not re.fullmatch(r"[0-9]+\.\.[0-9]+", seed_range):
        raise ValueError("Miri requires shard commands and a seed range")
    start, end = map(int, seed_range.split(".."))
    if not 1 <= end - start <= 8:
        raise ValueError("Miri seed range must contain between one and eight seeds")
    selections = [(command, *command_arguments(command)) for command in commands]

    sys.path.insert(0, str(rules_directory))
    from miri_build import name_problems

    scratch = Path(os.environ["TEST_TMPDIR"])
    cargo_home = scratch / "cargo"
    cargo_home.mkdir()
    (cargo_home / "config.toml").write_text(
        '[source.crates-io]\nreplace-with = "bazel-vendor"\n'
        '[source.bazel-vendor]\ndirectory = ' + json.dumps(str(vendor.parent)) + "\n"
    )
    env = {
        "PATH": f"{cargo.parent}:/usr/bin:/bin",
        "HOME": str(scratch),
        "TMPDIR": str(scratch),
        "CARGO_HOME": str(cargo_home),
        "CARGO_TARGET_DIR": str(scratch / "target"),
        "CARGO_NET_OFFLINE": "true",
        "CARGO": str(cargo),
        "RUSTC": str(rustc),
        "MIRI": str(miri),
        "MIRI_SYSROOT": str(sysroot),
    }
    cargo_test = [str(cargo), "miri", "test", "--locked", "--offline"]
    listed = {}
    if validate_names:
        for command, selection, _ in selections:
            key = tuple(selection)
            if key not in listed:
                output = subprocess.check_output(
                    cargo_test + selection + ["--", "--list", "--format", "terse"],
                    cwd=workspace, env=env, text=True,
                )
                listed[key] = {line[:-6] for line in output.splitlines() if line.endswith(": test")}
            problems = name_problems(command, listed[key])
            if problems:
                raise ValueError("\n".join(problems))

    env["MIRIFLAGS"] = f"-Zmiri-many-seeds={seed_range} -Zmiri-ignore-leaks"
    for _, selection, filters in selections:
        subprocess.run(cargo_test + selection + ["--"] + filters, cwd=workspace, env=env, check=True)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, StopIteration) as error:
        sys.exit(f"Invalid Miri shard: {error}")
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
