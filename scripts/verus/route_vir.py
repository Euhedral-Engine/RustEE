#!/usr/bin/python3 -I
"""Route the release roots' VIR logs when cargo-verus invokes Cargo check."""

import os
import pathlib
import re
import sys

ROOTS = ("euhedral-weak-memory", "euhedral-data-structures")
PREFIX = " __VERUS_DRIVER_ARGS_FOR_"
SEPARATOR = "__VERUS_DRIVER_ARGS_SEP__"


def route(env, output, roots):
    if not output.is_absolute() or SEPARATOR in str(output):
        raise ValueError(f"invalid VIR output directory {str(output)!r}")

    routed = {}
    for package in roots:
        prefix = f"{PREFIX}{package}-"
        keys = [key for key in env if key.startswith(prefix)]
        if len(keys) != 1 or keys[0] == prefix:
            raise ValueError(f"{package}: expected a single Verus argument key, got {keys!r}")
        key = keys[0]
        flags = env[key].split(SEPARATOR)
        imports = flags[1:-2]
        if (flags[:1] != [""] or flags[-2:] != ["--log", "vir"] or len(imports) % 2
                or any(marker != "--VIA-CARGO" or not re.fullmatch(r"import-dep-if-present=[A-Za-z0-9_]+", argument)
                       for marker, argument in zip(imports[::2], imports[1::2]))):
            raise ValueError(f"{package}: unexpected Verus arguments {flags!r}")
        directory = output / package.replace("-", "_")
        routed[key] = SEPARATOR.join([*flags, "--log-dir", str(directory)])

    output.mkdir()
    env.update(routed)


def main(args):
    cargo = os.environ["REAL_CARGO"]
    if args[:1] == ["check"]:
        roots = (os.environ["VIR_PACKAGE"],) if "VIR_PACKAGE" in os.environ else ROOTS
        route(os.environ, pathlib.Path(os.environ["VIR_OUTPUT"]), roots)
    os.environ["CARGO"] = cargo
    os.execv(cargo, [cargo, *args])


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (KeyError, ValueError, OSError) as error:
        sys.exit(f"FAIL: routing Verus logs: {error}")
