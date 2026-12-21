#!/usr/bin/env python3
"""Fails unless the output of `cargo verus verify` shows Verus verified each required crate.

(See docs/verus/trust-checks.md.)

Cargo prints a `Checking <crate> v<version>` line when it starts a crate, and Verus prints `verification results:: N
verified, M errors` once it has verified it. A run that only compiled the crates (Verus's driver variables lost on
the way to `rust_verify`) exits 0 and prints no such line, so the exit status alone proves nothing. This fails when a
required crate has no results line, has errors or verified nothing, or when the output holds more results lines than
crates. It also rejects Verus diagnostics about automatic trigger selection.

Usage: check_verified.py <output file> <crate>...
"""

import re
import sys

CRATE = re.compile(r"^\s*(?:Checking|Compiling|Verifying)\s+(\S+)\s+v\d")
RESULT = re.compile(r"^verification results::\s*(\d+) verified,\s*(\d+) errors?\s*$")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
AUTOMATIC_TRIGGER = re.compile(
    r"^[ \t]*(?:note|warning): +(?:automatically chose triggers for this expression"
    r"|Verus printed one or more automatically chosen quantifier triggers)\b",
    re.MULTILINE,
)


def results(text, required):
    """The (verified, errors) of each required crate, and the number of results lines in the text.

    Cargo builds in parallel, so a crate's results line can come after the lines of crates that started later. Verus
    verifies in dependency order, so the n-th results line goes to the n-th required crate that cargo started."""
    started = []
    lines = []
    for line in ANSI.sub("", text).splitlines():
        crate = CRATE.match(line)
        if crate:
            if crate.group(1) in required and crate.group(1) not in started:
                started.append(crate.group(1))
            continue
        result = RESULT.match(line.strip())
        if result:
            lines.append((int(result.group(1)), int(result.group(2))))
    return dict(zip(started, lines)), len(lines)


def problems(text, required):
    found, count = results(text, required)
    out = []
    if AUTOMATIC_TRIGGER.search(ANSI.sub("", text)):
        out.append("Verus reported automatic quantifier trigger selection")
    if count != len(required):
        names = ", ".join(required)
        out.append(f"{count} verification results lines, {len(required)} expected (one per crate: {names})")
    for crate in required:
        if crate not in found:
            out.append(f"{crate}: no verification results line, so Verus did not verify it")
            continue
        verified, errors = found[crate]
        if errors != 0:
            out.append(f"{crate}: {errors} errors")
        if verified == 0:
            out.append(f"{crate}: verified nothing")
    return out


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    with open(argv[1], encoding="utf-8", errors="replace") as f:
        text = f.read()
    out = problems(text, argv[2:])
    for line in out:
        print(f"check_verified: {line}", file=sys.stderr)
    if not out:
        found, _ = results(text, argv[2:])
        print("check_verified: " + ", ".join(f"{crate} {found[crate]}" for crate in argv[2:]))
    return 1 if out else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
