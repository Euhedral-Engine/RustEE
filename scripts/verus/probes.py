#!/usr/bin/env python3
"""Runs each probe case of euhedral-weak-memory alone through Verus and checks its outcome against its first line.

A case's first line is `// expect: verified` or `// expect: error <text>`, where <text> is the whole first error line
Verus or rustc reports, and the error must point into the case itself. The job fails when any outcome differs, so a must-fail case cannot pass for another reason.
Usage: probes.py [case-name ...]   (no names: every case). Needs `cargo verus` on PATH.
"""

import pathlib
import re
import subprocess
import sys

PROBES = pathlib.Path(__file__).resolve().parents[2] / "euhedral-weak-memory" / "probes"
SLOT = PROBES / "src" / "case.rs"


def expectation(source):
    """('verified', '') or ('error', text) from the case's first line."""
    first = source.splitlines()[0] if source else ""
    found = re.fullmatch(r"// expect: (verified|error(?: (.+))?)", first.strip())
    if not found:
        raise SystemExit(f"first line is not an `// expect:` line: {first!r}")
    if found.group(1) == "verified":
        return "verified", ""
    if not found.group(2):
        raise SystemExit("an `// expect: error` line needs the text of the first error")
    return "error", found.group(2)


def outcome(output):
    """('verified', '') or ('error', the first error line) of one run's output."""
    lines = output.splitlines()
    for at, line in enumerate(lines):
        if line.startswith("error") and not line.startswith(("error: could not compile", "error: aborting")):
            place = next((l for l in lines[at + 1:at + 4] if l.lstrip().startswith("-->")), "")
            return "error", line if "src/case.rs" in place else f"{line} (not in the case: {place.strip()})"
    if re.search(r"verification results:: \d+ verified, 0 errors", output):
        return "verified", ""
    return "error", "no verification result in the output"


def run(case):
    source = case.read_text()
    want, text = expectation(source)
    SLOT.write_text(source)
    done = subprocess.run(
        ["cargo", "verus", "verify", "--locked", "--features", "verus"],
        cwd=PROBES, capture_output=True, text=True, check=False,
    )
    got, line = outcome(done.stdout + done.stderr)
    ok = got == want and (want == "verified" or text == line)
    print(f"{'ok  ' if ok else 'FAIL'} {case.stem}: wanted {want} {text}; got {got} {line}".rstrip())
    return ok


def main(names):
    cases = [PROBES / "cases" / f"{n}.rs" for n in names] or sorted((PROBES / "cases").glob("*.rs"))
    try:
        results = [run(c) for c in cases]
    finally:
        SLOT.unlink(missing_ok=True)
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
