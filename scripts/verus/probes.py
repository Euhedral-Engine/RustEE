#!/usr/bin/env python3
"""Runs each probe case alone through Verus and checks its outcome against its first line.

There are two suites: euhedral-weak-memory's, which tries to break the layer and the closable count compiled from its
own files, and euhedral-data-structures', whose cases are verified callers of the count in another crate. The second
runs with `--no-cheating`, so a case that verifies used no assumption or external body of its own.

A case's first line is `// expect: verified` or `// expect: error <text>`, where <text> is the whole first error line
Verus or rustc reports, and the error must point into the case itself. The job fails when any outcome differs, so a must-fail case cannot pass for another reason.
Cases sit in folders under each suite's `cases/`, by the module or topic they probe, and are named by their path from
there without `.rs` (`atomics/closable_count/plain_leave_FAIL`). A suite with no case fails: a moved folder must not
pass by checking nothing.
Usage: probes.py [case ...]   (a path as above or a file name without `.rs`; no names: every case). Needs `cargo verus`
on PATH.
"""

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
# Each suite: its crate and the `cargo verus` arguments it runs with.
SUITES = [
    (ROOT / "euhedral-weak-memory" / "probes", ["verify", "--locked", "--features", "verus"]),
    (ROOT / "euhedral-data-structures" / "probes", ["focus", "--locked", "--", "--no-cheating"]),
]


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


def name(probes, case):
    """The case's path from its suite's `cases/`, without `.rs`."""
    return case.relative_to(probes / "cases").with_suffix("").as_posix()


def run(probes, args, case):
    source = case.read_text()
    want, text = expectation(source)
    (probes / "src" / "case.rs").write_text(source)
    done = subprocess.run(["cargo", "verus", *args], cwd=probes, capture_output=True, text=True, check=False)
    got, line = outcome(done.stdout + done.stderr)
    ok = got == want and (want == "verified" or text == line)
    print(f"{'ok  ' if ok else 'FAIL'} {name(probes, case)}: wanted {want} {text}; got {got} {line}".rstrip())
    return ok


def main(names):
    results = []
    found = set()
    for probes, args in SUITES:
        cases = sorted((probes / "cases").rglob("*.rs"))
        if not cases:
            print(f"FAIL {probes.relative_to(ROOT).as_posix()}/cases: no case found")
            results.append(False)
        cases = [c for c in cases if not names or c.stem in names or name(probes, c) in names]
        found.update(c.stem for c in cases)
        found.update(name(probes, c) for c in cases)
        try:
            results += [run(probes, args, c) for c in cases]
        finally:
            (probes / "src" / "case.rs").unlink(missing_ok=True)
    missing = set(names) - found
    for wanted in sorted(missing):
        print(f"FAIL {wanted}: no such case")
    return 0 if all(results) and not missing else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
