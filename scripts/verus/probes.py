#!/usr/bin/env python3
"""Runs each probe case alone through Verus and checks its outcome against its first line.

There are two suites: euhedral-weak-memory's, which tries to break the layer, and euhedral-data-structures', whose
cases are verified callers of the closable count in another crate. Both run with `--no-cheating` on the probe crate
alone, so a case that verifies used no assumption or external body of its own. The one exception is a case that
defines a machine with `tokenized_state_machine!`, which emits external bodies for its tokens: it runs without
`--no-cheating`, and may spell no trusted step itself (no `assume`, `admit`, `external` or `verifier::` attribute). A suite whose manifest tells cargo-verus
anything but `verify = true` is refused: `trusted_crates` or a workspace table could skip checks the cases rely on.

A case's first line is `// expect: verified` or `// expect: error <text>`, where <text> is the whole first error line
Verus or rustc reports, and the error must point into the case itself. The job fails when any outcome differs, so a
must-fail case cannot pass for another reason.
Cases sit in folders under each suite's `cases/` that mirror the module they probe, and are named by their path from
there without `.rs` (`atomics/closable_count/plain_leave_FAIL`). A suite with no case fails: a moved folder must not
pass by checking nothing.
Usage: probes.py [case ...]   (a path as above or a file name without `.rs`; no names: every case). Needs `cargo verus`
on PATH.
"""

import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
# Each suite: its crate and the `cargo verus` arguments it runs with.
SUITES = [
    (ROOT / "euhedral-weak-memory" / "probes", ["focus", "--locked", "--features", "verus", "--", "--no-cheating"]),
    (ROOT / "euhedral-data-structures" / "probes", ["focus", "--locked", "--", "--no-cheating"]),
]


def verus_tables(manifest):
    """Every cargo-verus table of a Cargo manifest's text, by scope: the package's and the workspace's."""
    data = tomllib.loads(manifest)
    tables = {}
    for scope in ("package", "workspace"):
        table = data.get(scope, {}).get("metadata", {}).get("verus")
        if table is not None:
            tables[scope] = table
    return tables


MACHINE = "tokenized_state_machine!"
TRUSTED_SPELLING = re.compile(r"\bassume|\badmit|external|verifier::")


def arguments(args, source):
    """The `cargo verus` arguments for one case: without `--no-cheating` only for a machine that spells no trust."""
    if MACHINE not in source:
        return args, ""
    if TRUSTED_SPELLING.search(source):
        raise SystemExit("a case that defines a machine runs without `--no-cheating`, so it may spell no trusted step")
    return [a for a in args if a != "--no-cheating"], " (machine: without --no-cheating)"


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
    args, note = arguments(args, source)
    (probes / "src" / "case.rs").write_text(source)
    done = subprocess.run(["cargo", "verus", *args], cwd=probes, capture_output=True, text=True, check=False)
    got, line = outcome(done.stdout + done.stderr)
    ok = got == want and (want == "verified" or text == line)
    print(f"{'ok  ' if ok else 'FAIL'} {name(probes, case)}: wanted {want} {text}; got {got} {line}".rstrip() + note)
    return ok


def main(names):
    results = []
    found = set()
    for probes, args in SUITES:
        tables = verus_tables((probes / "Cargo.toml").read_text())
        if tables != {"package": {"verify": True}}:
            print(f"FAIL {probes.relative_to(ROOT).as_posix()}: its verus tables are {tables}, not `verify = true`")
            results.append(False)
            continue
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
