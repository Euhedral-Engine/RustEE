#!/usr/bin/env python3
"""Runs each probe case alone through Verus and checks its outcome against its first line.

There are two suites: euhedral-weak-memory's, which tries to break the layer, and euhedral-data-structures', whose
cases are verified callers of the closable count in another crate. Both run with `--no-cheating` on the probe crate
alone, so a case that verifies used no assumption or external body of its own. The one exception is a case that
defines a machine with `tokenized_state_machine!` and expects to verify: Verus refuses the external bodies and
assumptions the macro emits under `--no-cheating`, so it runs without the flag and with `--log vir`, and the trusted
items its VIR holds (counted as `vir_trust.py` counts them) must equal, both ways, the rows pinned for it in its
suite's `cases/machine-vir-trusted.toml`, each in the module of a machine the case defines (or an `Objective` impl
or the check beside it written by `objective_tokens!`). A case that expects to verify may not name `Objective` outside comments: a hand impl
of it outside `verus!` is code Verus does not read. A machine case with no
row, a row of no case run and a missing log fail. A suite whose manifest tells cargo-verus anything but
`verify = true` is refused: `trusted_crates` or a workspace table could skip checks the cases rely on.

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
import shutil
import subprocess
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import vir_trust  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
# Each suite: its crate and the `cargo verus` arguments it runs with.
SUITES = [
    (ROOT / "euhedral-weak-memory" / "probes", ["focus", "--locked", "--release", "--features", "verus", "--", "--no-cheating"]),
    (ROOT / "euhedral-data-structures" / "probes", ["focus", "--locked", "--release", "--", "--no-cheating"]),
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


MACHINE = re.compile(r"tokenized_state_machine!\s*[({]\s*([A-Za-z_][A-Za-z0-9_]*)")
PINS = "machine-vir-trusted.toml"
NAMES_OBJECTIVE = re.compile(r"\bObjective\b")
# A `verifier::` attribute (`external_body`, `assume_specification`, ...) tells Verus what to trust or skip.
NAMES_VERIFIER = re.compile(r"\bverifier\b")


def machines(source):
    """The names of the machines a case defines with `tokenized_state_machine!`."""
    return MACHINE.findall(source)


def read_pins(path):
    """case -> {(module, pattern): (count, {item: count})} from a suite's pinned machine inventory, checking each row's
    keys. Every row but an `objective_impl` one names the items that hold its uses, as a table of counts that add up to
    its count (the VIR names an `Objective` impl only by its number in the module)."""
    pins = {}
    if not path.is_file():
        return pins
    for at, row in enumerate(tomllib.loads(path.read_text()).get("trusted", [])):
        named = row.get("pattern") != "objective_impl"
        want = {"case", "module", "pattern", "count", "reason"} | ({"items"} if named else set())
        if set(row) != want or row["pattern"] not in vir_trust.PATTERNS:
            raise SystemExit(f"{path.name} entry {at + 1}: keys must be {', '.join(sorted(want))}")
        items = row.get("items", {})
        if named and (not isinstance(items, dict) or sum(items.values()) != row["count"]):
            raise SystemExit(f"{path.name} entry {at + 1}: `items` must be a table of counts that add up to `count`")
        key = (row["module"], row["pattern"])
        if key in pins.setdefault(row["case"], {}):
            raise SystemExit(f"{path.name} entry {at + 1}: listed twice")
        pins[row["case"]][key] = (row["count"], items)
    return pins


def pin_problems(crate, defined, found, by_item, pinned):
    """How a machine case's VIR trust (found, and by_item as `vir_trust.crate_uses` fills it) differs from its pinned
    rows, item by item, or lies outside its machines' modules."""
    problems = []
    homes = tuple(f"{crate}::case::{machine}" for machine in defined)
    for (module, pattern), count in sorted(found.items()):
        # `objective_tokens!` writes the tokens' `Objective` impls, and the `const _` that checks them (an `external_fn`
        # named `_`, pinned by item below), in the module that calls it.
        tokens = pattern in ("objective_impl", "external_fn") and module == f"{crate}::case"
        if not (tokens or module in homes or module.startswith(tuple(h + "::" for h in homes))):
            problems.append(f"{count} `{pattern}` in {module}, outside the modules of the machines it defines")
        want, items = pinned.get((module, pattern), (0, {}))
        if want != count:
            problems.append(f"{count} `{pattern}` in {module}, pinned {want}")
        if pattern == "objective_impl":
            continue
        names = by_item.get((module, pattern), {})
        for item in sorted(set(names) | set(items)):
            if names.get(item, 0) != items.get(item, 0):
                problems.append(f"`{item}` holds {names.get(item, 0)} `{pattern}` in {module}, pinned {items.get(item, 0)}")
    for (module, pattern), (count, _) in sorted(pinned.items()):
        if (module, pattern) not in found:
            problems.append(f"pinned {count} `{pattern}` in {module}, found none")
    return problems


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


def run(probes, args, case, pins):
    source = case.read_text()
    want, text = expectation(source)
    defined = machines(source)
    logged = bool(defined) and want == "verified"
    logs = probes / "target" / "machine-vir"
    note = ""
    if logged:
        shutil.rmtree(logs, ignore_errors=True)
        args = [a for a in args if a != "--no-cheating"] + ["--log", "vir", "--log-dir", str(logs)]
        note = " (machine: without --no-cheating, VIR trust pinned)"
    code = "\n".join(line.split("//", 1)[0] for line in source.splitlines())
    if want == "verified" and NAMES_OBJECTIVE.search(code):
        # Verus does not read an impl outside `verus!`, so neither the VIR pins nor `--no-cheating` would see a
        # hand-written one, under any name it is imported as.
        print(f"FAIL {name(probes, case)}: names `Objective`, which a case that verifies may not (`objective_tokens!` may)")
        return False
    if want == "verified" and NAMES_VERIFIER.search(code):
        print(f"FAIL {name(probes, case)}: names `verifier`, whose attributes a case that verifies may not use")
        return False
    (probes / "src" / "case.rs").write_text(source)
    done = subprocess.run(["cargo", "verus", *args], cwd=probes, capture_output=True, text=True, check=False)
    got, line = outcome(done.stdout + done.stderr)
    ok = got == want and (want == "verified" or text == line)
    print(f"{'ok  ' if ok else 'FAIL'} {name(probes, case)}: wanted {want} {text}; got {got} {line}".rstrip() + note)
    if logged:
        crate = tomllib.loads((probes / "Cargo.toml").read_text())["package"]["name"].replace("-", "_")
        log = logs / "crate.vir"
        if not log.is_file() or not log.read_text():
            problems = ["no VIR log: its trust cannot be checked"]
        else:
            by_item = {}
            found, _ = vir_trust.crate_uses(vir_trust.parse(log.read_text()), crate, by_item)
            problems = pin_problems(crate, defined, found, by_item, pins.get(name(probes, case), {}))
        for problem in problems:
            print(f"FAIL {name(probes, case)}: {problem}")
        ok = ok and not problems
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
        pins = read_pins(probes / "cases" / PINS)
        for case in sorted(set(pins) - {name(probes, c) for c in cases if machines(c.read_text())}):
            if not names or case in names:
                print(f"FAIL {case}: {PINS} pins the VIR of a case that is not a machine case run here")
                results.append(False)
        try:
            results += [run(probes, args, c, pins) for c in cases]
        finally:
            (probes / "src" / "case.rs").unlink(missing_ok=True)
    missing = set(names) - found
    for wanted in sorted(missing):
        print(f"FAIL {wanted}: no such case")
    return 0 if all(results) and not missing else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
