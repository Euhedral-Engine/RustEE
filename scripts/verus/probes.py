#!/usr/bin/env python3
"""Runs each probe case alone through Verus and checks its outcome against its first line.

There is one suite: euhedral-weak-memory's, which checks that the layer's hand-written rules grant no more than the
hardware does. Proven code has no probes. It runs with `--no-cheating` on the probe crate
alone, so a case that verifies used no assumption or external body of its own. The one exception is a case that
defines a machine with `tokenized_state_machine!` and expects to verify: Verus refuses the external bodies and
assumptions the macro emits under `--no-cheating`, so it runs without the flag and with `--log vir`, and the trusted
items its VIR holds (counted as `vir_trust.py` counts them) must equal, both ways, the rows pinned for it in its
suite's `cases/machine-vir-trusted.toml`, each in the module of a machine the case defines (or an `Objective` impl
or the check beside it written by `objective_tokens!`). A case that expects to verify may not name `Objective` outside
comments. Only `objective_tokens!` may introduce those implementations. A machine case with no
row, a row of no case run and a missing log fail. A suite whose manifest tells cargo-verus anything but
`verify = true` is refused: `trusted_crates` or a workspace table could skip checks the cases rely on.

A case's first line is `// expect: verified` or `// expect: error <text>`, where <text> is the whole first error line
Verus or rustc reports, and the error must point into the case itself. The job fails when any outcome differs, so a
must-fail case cannot pass for another reason.
Cases sit in folders under the suite's `cases/` that mirror the module they probe, and are named by their path from
there without `.rs` (`atomic_weak/relaxed_load_does_not_see_message_view_FAIL`). A suite with no case fails: a moved folder must not
pass by checking nothing.
Usage: probes.py [--jobs N] [case ...]
Cases are named by path or file name without `.rs`. An empty case list runs every case.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import vir_trust  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
# Each suite: its crate and the `cargo verus` arguments it runs with.
SUITES = [
    (ROOT / "euhedral-weak-memory" / "probes", ["focus", "--locked", "--release", "--features", "verus", "--", "--no-cheating"]),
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


def outcome(output, case_rs):
    """Only diagnostics located in this case can count as expected errors."""
    lines = output.splitlines()
    for at, line in enumerate(lines):
        if line.startswith("error") and not line.startswith(("error: could not compile", "error: aborting")):
            place = next((l for l in lines[at + 1:at + 4] if l.lstrip().startswith("-->")), "")
            span = re.fullmatch(r"\s*--> (.+):\d+:\d+\s*", place)
            local = span and pathlib.Path(span[1]) == case_rs
            if not local:
                return "invalid", f"{line} (not in the case: {place.strip()})"
            return "error", line
    if re.search(r"verification results:: \d+ verified, 0 errors", output):
        return "verified", ""
    return "invalid", "no verification result in the output"


def name(probes, case):
    """The case's path from its suite's `cases/`, without `.rs`."""
    return case.relative_to(probes / "cases").with_suffix("").as_posix()


NO_CHEATING = "__VERUS_DRIVER_ARGS_SEP__--no-cheating"


def template(command, crate):
    args, env = command
    prefix = " __VERUS_DRIVER_ARGS_FOR_" + env.get("CARGO_PKG_NAME", "") + "-"
    options = [a.removeprefix("-C").removeprefix("--codegen=").replace("_", "-") for a in args]
    optimization = [a for a in options if a.startswith("opt-level=")]
    overflow = [a for a in options if a.startswith(("overflow-checks", "debug-assertions"))]
    # Only --out-dir may select a destination. An explicit emit path bypasses it.
    shared = any(a.startswith(("-o", "--out-dir=", "incremental="))
                 or a.startswith("--emit=") and "=" in a.removeprefix("--emit=")
                 or a == "--emit" and (i + 1 == len(args) or "=" in args[i + 1])
                 for i, a in enumerate(options))
    keys = [k for k in env if k.startswith(prefix)]
    if (args[:-1].count("--crate-name") != 1 or args[args.index("--crate-name") + 1] != crate
            or args.count("src/lib.rs") != 1 or args[:-1].count("--out-dir") != 1
            or optimization != ["opt-level=3"] or shared
            or any(not a.endswith(("=off", "=no")) for a in overflow)
            or len(keys) != 1 or not env[keys[0]].endswith(NO_CHEATING)):
        raise SystemExit(f"FAIL {crate}: expected a release Verus invocation with --no-cheating")
    # Ask for the same human diagnostics that Cargo normally renders from JSON.
    args = [a for a in args if not a.startswith(("--json=", "--error-format="))]
    return args, env, keys[0]


def prepare(probes, args, crate, work):
    # cargo-verus finds its driver beside its executable. Record the real argument vector
    # and the per-crate flags, including the ones Cargo never prints with -vv.
    cargo = shutil.which("cargo-verus")
    if not cargo:
        raise SystemExit("FAIL: cargo-verus not found on PATH")
    driver = pathlib.Path(cargo).resolve().with_name("verus")
    plugin = shutil.copy(cargo, work / "cargo-verus")
    shutil.copy(pathlib.Path(__file__).with_name("capture_probe.py"), work / "verus")
    command = work / "command.json"
    env = dict(os.environ, PROBE_DRIVER=str(driver), PROBE_COMMAND=str(command))
    stub = probes / "src" / "case.rs"
    source = stub.open("x")
    try:
        with source:
            source.write("vstd::prelude::verus! {}\n")
        done = subprocess.run([plugin, "verus", *args], cwd=probes, env=env, capture_output=True, text=True)
    finally:
        stub.unlink()
    if done.returncode or not command.is_file() or outcome(done.stdout + done.stderr, stub)[0] != "verified":
        raise SystemExit(f"FAIL {crate}: could not capture a verified cargo-verus invocation\n{done.stdout}{done.stderr}")
    return template(json.loads(command.read_text()), crate)


def validate(source, case):
    want, text = expectation(source)
    code = "\n".join(line.split("//", 1)[0] for line in source.splitlines())
    if want == "verified" and NAMES_OBJECTIVE.search(code):
        raise SystemExit(f"FAIL {case}: names `Objective`, which a case that verifies may not (`objective_tokens!` may)")
    if want == "verified" and NAMES_VERIFIER.search(code):
        raise SystemExit(f"FAIL {case}: names `verifier`, whose attributes a case that verifies may not use")
    return case, source, want, text, machines(code)


def run(probes, command, crate, lib, pins, work, case):
    label, source, want, text, defined = case
    work.mkdir()
    (work / "lib.rs").write_bytes(lib)
    case_rs = work / "case.rs"
    case_rs.write_text(source)
    out = work / "out"
    out.mkdir()
    args, env, key = command
    args = args.copy()
    args[args.index("src/lib.rs")] = str(work / "lib.rs")
    args[args.index("--out-dir") + 1] = str(out)
    logged = bool(defined) and want == "verified"
    pinned = pins.get(label, {})
    if logged != bool(pinned):
        return False, [f"FAIL {label}: {PINS} must pin exactly the machine cases that expect to verify"]
    logs = work / "vir"
    note = ""
    if logged:
        homes = {home for (home, _), (count, _) in pinned.items() if count > 0}
        for machine in defined:
            module = f"{crate}::case::{machine}"
            if module not in homes:
                return False, [f"FAIL {label}: {PINS} has no trust pinned for {module}"]
        env = env | {key: env[key].removesuffix(NO_CHEATING)}
        args += ["--log", "vir", "--log-dir", str(logs)]
        note = " (machine: without --no-cheating, VIR trust pinned)"
    done = subprocess.run(args, cwd=probes, env=os.environ | env, capture_output=True, text=True)
    got, line = outcome(done.stdout + done.stderr, case_rs)
    ok = got == want and (done.returncode == 0 if want == "verified" else done.returncode > 0 and text == line)
    lines = [f"{'ok  ' if ok else 'FAIL'} {label}: wanted {want} {text}; got {got} {line}".rstrip() + note]
    if logged:
        log = logs / "crate.vir"
        if not log.is_file() or not log.read_text():
            problems = ["no VIR log: its trust cannot be checked"]
        else:
            by_item = {}
            found, _ = vir_trust.crate_uses(vir_trust.parse(log.read_text()), crate, by_item)
            problems = pin_problems(crate, defined, found, by_item, pinned)
        lines.extend(f"FAIL {label}: {problem}" for problem in problems)
        ok = ok and not problems
    return ok, lines


def run_suite(probes, args, cases, pins, worker_limit=8):
    selected = [validate(c.read_text(), name(probes, c)) for c in cases]
    crate = tomllib.loads((probes / "Cargo.toml").read_text())["package"]["name"].replace("-", "_")
    lib = (probes / "src" / "lib.rs").read_bytes()
    target = probes / "target"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target) as directory:
        work = pathlib.Path(directory)
        command = prepare(probes, args, crate, work)
        workers = min(len(cases), os.cpu_count() or 1, worker_limit)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = [pool.submit(run, probes, command, crate, lib, pins, work / str(i), case)
                    for i, case in enumerate(selected)]
            for job in jobs:
                ok, lines = job.result()
                print(*lines, sep="\n")
                yield ok


def main(names, jobs=None):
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
        if cases:
            if jobs is not None:
                args = [*args[:-1], "--num-threads", "1", args[-1]]
            results.extend(run_suite(probes, args, cases, pins, worker_limit=jobs or 8))
    missing = set(names) - found
    for wanted in sorted(missing):
        print(f"FAIL {wanted}: no such case")
    return 0 if all(results) and not missing else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), help="concurrent cases, each with one verifier worker")
    parser.add_argument("cases", nargs="*")
    options = parser.parse_args()
    sys.exit(main(options.cases, options.jobs))
