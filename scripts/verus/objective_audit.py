#!/usr/bin/env python3
"""Checks that every type that could hold thread-local knowledge is classified for the `Objective` rule.

`Objective` is an auto trait: a type is objective unless it holds, or is declared to be, a permission or a view. The
auto-trait rule only sees fields, so a type whose content is opaque (an `external_body` struct) or ghost state that
vstd declares (a `tracked struct` or `tracked enum`) is objective unless a negative impl says otherwise. This audit
lists those types in vstd and in every workspace crate and compares them with euhedral-weak-memory/objective-audit.txt,
one line per type: `<scope>/<file> <Name> <class>`, class `negative` (a negative impl in objective_auto.rs names
it), `contains-negative` (holds a negative type, so is not objective through the auto-trait rule) or `objective`
(reviewed: it holds nothing that depends on a thread's view). A type that is not listed, a listed type that is gone and a
`negative` claim without a negative impl all fail. So does an `Objective` impl written by hand outside
euhedral-weak-memory/src, under its own name or a renamed import (`use ...::Objective as X; unsafe impl X for T {}`):
other crates get `Objective` only from `objective_tokens!`.

Usage: objective_audit.py [--propose]   (--propose prints the lines for unlisted types, classified by a heuristic that a
reviewer then checks). vstd's source is found in the cargo registry (CARGO_HOME, else ~/.cargo).
"""

import os
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIST = ROOT / "euhedral-weak-memory" / "objective-audit.txt"
NEGATIVES = ROOT / "euhedral-weak-memory" / "src" / "objective_auto.rs"
VSTD_VERSION = re.search(r'vstd = "=([^"]+)"', (ROOT / "euhedral-weak-memory" / "Cargo.toml").read_text()).group(1)
ITEM = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(tracked|ghost)\s+)?(struct|enum)\s+(\w+)")
SKIP_DIRS = {"target", "probes", ".git", "node_modules"}


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def vstd_dir():
    home = pathlib.Path(os.environ.get("CARGO_HOME", pathlib.Path.home() / ".cargo"))
    found = sorted((home / "registry" / "src").glob(f"*/vstd-{VSTD_VERSION}"))
    if not found:
        raise SystemExit(f"vstd {VSTD_VERSION} is not in the cargo registry: fetch it with `cargo fetch --locked`")
    return found[0]


def items(path):
    """(Name, text of the item up to the next blank line) of each tracked, ghost or external_body type in a file."""
    lines = strip_comments(path.read_text(errors="replace")).splitlines()
    for i, line in enumerate(lines):
        found = ITEM.match(line)
        if not found:
            continue
        attrs = []
        for back in lines[max(0, i - 8):i][::-1]:
            if not back.strip().startswith("#[") and not back.strip().startswith(")]") and back.strip():
                break
            attrs.append(back)
        external = any("external_body" in a for a in attrs)
        if found.group(1) or external:
            body = []
            for later in lines[i:i + 40]:
                if not later.strip() and body:
                    break
                body.append(later)
            yield found.group(3), "\n".join(body)


def scan():
    """{(scope/relative file, name): body} for vstd and every workspace crate."""
    found = {}
    roots = [("vstd", vstd_dir())] + [(d.name, d) for d in sorted(ROOT.glob("euhedral-*")) if d.is_dir()]
    for scope, root in roots:
        for path in sorted(root.rglob("*.rs")):
            rel = path.relative_to(root)
            if SKIP_DIRS & set(rel.parts):
                continue
            for name, body in items(path):
                found[(f"{scope}/{rel.as_posix()}", name)] = body
    return found


def hand_written_impls(text):
    """The lines of each `Objective` impl in a file's text, under its own name or a name it is imported as."""
    text = strip_comments(text)
    names = {"Objective"} | set(re.findall(r"\bObjective\s+as\s+(\w+)", text))
    pattern = re.compile(r"\bimpl\b(?:\s*<[^>{]*>)?\s*(?:[\w:]+::)?(\w+)\s+for\b")
    return [
        text.count("\n", 0, found.start()) + 1
        for found in pattern.finditer(text)
        if found.group(1) in names
    ]


def hand_impls():
    """`file:line` of each hand-written `Objective` impl outside euhedral-weak-memory/src."""
    found = []
    for crate in sorted(d for d in ROOT.glob("euhedral-*") if d.is_dir()):
        for path in sorted(crate.rglob("*.rs")):
            rel = path.relative_to(ROOT)
            if SKIP_DIRS & set(rel.parts) or rel.parts[:2] == ("euhedral-weak-memory", "src"):
                continue
            found += [f"{rel.as_posix()}:{line}" for line in hand_written_impls(path.read_text(errors="replace"))]
    return found


def negative_names():
    """The last path segment of each type with a negative `Objective` impl in objective_auto.rs."""
    text = strip_comments(NEGATIVES.read_text())
    return {m.group(1) for m in re.finditer(r"impl(?:<[^>]*>)?\s+!Objective\s+for\s+(?:[\w:]+::)?(\w+)", text)}


def read_list():
    entries = {}
    for number, line in enumerate(LIST.read_text().splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 3 or parts[2] not in {"negative", "contains-negative", "objective"}:
            raise SystemExit(f"{LIST.name}:{number}: expected `<file> <Name> <class>`, got {line!r}")
        entries[(parts[0], parts[1])] = parts[2]
    return entries


def propose(key, body, negatives, known):
    name = key[1]
    if name in negatives:
        return "negative"
    if any(re.search(rf"\b{n}\b", body) for n in negatives | {k[1] for k, c in known.items() if c != "objective"}):
        return "contains-negative"
    return "objective"


def main(argv):
    found, listed, negatives = scan(), read_list(), negative_names()
    problems = []
    for key in sorted(found.keys() - listed.keys()):
        problems.append(f"not classified: {key[0]} {key[1]} {propose(key, found[key], negatives, listed)}  (proposed)")
    for key in sorted(listed.keys() - found.keys()):
        problems.append(f"listed but not found: {key[0]} {key[1]}")
    claimed = {k[1] for k, c in listed.items() if c == "negative"}
    for name in sorted(claimed - negatives):
        problems.append(f"{name} is listed `negative` but objective_auto.rs has no negative impl for it")
    for name in sorted(negatives - claimed):
        problems.append(f"objective_auto.rs has a negative impl for {name} that no entry lists as `negative`")
    for place in hand_impls():
        problems.append(f"{place}: an `Objective` impl written by hand; use `objective_tokens!`")
    if "--propose" in argv:
        for key in sorted(found.keys() - listed.keys()):
            print(f"{key[0]} {key[1]} {propose(key, found[key], negatives, listed)}")
        return 0
    for p in problems:
        print(p)
    print(f"{len(found)} types found, {len(listed)} listed, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
