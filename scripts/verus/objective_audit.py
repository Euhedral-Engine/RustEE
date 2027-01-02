#!/usr/bin/env python3
"""Checks that every type that could hold thread-local knowledge is classified for the `Objective` rule.

`Objective` is an auto trait: a type is objective unless it holds, or is declared to be, a permission or a view. The
auto-trait rule only sees fields, so a type whose content is opaque (an `external_body` struct) or ghost state that
vstd declares (a `tracked struct` or `tracked enum`) is objective unless a negative impl says otherwise. This audit
lists those types in vstd and in every workspace crate and compares them with scripts/verus/objective-audit.txt,
one line per type: `<scope>/<file> <Name> <class>`, class `negative` (a negative impl in objective_auto.rs names
it), `contains-negative` (holds a negative type, so is not objective through the auto-trait rule) or `objective`
(reviewed: it holds nothing that depends on a thread's view). A type that is not listed, a listed type that is gone and a
`negative` claim without a negative impl all fail. Each `contains-negative` claim must have a Rust type check
as the final item in its defining source or the pinned queue probe source, under `cfg(verus_keep_ghost)` alone, or in objective_auto/verus/exclusions.rs. The audit also rejects an `Objective` impl written by hand outside
euhedral-weak-memory/src, under its own name or a renamed import (`use ...::Objective as X; unsafe impl X for T {}`):
other crates get `Objective` only from `objective_tokens!`.

Usage: objective_audit.py [--propose]   (--propose prints lines for unlisted types for review).
vstd's source is found in the cargo registry (CARGO_HOME, else ~/.cargo).
"""

import os
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from inventory import workspace_members

ROOT = pathlib.Path(__file__).resolve().parents[2]
LIST = ROOT / "scripts" / "verus" / "objective-audit.txt"
NEGATIVES = ROOT / "euhedral-weak-memory" / "src" / "objective_auto.rs"
INHERITED = NEGATIVES.with_suffix("") / "verus" / "exclusions.rs"
VSTD_VERSION = re.search(r'vstd = "=([^"]+)"', (ROOT / "euhedral-weak-memory" / "Cargo.toml").read_text()).group(1)
ITEM = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(tracked|ghost)\s+)?(struct|enum)\s+(\w+)")
SKIP_DIRS = {"target", "probes", ".git", "node_modules"}

# Several types may share one pinned source for their Rustc-only probes.
QUEUE_CHUNK = "euhedral-data-structures/src/queues/chunk"
QUEUE_PROBE_SOURCES = {
    (f"{QUEUE_CHUNK}/compact_payload/held_front.rs", "HeldCompactFront"): f"{QUEUE_CHUNK}/boxed_storage.rs",
    (f"{QUEUE_CHUNK}/compact_payload/held_front.rs", "RestoredCompactFront"): f"{QUEUE_CHUNK}/boxed_storage.rs",
    (f"{QUEUE_CHUNK}/raw_owner.rs", "ChunkLease"): f"{QUEUE_CHUNK}/raw_owner/native.rs",
    (f"{QUEUE_CHUNK}/compact_payload.rs", "CompactRead"): f"{QUEUE_CHUNK}/compact_payload/native.rs",
    (f"{QUEUE_CHUNK}/tagged_payload.rs", "ReadableValue"): f"{QUEUE_CHUNK}/tagged_payload/drop.rs",
}

FRAME_BOX_OWNER = ("euhedral-core/src/frames/base/box_owner.rs", "BoxOwner")

POOL_DISPATCH = "euhedral-core/src/utils/task_pool/verus/dispatch.rs"
POOL_PROBE = "euhedral-core/src/verus/mod.rs"
POOL_TYPES = {
    "euhedral_core::verus::task_pool::dispatch::Poll": "<u64>",
    "euhedral_core::verus::task_pool::dispatch::Step": "<u64>",
}

CORE_STORAGE_PROBE = "euhedral-data-structures/src/queues/mod.rs"
CORE_STORAGE_TYPES = {
    "euhedral_data_structures::queues::verus::ownership::QueueRead": "",
    "euhedral_data_structures::queues::verus::ownership::QueueWrite": "",
    "euhedral_data_structures::queues::chunk::unified_consumer::proof_types::UnifiedBmpHeld":
        "<u64,crate::queues::chunk::TaggedSlot<u64>,crate::queues::chunk::Chunk<u64,crate::queues::chunk::TaggedSlot<u64>>>",
    "euhedral_data_structures::queues::chunk::unified_consumer::proof_types::UnifiedMpHeld":
        "<u64,crate::queues::chunk::TaggedSlot<u64>,crate::queues::chunk::Chunk<u64,crate::queues::chunk::TaggedSlot<u64>>>",
    "euhedral_data_structures::queues::chunk::unified_consumer::proof_types::UnifiedObserveOut":
        "<u64,crate::queues::chunk::TaggedSlot<u64>,crate::queues::chunk::Chunk<u64,crate::queues::chunk::TaggedSlot<u64>>>",
    "euhedral_data_structures::queues::queue::role_types::batch_state::McBatchState":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::consumer_claim::McIdle": "",
    "euhedral_data_structures::queues::sp_access::verus::consumer::IdleSize": "",
    "euhedral_data_structures::queues::sp_access::verus::consumer::MpFillWindow": "",
    "euhedral_data_structures::queues::core::assembly::activation::BoundedStart":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::activation::GrowingDetached":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::activation::GrowingStart":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::activation::InitialQueueWords": "",
    "euhedral_data_structures::queues::core::assembly::activation::handles::BoundedActors":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::activation::handles::BoundedHandleStart":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::chunk_link::SlotRight":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::growing_protocol::consumer_cursor::ConsumerCursor":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::growing_protocol::consumer_cursor::SpscActiveFront":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::growing_protocol::cursor::ProducerCursor":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::mp_protocol::MpActiveFront":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::mp_protocol::MpStartBundle":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::mp_protocol::UnifiedActiveFront":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::assembly::single_producer::state::CursorBody":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::core::initial_chunk::InitialChunk":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::sp_access::verus::multi_producer::custody::ChunkGenerations":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
    "euhedral_data_structures::queues::sp_access::verus::multi_producer::live_consumer_transitions::MpCrossLinkRetirement":
        "<u64,crate::queues::chunk::TaggedSlot<u64>>",
}

# The whole compile check consists of the ambiguity trait and its type probes.
LOCAL_CHECK = re.compile(r"""
    \s*const\s+_\s*:\s*fn\(\)\s*=\s*\|\|\s*\{
    \s*use\s+euhedral_weak_memory::thread_view::Objective\s*;
    \s*trait\s+AmbiguousIfObjective<Marker>\s*\{\s*fn\s+check\(\)\s*\{\s*\}\s*\}
    \s*impl<T>\s+AmbiguousIfObjective<\(\)>\s+for\s+T\s*\{\s*\}
    \s*impl<T:\s*Objective>\s+AmbiguousIfObjective<u8>\s+for\s+T\s*\{\s*\}
    (?P<probes>(?:\s*let\s+_\s*=\s*<crate::[\w:]+(?:<[\w\s:,<>]+>)?
    \s+as\s+AmbiguousIfObjective<_>>::check\s*;)+)
    \s*\}\s*;\s*
""", re.VERBOSE)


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
    """The names of tracked, ghost or external_body types in a file."""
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
            yield found.group(3)


def scan():
    """The (scope/relative file, name) pairs for vstd and every workspace crate."""
    found = set()
    roots = [("vstd", vstd_dir())] + [(member, ROOT / member) for member in sorted(workspace_members(ROOT))]
    for scope, root in roots:
        for path in sorted(root.rglob("*.rs")):
            rel = path.relative_to(root)
            if SKIP_DIRS & set(rel.parts):
                continue
            for name in items(path):
                found.add((f"{scope}/{rel.as_posix()}", name))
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
    for member in sorted(workspace_members(ROOT)):
        for path in sorted((ROOT / member).rglob("*.rs")):
            rel = path.relative_to(ROOT)
            if SKIP_DIRS & set(rel.parts) or rel.parts[:2] == ("euhedral-weak-memory", "src"):
                continue
            found += [f"{rel.as_posix()}:{line}" for line in hand_written_impls(path.read_text(errors="replace"))]
    return found


def exclusion_paths(text, pattern, crate="euhedral_weak_memory"):
    """Qualified identities of direct negative impls or inherited type checks."""
    paths = set()
    for path in re.findall(pattern, strip_comments(text)):
        path = path.removeprefix("::")
        if path.startswith("crate::"):
            path = crate + "::" + path.removeprefix("crate::")
        paths.add(path)
    return paths


def direct_exclusions(text):
    return exclusion_paths(text, r"\bimpl(?:\s*<[^>]*>)?\s+!Objective\s+for\s+([\w:]+)")


def inherited_exclusions(text, crate="euhedral_weak_memory"):
    return exclusion_paths(text, r"\blet _ = <([\w:]+)(?:<[^;]*>)? as AmbiguousIfObjective<_>>::check;", crate)


def crate_names(root):
    """Map inventory scopes to the Rust identities declared by Cargo."""
    names = {"vstd": "vstd"}
    identities = {"vstd"}
    for member, manifest in workspace_members(root).items():
        package = manifest["package"]["name"]
        crate = manifest.get("lib", {}).get("name", package.replace("-", "_"))
        if member in names or crate in identities:
            raise ValueError(f"ambiguous Objective crate identity for {member}: {crate}")
        names[member] = crate
        identities.add(crate)
    return names


def local_inherited_exclusions(found, names):
    """Count top-level Verus-enabled probes in their defining or pinned source."""
    paths = {}
    for key in found:
        file, _ = key
        if not file.startswith("vstd/"):
            paths.setdefault(file, set()).add(qualified_name(key, names))
    for key, file in QUEUE_PROBE_SOURCES.items():
        if key in found and (ROOT / file).is_file():
            paths.setdefault(file, set()).add(qualified_name(key, names))

    grouped = {CORE_STORAGE_PROBE: CORE_STORAGE_TYPES, POOL_PROBE: POOL_TYPES}
    inventory = {qualified_name(key, names) for key in found}
    for probe, types in grouped.items():
        if (ROOT / probe).is_file() and set(types) <= inventory:
            paths[probe] = set(types)

    checked = set()
    for file, defined in paths.items():
        source = (ROOT / file).read_text()
        before, guard, block = source.rpartition("\n#[cfg(verus_keep_ghost)]\n")
        if not guard or re.search(r"(?m)^\s*#!\s*\[\s*cfg(?:_attr)?\s*\(", before):
            continue
        # A top-level item must end before this guard. The core entry ends in module declarations.
        module_end = file == POOL_PROBE and re.search(r"\nmod \w+;$", before.rstrip())
        if not module_end and not before.rstrip().endswith(("\n}", "\n};")):
            continue
        # The final item cannot be nested in a disabled module, comment, or string literal.
        check = LOCAL_CHECK.fullmatch(block)
        if check:
            crate = names[file.split("/", 1)[0]]
            probes = re.findall(
                r"\blet\s+_\s*=\s*<(crate::[\w:]+)(<[\w\s:,<>]+>)?\s+as\s+AmbiguousIfObjective<_>>::check\s*;",
                check["probes"],
            )
            if file == FRAME_BOX_OWNER[0] and len(probes) != 1:
                continue
            if file in QUEUE_PROBE_SOURCES.values() or file == FRAME_BOX_OWNER[0]:
                if any(re.sub(r"\s+", "", witness) != "<u64>" for _, witness in probes):
                    continue
            elif file in grouped:
                actual = {
                    crate + "::" + name.removeprefix("crate::"): re.sub(r",(?=>)", "", re.sub(r"\s+", "", witness))
                    for name, witness in probes
                }
                if actual != grouped[file] or len(probes) != len(actual):
                    continue
            elif len(probes) != 1:
                continue
            witnessed = {crate + "::" + name.removeprefix("crate::") for name, _ in probes}
            if witnessed <= defined:
                checked.update(witnessed)
    return checked


def qualified_name(key, names):
    """Rust path for an inventory entry in the source layout."""
    if key == FRAME_BOX_OWNER:
        return "euhedral_core::verus::box_owner::BoxOwner"
    file, name = key
    if file == POOL_DISPATCH:
        return f"euhedral_core::verus::task_pool::dispatch::{name}"
    scope, *modules, leaf = pathlib.PurePosixPath(file).with_suffix("").parts
    if modules and modules[0] == "src":
        modules.pop(0)
    if leaf not in {"lib", "mod"}:
        modules.append(leaf)
    return "::".join([names[scope], *modules, name])


def exclusion_problems(listed, direct, inherited, names):
    for kind, checked, evidence in [
        ("negative", direct, "negative impl"),
        ("contains-negative", inherited, "inherited type check"),
    ]:
        claimed = {qualified_name(key, names) for key, value in listed.items() if value == kind}
        for name in sorted(claimed - checked):
            yield f"{name} is listed `{kind}` but has no {evidence}"
        for name in sorted(checked - claimed):
            yield f"{name} is missing a `{kind}` entry for its {evidence}"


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


def propose(key, direct, inherited, names):
    name = qualified_name(key, names)
    if name in direct:
        return "negative"
    if name in inherited:
        return "contains-negative"
    return "objective"


def main(argv):
    found, listed = scan(), read_list()
    names = crate_names(ROOT)
    objective_source = NEGATIVES.read_text()
    direct = direct_exclusions(objective_source)
    inherited_path = INHERITED.relative_to(NEGATIVES.parent).as_posix()
    inherited_module = f'#[path = "{inherited_path}"]\nmod exclusions;'
    inherited = local_inherited_exclusions(found, names)
    if inherited_module in strip_comments(objective_source):
        inherited.update(inherited_exclusions(INHERITED.read_text()))
    missing = sorted(found - listed.keys())
    if "--propose" in argv:
        for key in missing:
            print(f"{key[0]} {key[1]} {propose(key, direct, inherited, names)}")
        return 0
    problems = []
    for key in missing:
        problems.append(f"not classified: {key[0]} {key[1]} {propose(key, direct, inherited, names)}  (proposed)")
    for key in sorted(listed.keys() - found):
        problems.append(f"listed but not found: {key[0]} {key[1]}")
    problems.extend(exclusion_problems(listed, direct, inherited, names))
    for place in hand_impls():
        problems.append(f"{place}: an `Objective` impl written by hand; use `objective_tokens!`")
    for p in problems:
        print(p)
    print(f"{len(found)} types found, {len(listed)} listed, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
