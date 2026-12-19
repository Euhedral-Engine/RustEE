#!/usr/bin/env python3
"""Checks the trusted items Verus itself saw against scripts/verus/verus-vir-trusted.toml.

`cargo verus focus --locked -p <package> -- --log vir --log-dir <dir>/<crate>` verifies one crate and writes its VIR,
its code after macro expansion and name resolution as Verus checks it, to `<dir>/<crate>/crate.vir` (Verus names the
file `crate.vir` whatever the crate, so each crate gets its own directory). This reads the VIR of each crate
named in the inventory and counts, per module of that crate, each use of a construct that adds trust:

- `external_body`: a function whose body Verus does not check (an `axiom fn` too, and the token methods
  `tokenized_state_machine!` writes, which Verus trusts by design);
- `fn_specification` and `type_specification`: an `external_fn_specification` or `assume_specification` (a function
  that stands in for another), and an `external_type_specification`;
- `assume`: an `assume` or `admit` the author wrote or a macro wrote for them (Verus's own `HasResolved` assumptions
  about values moved out of are not counted);
- `assume_new`: a call of `Tracked::assume_new` or `Ghost::assume_new`;
- `view_new`: a call of `ViewSeen::new`, `ReleaseViewSeen::new` or `AcquireViewSeen::new`, however it is spelled;
- `relaxed`: a use of `Ordering::Relaxed` as a value or a pattern;
- `objective_impl`: an impl of the weak-memory layer's `Objective` trait, under whatever name it was written;
- `external_fn`: a function Verus compiles and does not verify (written outside `verus!` or without
  `#[verus_verify]`) in a module that holds a verified function, or below one, such as glue a trait needs.

Spelling does not matter here: a renamed import, a path in angle brackets, a call through a reference or a macro all
reach the VIR as the item they resolve to. The inventory lists `crate`, `module`, `pattern` and `count` (and a
`reason`) for every pair with a use, and `items`, the count held by each item of the module (by its path below the module), for every
pattern but `objective_impl`, whose impls the VIR names only by number. The check fails on a use it does not list, on
a listed count that differs, on a listed pair with no use and on a use moved from one item of a module to another.
It fails closed: the crates it checks are those the inventory names, those with a directory in the log directory and
every workspace member whose manifest sets `[package.metadata.verus] verify = true`; a crate whose log is missing or
holds none of the crate's own functions fails, and so does a crate with no row in the inventory, so neither a run that
did not write a log nor a newly verified crate can pass unseen.

What VIR does not show stays with the text scan (tests/verus_trust.rs): code marked `#[verifier::external]`, which
Verus skips, the source a vendored file pins, what an external body holds, and which type each `Objective` impl is for.

Usage: vir_trust.py <log dir>   (the directory that holds one directory per crate, named as in the inventory)
"""

import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
INVENTORY = ROOT / "scripts" / "verus" / "verus-vir-trusted.toml"
PATTERNS = (
    "external_body",
    "fn_specification",
    "type_specification",
    "assume",
    "assume_new",
    "view_new",
    "relaxed",
    "objective_impl",
    "external_fn",
)
OBJECTIVE = "euhedral_weak_memory::t%objective_auto::t%Objective"
VIEW_TYPES = {
    "euhedral_weak_memory::t%thread_view::t%ViewSeen",
    "euhedral_weak_memory::t%thread_view::t%ReleaseViewSeen",
    "euhedral_weak_memory::t%thread_view::t%AcquireViewSeen",
}
ORDERING = "core::t%sync::t%atomic::t%Ordering"
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')


def parse(text):
    """The log's top-level forms as nested lists of atoms."""
    stack = [[]]
    for found in TOKEN.finditer(text):
        token = found.group(0)
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unbalanced `)` in the VIR log")
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError("unbalanced `(` in the VIR log")
    return stack[0]


def walk(node):
    """Every node of a form, depth first."""
    pending = [node]
    while pending:
        current = pending.pop()
        yield current
        if isinstance(current, list):
            pending.extend(reversed(current))


def field(form, key):
    """The value after `key` in a form, or None."""
    for at in range(len(form) - 1):
        if form[at] == key:
            return form[at + 1]
    return None


def module_name(path):
    """`a::t%b::t%c` as `a::b::c`."""
    return path.replace("t%", "")


def spanned(item, kind):
    """The `(kind ...)` form of a top-level `(@ "span" (kind ...))`, or None."""
    if isinstance(item, list) and len(item) == 3 and item[0] == "@" and isinstance(item[2], list) and item[2]:
        if item[2][0] == kind:
            return item[2]
    return None


def fun_path(form):
    """The path of a `(Fun :path p)` form, or None."""
    if isinstance(form, list) and len(form) == 3 and form[0] == "Fun" and form[1] == ":path":
        return form[2]
    return None


def view_constructors(items):
    """The paths of the functions named `new` that return a thread's view."""
    found = set()
    for item in items:
        function = spanned(item, "Function")
        if function is None:
            continue
        path = fun_path(field(function, ":name"))
        if path is None or not path.endswith("::new"):
            continue
        returned = field(function, ":outer_ret")
        if any(isinstance(node, str) and node in VIEW_TYPES for node in walk(returned)):
            found.add(path)
    return found


def is_has_resolved(assumption):
    """Whether an `AssertAssume` form is Verus's own assumption that a moved value is resolved."""
    expr = field(assumption, ":expr")
    for node in walk(expr):
        if isinstance(node, list) and len(node) >= 2 and node[0] == ">":
            return node[1] == "UnaryOpr" and any(
                isinstance(part, list) and part[:2] == ["UnaryOpr", "HasResolved"] for part in node
            )
    return False


def uses_in_body(function, views):
    """The trust-adding uses inside one function's specification and body: pattern -> count."""
    found = {}

    def add(pattern):
        found[pattern] = found.get(pattern, 0) + 1

    for node in walk([field(function, key) for key in (":require", ":ensure", ":body", ":decrease")]):
        if not isinstance(node, list) or len(node) < 2:
            continue
        if node[0] == ">" and node[1] == "AssertAssume" and field(node, ":is_assume") == "true":
            if not is_has_resolved(node):
                add("assume")
        if node[0] == ">" and node[1] == "Call":
            target = field(node, ":target")
            if isinstance(target, list):
                for part in target:
                    path = fun_path(part)
                    if path is None:
                        continue
                    if path.endswith("::assume_new"):
                        add("assume_new")
                    if path in views:
                        add("view_new")
        if node[0] == ">" and node[1] == "Ctor" and len(node) >= 4:
            if node[2] == ["Dt", "Path", ORDERING] and node[3] == '"Relaxed"':
                add("relaxed")
        if node[0] == "Pattern" and len(node) >= 4 and node[1] == "Constructor":
            if node[2] == ["Dt", "Path", ORDERING] and node[3] == '"Relaxed"':
                add("relaxed")
    return found


def last(path):
    """The last segment of a VIR path: the name of the item it holds."""
    return module_name(path).rsplit("::", 1)[-1]


def within(path, module):
    """A function's path below its module (`impl&%2::enter`): methods of the same name in two impls stay apart. The
    impl number is the impl's place in the module, so a new impl before it renumbers the rows: that fails closed."""
    path, module = module_name(path), module_name(module)
    return path[len(module) + 2 :] if path.startswith(module + "::") else last(path)


def crate_uses(items, crate, by_item=None):
    """(module, pattern) -> count for the crate's own items, and how many of its functions the log holds. `by_item`, a
    dict, gets (module, pattern) -> {item name: count} for every pattern but `objective_impl` (the VIR names an
    `Objective` impl only by its number in the module)."""
    views = view_constructors(items)
    counts = {}
    functions = 0

    def add(module, pattern, count=1, item=None):
        key = (module_name(module), pattern)
        counts[key] = counts.get(key, 0) + count
        if by_item is not None and item is not None:
            names = by_item.setdefault(key, {})
            names[item] = names.get(item, 0) + count

    own = crate + "::"
    verified = set()
    external = []
    for item in items:
        if isinstance(item, list) and len(item) >= 2 and item[0] == "external_fn":
            path = fun_path(item[1])
            if path is not None and path.startswith(own):
                external.append(path)
            continue
        function = spanned(item, "Function")
        if function is not None:
            path = fun_path(field(function, ":name"))
            if path is not None and not path.startswith(own):
                # A specification of another crate's function (`assume_specification[ i64::swap_bytes ]`) keeps the
                # foreign name; the crate that wrote it is the one its `:proxy` names.
                proxy = field(function, ":proxy")
                if isinstance(proxy, list) and len(proxy) == 3 and proxy[0] == "@" and isinstance(proxy[2], str):
                    if proxy[2].startswith(own):
                        add(proxy[2].rsplit("::", 1)[0], "fn_specification", item=module_name(path))
                continue
            if path is None:
                continue
            functions += 1
            module = field(function, ":owning_module")
            if isinstance(module, str):
                verified.add(module_name(module))
            if field(field(function, ":attrs") or [], ":is_external_body") == "true":
                add(module, "external_body", item=within(path, module))
            if field(function, ":proxy") not in (None, "None"):
                add(module, "fn_specification", item=within(path, module))
            for pattern, count in uses_in_body(function, views).items():
                add(module, pattern, count, item=within(path, module))
            continue
        datatype = spanned(item, "Datatype")
        if datatype is not None:
            module = field(datatype, ":owning_module")
            if isinstance(module, str) and module.startswith(own) and field(datatype, ":proxy") not in (None, "None"):
                add(module, "type_specification", item=last(field(datatype, ":name")[2]))
            continue
        if isinstance(item, list) and len(item) == 3 and item[0] == "trait_impl" and item[2] == OBJECTIVE:
            if item[1].startswith(own):
                add(item[1].rsplit("::", 1)[0], "objective_impl")
    for path in external:
        module = re.sub(r"::impl&%\d+$", "", module_name(path).rsplit("::", 1)[0])
        parts = module.split("::")
        if any("::".join(parts[:end]) in verified for end in range(1, len(parts) + 1)):
            add(module, "external_fn", item=within(path, module))
    return counts, functions


def read_inventory(text, items=None):
    """(crate, module, pattern) -> count from the inventory, checking each entry's keys. `items`, a dict, gets
    (crate, module, pattern) -> {item name: count}: every entry but an `objective_impl` one names the items that hold
    its uses, as a table of counts that add up to its count."""
    listed = {}
    for at, entry in enumerate(tomllib.loads(text).get("trusted", [])):
        keys = set(entry)
        named = entry.get("pattern") != "objective_impl"
        want = {"crate", "module", "pattern", "count", "reason"} | ({"items"} if named else set())
        if keys != want:
            raise ValueError(f"entry {at + 1}: keys must be {', '.join(sorted(want))}, not {sorted(keys)}")
        if entry["pattern"] not in PATTERNS:
            raise ValueError(f"entry {at + 1}: unknown pattern `{entry['pattern']}`")
        key = (entry["crate"], entry["module"], entry["pattern"])
        if key in listed:
            raise ValueError(f"entry {at + 1}: {key} is listed twice")
        listed[key] = entry["count"]
        if named:
            table = entry["items"]
            if not isinstance(table, dict) or sum(table.values()) != entry["count"]:
                raise ValueError(f"entry {at + 1}: `items` must be a table of counts that add up to `count`")
            if items is not None:
                items[key] = table
    return listed


def verified_members(root):
    """The crate names of the workspace members whose manifest asks Verus to verify them."""
    workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"]
    found = set()
    for member in workspace.get("members", []):
        manifest = tomllib.loads((root / member / "Cargo.toml").read_text())
        package = manifest.get("package", {})
        if package.get("metadata", {}).get("verus", {}).get("verify") is True:
            found.add(package["name"].replace("-", "_"))
    return found


def check(logs, listed, crates=(), items=None):
    """The problems found comparing each crate's log with the inventory (logs: crate -> log text or None), for the
    crates the inventory names, the crates with a log and `crates`; with `items` (as `read_inventory` fills it), also
    which item holds each use."""
    problems = []
    named = {crate for crate, _, _ in listed}
    for crate in sorted(named | set(logs) | set(crates)):
        if crate not in named:
            problems.append(f"{crate}: Verus checks it, but {INVENTORY.name} has no row for it")
            continue
        text = logs.get(crate)
        if not text:
            problems.append(f"{crate}: no VIR log, or an empty one: the check cannot see what Verus checked")
            continue
        by_item = {}
        found, functions = crate_uses(parse(text), crate, by_item)
        if functions == 0:
            problems.append(f"{crate}: the VIR log holds none of the crate's functions")
            continue
        for (module, pattern), count in sorted(found.items()):
            want = listed.get((crate, module, pattern))
            if want is None:
                problems.append(f"{module}: {count} use(s) of `{pattern}` are not in {INVENTORY.name}")
            elif want != count:
                problems.append(f"{module}: {count} use(s) of `{pattern}`, but {INVENTORY.name} lists {want}")
        for (listed_crate, module, pattern), want in sorted(listed.items()):
            if listed_crate == crate and (module, pattern) not in found:
                problems.append(f"{module}: {INVENTORY.name} lists {want} use(s) of `{pattern}`, but there are none")
        for (module, pattern), names in sorted(by_item.items()):
            if items is None or (module, pattern) not in found or (crate, module, pattern) not in listed:
                continue
            want = items.get((crate, module, pattern), {})
            for item in sorted(set(names) | set(want)):
                if names.get(item, 0) != want.get(item, 0):
                    problems.append(
                        f"{module}: `{item}` holds {names.get(item, 0)} use(s) of `{pattern}`, "
                        f"but {INVENTORY.name} lists {want.get(item, 0)}"
                    )
    return problems


def main(argv):
    if len(argv) != 1:
        raise SystemExit(__doc__)
    directory = pathlib.Path(argv[0])
    items = {}
    listed = read_inventory(INVENTORY.read_text(), items)
    crates = verified_members(ROOT)
    logged = {path.name for path in directory.iterdir() if path.is_dir()} if directory.is_dir() else set()
    logs = {}
    for crate in {crate for crate, _, _ in listed} | logged | crates:
        log = directory / crate / "crate.vir"
        logs[crate] = log.read_text() if log.is_file() else None
    problems = check(logs, listed, crates, items)
    for problem in problems:
        print(f"FAIL {problem}")
    if not problems:
        print(f"ok: the trusted items in the VIR of {', '.join(sorted(logs))} match {INVENTORY.name}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
