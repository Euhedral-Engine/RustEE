#!/usr/bin/env python3
"""Checks, in the VIR Verus wrote, that Verus checked every function of every proven file (docs/verus/trust-checks.md).

`cargo verus focus --locked -p <package> -- --log vir --log-dir <dir>/<crate>` verifies one crate and writes its VIR,
its code after macro expansion and name resolution as Verus checks it, to `<dir>/<crate>/crate.vir` (Verus names the
file `crate.vir` whatever the crate, so each crate gets its own directory). The proven files are those each crate's
`verus-files.toml` lists (the labels; `euhedral-hashing/tests/verus_trust.rs` checks the lists match them). In the
module of a proven file this fails on each use of a construct that makes Verus take something unchecked:

- `external_body`: a function whose body Verus does not check (an `axiom fn` too);
- `fn_specification` and `type_specification`: an `external_fn_specification` or `assume_specification`, and an
  `external_type_specification`;
- `assume` and `assume_new`: an `assume` or `admit`, or a call of `Tracked::assume_new` or `Ghost::assume_new` (Verus's
  own `HasResolved` assumptions about values moved out of, including guarded enum-field resolutions, are not counted);
- `external_fn`: a function Verus compiles and does not verify, such as glue written outside `verus!`.

What a macro writes is the macro's: in a proven file, the plain-named stub `#[verus_spec]` writes beside each
verified `_VERUS_VERIFIED_<name>` function, everything `tokenized_state_machine!` writes in the machine's module (its
token methods, which Verus trusts by design), and the `const _` that `objective_tokens!` writes are accepted. It also
fails when a proven file that defines functions has none in the log (Verus did not see it), and it fails closed: every
crate with a proven file and every workspace member whose manifest sets `[package.metadata.verus] verify = true` must
have a log that holds the crate's own functions.

Usage: vir_trust.py <log dir>   (the directory that holds one directory per crate, named as the crate)
"""

import pathlib
import posixpath
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
FILE_LIST = "verus-files.toml"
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
# The patterns that make Verus take something in a proven file unchecked.
UNCHECKED = ("external_body", "fn_specification", "type_specification", "assume", "assume_new", "external_fn")
OBJECTIVE = "euhedral_weak_memory::t%objective_auto::t%Objective"
VIEW_TYPE = "euhedral_weak_memory::t%thread_view::t%ViewSeen"
ORDERING = "core::t%sync::t%atomic::t%Ordering"
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')
STUB = "_VERUS_VERIFIED_"
INFERRED_SPEC_READ = ["UnfinalizedReadKind", ":preliminary_kind", ["ReadKind", "Spec"], ":id", "18446744073709551615"]
SCOPED_ENUM_MOVES = {
    "euhedral_data_structures::sync::completion_hook::registration": {
        "register": "hook_claim",
        "begin": "slot_claim",
        "finish": "slot_claim",
        "prepare_fire": "slot_claim",
        "deliver": "slot_callback",
        "finish_registration": "registration_refusal",
    },
    "euhedral_data_structures::pool::object": {
        "_VERUS_VERIFIED_take": "option_value",
        "_VERUS_VERIFIED_get_or_create": "option_value",
        "_VERUS_VERIFIED_take_with_reset": "option_box",
        "_VERUS_VERIFIED_get_or_create_with_reset": "option_box",
    },
    "euhedral_data_structures::pool::pooled": {
        "_VERUS_VERIFIED_return_on_drop": "option_box",
        "_VERUS_VERIFIED_return_box": "result_panic",
    },
    "euhedral_data_structures::pool::return_drop": {
        "drop_quietly": "result_panic",
        "recycle_outcome": "result_value",
    },
}
POOL_PARAM = ["Typ", "TypParam", '"T"']
POOL_BOX = [
    "Typ", "Decorate", ["TypDecoration", "Box"],
    ["TypDecorationArg", ":allocator_typ", ["Typ", "Datatype", ["Dt", "Path", "alloc::t%alloc::t%Global"], [], []]],
    POOL_PARAM,
]
POOL_PANIC_PAYLOAD = [
    "Typ", "Datatype",
    ["Dt", "Path", "euhedral_data_structures::t%pool::t%return_drop::t%native::t%PanicPayload"], [], [],
]
ENTRY = ["Dt", "Path", "euhedral_data_structures::t%sync::t%completion_hook::t%registration::t%Entry"]
OFFERED_ENTRY = ["Typ", "Datatype", ENTRY, [POOL_PARAM], []]
SLOT_CLAIM = [
    "Typ", "Datatype", ["Dt", "Path", "euhedral_data_structures::t%sync::t%claim_cell::t%ClaimGuard"],
    [["Typ", "Datatype", ["Dt", "Path", "core::t%option::t%Option"], [OFFERED_ENTRY], []]], [],
]
SCOPED_ENUM_PAYLOAD = {
    "slot_claim": ('"Some"', SLOT_CLAIM),
    "hook_claim": ('"Held"', SLOT_CLAIM),
    "slot_callback": ('"Some"', OFFERED_ENTRY),
    "registration_refusal": ('"Err"', OFFERED_ENTRY),
    "option_value": ('"Some"', POOL_PARAM),
    "option_box": ('"Some"', POOL_BOX),
    "result_value": ('"Err"', POOL_PARAM),
    "result_panic": ('"Err"', POOL_PANIC_PAYLOAD),
}
SCOPED_ENUM_LOCAL = {
    "slot_claim": '"claim"',
    "hook_claim": '"decision"',
    "slot_callback": '"pending"',
    "registration_refusal": '"outcome"',
    "option_value": '"item"',
    "option_box": '"item"',
    "result_value": '"result"',
    "result_panic": '"result"',
}
UNIT = ["Typ", "Datatype", ["Dt", "Tuple", "0"], [], []]

MACHINE = re.compile(r"tokenized_state_machine!\s*[({]\s*(\w+)")
FN = re.compile(r"\bfn\s+\w")
MOUNT = re.compile(r'#\[path\s*=\s*"([^"]+)"\]\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*;')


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
        if any(node == VIEW_TYPE for node in walk(returned)):
            found.add(path)
    return found


def is_resolved_enum_temporary(expr, scoped_move=None):
    """Recognize the pinned verifier's inferred resolution of an enum payload."""
    match expr:
        case ["@@", _, [">", "Logical", ["LogicalOp", "Implies"],
                         ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "IsVariant", ":datatype", datatype, ":variant", variant],
                                    scrutinee_read], ["Typ", "Bool"]],
                         ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "HasResolved", resolved_type], payload_read],
                          ["Typ", "Bool"]]], ["Typ", "Bool"]]:
            pass
        case _:
            return False
    registration = "euhedral_data_structures::t%sync::t%completion_hook::t%registration::t%Registration"
    match datatype, variant:
        case ["Dt", "Path", "core::t%option::t%Option"], '"Some"':
            arity = 1
        case ["Dt", "Path", "core::t%ops::t%control_flow::t%ControlFlow"], '"Continue"':
            arity = 2
        case ["Dt", "Path", "core::t%result::t%Result"], '"Err"' if scoped_move:
            arity = 2
        case ["Dt", "Path", name], '"Held"' if scoped_move == "hook_claim" and name == registration:
            arity = 1
        case _:
            return False
    # The ordinary path requires a verifier-created temporary. The scoped paths also match
    # their named enum locals and require both synthesized reads below.
    match scrutinee_read:
        case ["@@", _, [">", "ReadPlace", ["@@", _, scrutinee,
                                          ["Typ", "Datatype", enum_type, [*type_arguments], []] as scrutinee_type],
                        guard_kind], read_type]:
            match scrutinee:
                case ["Place", "Local", ["VarIdent", '"tmp"', ["VarIdentDisambiguate", "ResInfTemp", number]]]:
                    temporary = True
                case ["Place", "Local", ["VarIdent", name, ["VarIdentDisambiguate", "RustcId", number]]] if (
                    name == SCOPED_ENUM_LOCAL.get(scoped_move)
                ):
                    temporary = False
                case _:
                    return False
            if not isinstance(number, str) or not re.fullmatch(r"0|[1-9][0-9]{0,19}", number):
                return False
            if enum_type != datatype or len(type_arguments) != arity or scrutinee_type != read_type:
                return False
            if variant == '"Err"' and type_arguments[0] != UNIT:
                return False
        case _:
            return False
    match payload_read:
        case ["@@", _, [">", "ReadPlace", ["@@", _, ["Place", "Field", field_op, ["@@", _, base, base_type]],
                                          payload_type], payload_kind], read_type]:
            old_form = (
                variant not in {'"Err"', '"Held"'} and temporary and isinstance(payload_type, list)
                and len(payload_type) == 3 and payload_type[:2] == ["Typ", "MutRef"]
            )
            allowed_type = old_form or SCOPED_ENUM_PAYLOAD.get(scoped_move) == (variant, payload_type)
            return (
                allowed_type and base == scrutinee and base_type == scrutinee_type
                and guard_kind == payload_kind == INFERRED_SPEC_READ
                and resolved_type == read_type == payload_type
                and (type_arguments == [POOL_PARAM] if variant == '"Held"' else payload_type == type_arguments[-1])
                and field_op == ["FieldOpr", ":datatype", datatype, ":variant", variant, ":field", '"0"',
                                 ":get_variant", "false", ":check", ["VariantCheck", "None"]]
            )
        case _:
            return False


def is_has_resolved(assumption, scoped_move=None):
    """Whether an `AssertAssume` form is Verus's own assumption that a moved value is resolved."""
    if len(assumption) != 8 or field(assumption, ":msg") != "None":
        return False
    expr = field(assumption, ":expr")
    if is_resolved_enum_temporary(expr, scoped_move):
        return True
    match expr:
        case ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "HasResolved", resolved_type],
                         ["@@", _, [">", "ReadPlace", ["@@", _, ["Place", *place], place_type], read_kind], read_type]],
              ["Typ", "Bool"]]:
            # The inference pass synthesizes a spec read with VIR's unset read ID.
            return bool(place) and place_type == read_type == resolved_type and read_kind == INFERRED_SPEC_READ
        case _:
            return False


def uses_in_body(function, views):
    """The trust-adding uses inside one function's specification and body: pattern -> count."""
    found = {}
    module = field(function, ":owning_module")
    path = fun_path(field(function, ":name"))
    scoped_move = (
        SCOPED_ENUM_MOVES.get(module_name(module), {}).get(last(path))
        if isinstance(module, str) and path is not None else None
    )

    def add(pattern):
        found[pattern] = found.get(pattern, 0) + 1

    for node in walk([field(function, key) for key in (":require", ":ensure", ":body", ":decrease")]):
        if not isinstance(node, list) or len(node) < 2:
            continue
        if node[0] == ">" and node[1] == "AssertAssume" and field(node, ":is_assume") == "true":
            if not is_has_resolved(node, scoped_move):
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


class ProvenFile:
    """A proven file: its path, its module (`crate::a::b`), the state machines it declares, whether it calls
    `objective_tokens!` and whether it defines a function."""

    def __init__(self, path, module, text):
        code = "\n".join(line.split("//", 1)[0] for line in text.splitlines())
        self.path = path
        self.module = module
        self.machines = set(MACHINE.findall(code))
        self.objective_tokens = "objective_tokens!" in code
        self.defines_fn = FN.search(code) is not None
        self.journal_impl = re.search(
            r"unsafe\s+impl\s+euhedral_weak_memory::thread_view::Objective\s+for\s+TraceJournal\s*\{\s*\}", code
        ) is not None


def module_of(crate, relative):
    """The module path of the file at `relative` (from the crate's directory): `src/a/b.rs` and `src/a/b/mod.rs` are
    `crate::a::b`, `src/lib.rs` is `crate`."""
    parts = relative.removeprefix("src/").removesuffix(".rs").split("/")
    if parts[-1] in ("lib", "main", "mod"):
        parts.pop()
    return "::".join([crate] + parts)


def modules_of(crate, texts):
    """relative path -> module for the files `texts` (relative path from the crate's directory -> text): from the path,
    or for a file a `#[path = ".."] mod name;` mounts, the module that declaration names."""
    modules = {relative: module_of(crate, relative) for relative in texts}
    for relative, text in texts.items():
        code = "\n".join(line.split("//", 1)[0] for line in text.splitlines())
        for target, name in MOUNT.findall(code):
            mounted = posixpath.normpath(posixpath.join(posixpath.dirname(relative), target))
            modules[mounted] = f"{modules[relative]}::{name}"
    return modules


def read_proven(root):
    """crate -> [ProvenFile] from each member's file list, and crate -> the modules of all its `src/` files."""
    workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"]
    found, sourced = {}, {}
    for member in workspace.get("members", []):
        listed = root / member / FILE_LIST
        if not listed.is_file():
            continue
        crate = tomllib.loads((root / member / "Cargo.toml").read_text())["package"]["name"].replace("-", "_")
        texts = {
            path.relative_to(root / member).as_posix(): path.read_text() for path in (root / member / "src").rglob("*.rs")
        }
        modules = modules_of(crate, texts)
        sourced[crate] = set(modules.values())
        for relative in tomllib.loads(listed.read_text()).get("proven", []):
            found.setdefault(crate, []).append(ProvenFile(f"{member}/{relative}", modules[relative], texts[relative]))
    return found, sourced


def function_paths(items, crate):
    """The paths (`a::b::f`) of the crate's own functions in the log, and the workspace files their spans are in."""
    paths, files = set(), set()
    for item in items:
        function = spanned(item, "Function")
        if function is None:
            continue
        path = fun_path(field(function, ":name"))
        if path is not None and path.startswith(crate + "::"):
            paths.add(module_name(path))
            files.add(item[1].strip('"').split(":", 1)[0])
    return paths, files


def owner(files, module, sourced):
    """The proven file whose code `module` holds (the file of its nearest ancestor with a file of its own, so an inline
    module is its file's), and whether it is a state machine's module the file declares; or (None, False)."""
    modules = set(sourced) | {file.module for file in files}
    ancestor = module
    while ancestor not in modules and "::" in ancestor:
        ancestor = ancestor.rpartition("::")[0]
    for file in files:
        if file.module == ancestor:
            below = module.removeprefix(ancestor + "::").split("::")[0] if module != ancestor else None
            return file, below in file.machines
    return None, False


def accepted(file, module, pattern, item, functions):
    """Whether a use of `pattern` by `item` in a proven file's own module is a macro's, as the docstring lists."""
    if pattern == "external_body" and STUB not in item:
        parent, _, name = item.rpartition("::")
        twin = f"{parent}::{STUB}{name}" if parent else f"{STUB}{name}"
        return f"{module}::{twin}" in functions
    return pattern == "external_fn" and item == "_" and file.objective_tokens


JOURNAL_MODULE = "euhedral_data_structures::sync::completion_hook::progress_journal"


def journal_fields():
    """Exact types and modes permitted by the hook journal's Objective impl."""

    def datatype(path, *args):
        return ["Typ", "Datatype", ["Dt", "Path", path], list(args), []]

    def option(value):
        return datatype("core::t%option::t%Option", value)

    hook = "euhedral_data_structures::t%sync::t%completion_hook"
    journal = f"{hook}::t%progress_journal"
    registration = f"{hook}::t%registration"
    ownership = "euhedral_data_structures::t%sync::t%claim_cell::t%ownership"
    tokens = f"{ownership}::t%ClaimOwnership::t%__verus_sm_private_structs"
    event = datatype("euhedral_weak_memory::t%atomic_weak::t%full_fence::t%Event")
    natural = ["Typ", "Int", ["IntRange", "Nat"]]
    boolean = ["Typ", "Bool"]
    failures = option(datatype(f"{tokens}::t%failed_reads"))
    release = datatype(f"{tokens}::t%released_messages")
    drain = option(datatype(f"{registration}::t%DrainRelease"))
    return {
        f"{journal}::t%TraceJournal": [
            ("entries", datatype("vstd::t%map::t%Map", natural, datatype(f"{journal}::t%TraceReceipt")), "Proof"),
            ("first", option(natural), "Spec"),
        ],
        f"{journal}::t%TraceReceipt": [
            ("id", natural, "Spec"),
            ("fire", option(datatype(f"{registration}::t%FireTrace")), "Proof"),
            ("recheck", option(datatype(f"{registration}::t%RecheckTrace")), "Proof"),
        ],
        f"{registration}::t%FireTrace": [
            ("publication", event, "Spec"), ("first", boolean, "Spec"),
            ("claim", option(event), "Spec"), ("failed", failures, "Proof"), ("drained", drain, "Proof"),
        ],
        f"{registration}::t%RecheckTrace": [
            ("unlock", event, "Spec"), ("unlocked", release, "Proof"), ("fence", event, "Spec"), ("read", event, "Spec"),
            ("fired", boolean, "Spec"), ("retry", option(event), "Spec"), ("failed", failures, "Proof"),
            ("drained", drain, "Proof"),
        ],
        f"{registration}::t%DrainRelease": [
            ("write", event, "Spec"), ("message", release, "Proof"),
        ],
    }


def journal_problems(items, file, counts):
    """Reject changes that could hide a subjective permission or local thread view in the journal."""
    expected = journal_fields()
    observed = {}
    for item in items:
        datatype = spanned(item, "Datatype")
        if datatype is None:
            continue
        match field(datatype, ":name"):
            case ["Dt", "Path", path] if path in expected:
                pass
            case _:
                continue
        match field(datatype, ":variants"):
            case [variant] if field(variant, ":name") == '"' + last(path) + '"':
                pass
            case _:
                continue
        if field(datatype, ":typ_params") != [] or field(datatype, ":proxy") != "None":
            continue
        fields = []
        for declaration in field(variant, ":fields") or []:
            match declaration:
                case ["->", name, ["tuple", typ, mode, _]]:
                    fields.append((name, typ, mode))
                case _:
                    fields.append(None)
        observed.setdefault(path, []).append(fields)
    problems = [
        f"{file.path}: changed Objective journal shape for {last(path)}"
        for path, fields in expected.items()
        if observed.get(path) != [fields]
    ]
    if counts.get((JOURNAL_MODULE, "objective_impl")) != 1 or not file.journal_impl:
        problems.append(f"{file.path}: expected one manual Objective impl for TraceJournal")
    return problems


def check(logs, proven, crates=(), sourced=None):
    """The problems found in each crate's log (logs: crate -> log text or None) for the proven files (crate ->
    [ProvenFile]); `crates`, more crates whose log must be there; `sourced`, crate -> the modules with a file of their
    own."""
    problems = []
    for crate in sorted(set(proven) | set(logs) | set(crates)):
        text = logs.get(crate)
        if not text:
            problems.append(f"{crate}: no VIR log, or an empty one: the check cannot see what Verus checked")
            continue
        items = parse(text)
        by_item = {}
        counts, _ = crate_uses(items, crate, by_item)
        functions, files = function_paths(items, crate)
        if not functions:
            problems.append(f"{crate}: the VIR log holds none of the crate's functions")
            continue
        for file in proven.get(crate, []):
            if file.module == JOURNAL_MODULE:
                problems.extend(journal_problems(items, file, counts))
            if file.defines_fn and file.path not in files:
                problems.append(f"{file.path}: proven, but Verus checked none of its functions")
            elif file.defines_fn and not any(path.startswith(file.module + "::") for path in functions):
                problems.append(
                    f"{file.path}: proven, but none of the log's functions is in its module `{file.module}`, so its "
                    "code cannot be held to it"
                )
        for (module, pattern), names in sorted(by_item.items()):
            file, machine = owner(proven.get(crate, []), module, (sourced or {}).get(crate, ()))
            if pattern not in UNCHECKED or file is None or machine:
                continue
            for item in sorted(names):
                if not accepted(file, module, pattern, item, functions):
                    problems.append(f"{file.path}: `{item}` is `{pattern}`, which a proven file may not hold")
    return problems


def main(argv):
    if len(argv) != 1:
        raise SystemExit(__doc__)
    directory = pathlib.Path(argv[0])
    proven, sourced = read_proven(ROOT)
    crates = verified_members(ROOT)
    logged = {path.name for path in directory.iterdir() if path.is_dir()} if directory.is_dir() else set()
    logs = {}
    for crate in set(proven) | logged | crates:
        log = directory / crate / "crate.vir"
        logs[crate] = log.read_text() if log.is_file() else None
    problems = check(logs, proven, crates, sourced)
    for problem in problems:
        print(f"FAIL {problem}")
    if not problems:
        files = sum(len(files) for files in proven.values())
        print(f"ok: Verus checked every function of the {files} proven files in the VIR of {', '.join(sorted(logs))}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
