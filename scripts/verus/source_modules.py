"""Resolve the file-backed module tree used by the VIR audit."""

import posixpath
import re

TOKEN = re.compile(
    r'//[^\n]*|/\*|(?:br|cr|r)(?P<hashes>\#*)"(?s:.*?)"(?P=hashes)'
    r'|(?:b|c)?"(?:[^"\\]|\\[\s\S])*"'
    r"|b?'(?:[^'\\\n]|\\(?:u\{[\da-fA-F_]+\}|x[\da-fA-F]{2}|.))'"
    r'|(?:r\#)?[^\W\d]\w*|[^\s]'
)
COMMENT = re.compile(r"/\*|\*/")
IDENTIFIER = re.compile(r"(?:r#)?[^\W\d]\w*")
PATH = re.compile(r'"([^"\\]*)"|r(\#*)"(.*?)"\2')
GROUPS = {"(": ")", "[": "]", "{": "}"}

# The VIR audit reads release verification logs, without test or Loom cfgs.
PROOF_CFG = {
    "verus_keep_ghost": True,
    "test": False,
    "debug_assertions": False,
    "doc": False,
    "doctest": False,
    "loom": False,
}


def source_tokens(text, offsets=None):
    """Read tokens without treating comments or literal contents as declarations."""
    at = 0
    text = text.removeprefix("\ufeff")
    while match := TOKEN.search(text, at):
        token = match[0]
        at = match.end()
        if token == "/*":
            depth = 1
            while depth:
                delimiter = COMMENT.search(text, at)
                if delimiter is None:
                    raise ValueError("unclosed Rust block comment")
                depth += 1 if delimiter[0] == "/*" else -1
                at = delimiter.end()
        elif not token.startswith("//"):
            if offsets is not None:
                offsets.append(match.start())
            yield token


def group_ends(tokens):
    """The index of each matching delimiter."""
    ends, stack = {}, []
    for index, token in enumerate(tokens):
        if token in GROUPS:
            stack.append(index)
        elif token in GROUPS.values():
            if not stack or GROUPS[tokens[stack[-1]]] != token:
                raise ValueError("unbalanced Rust delimiters")
            ends[stack.pop()] = index
    if stack:
        raise ValueError("unclosed Rust group")
    return ends


def meta_arguments(tokens):
    """Split a parenthesized Rust meta list at its outer commas."""
    ends = group_ends(tokens)
    if not tokens or tokens[0] != "(" or ends[0] != len(tokens) - 1:
        raise ValueError(f"unsupported configuration arguments: {' '.join(tokens)}")
    args = []
    start = at = 1
    while at < len(tokens) - 1:
        if tokens[at] == ",":
            if start == at:
                raise ValueError("empty configuration argument")
            args.append(tokens[start:at])
            start = at + 1
        at = ends.get(at, at) + 1
    if start < at:
        args.append(tokens[start:at])
    return args


def proof_cfg(predicate, *, ghost=True):
    """Evaluate cfg predicates whose values are fixed by the proof build."""
    if predicate:
        key = predicate[0].removeprefix("r#")
        if len(predicate) == 1 and key in PROOF_CFG:
            return ghost if key == "verus_keep_ghost" else PROOF_CFG[key]
        if key in ("all", "any", "not") and len(predicate) > 1:
            values = [proof_cfg(argument, ghost=ghost) for argument in meta_arguments(predicate[1:])]
            if key == "all":
                return all(values)
            if key == "any":
                return any(values)
            if len(values) == 1:
                return not values[0]
    raise ValueError(f"unsupported proof configuration: {' '.join(predicate)}")


def proof_attributes(attributes, *, ghost=True):
    """Keep active attributes, or return None if cfg removes the item."""
    active = []
    for attr in attributes:
        if not attr:
            continue
        key = attr[0].removeprefix("r#")
        if key == "cfg":
            args = meta_arguments(attr[1:])
            if len(args) != 1:
                raise ValueError("expected one cfg predicate")
            if not proof_cfg(args[0], ghost=ghost):
                return None
        elif key == "cfg_attr":
            args = meta_arguments(attr[1:])
            if not args:
                raise ValueError("expected a cfg_attr predicate")
            if proof_cfg(args[0], ghost=ghost):
                expanded = proof_attributes(args[1:], ghost=ghost)
                if expanded is None:
                    return None
                active.extend(expanded)
        else:
            active.append([key, *attr[1:]])
    return active


def active_scope(tokens, ends, at, *, ghost=True):
    """Test the inner attributes before a file or inline module can own code."""
    attributes = []
    while tokens[at:at + 3] == ["#", "!", "["]:
        end = ends[at + 2]
        attributes.append(tokens[at + 3:end])
        at = end + 1
    active = proof_attributes(attributes, ghost=ghost)
    if active is not None and any(attr[0] == "path" for attr in active):
        raise ValueError("unsupported inner module path attribute")
    return active is not None


def macro_head(tokens, at, stop):
    """Recognize an item-position macro path followed by its input group."""
    path = []
    absolute = tokens[at:at + 2] == [":", ":"]
    if absolute:
        at += 2
    while at < stop and IDENTIFIER.fullmatch(tokens[at]):
        path.append(tokens[at].removeprefix("r#"))
        at += 1
        if tokens[at:at + 2] != [":", ":"]:
            break
        at += 2
    if path and at + 1 < stop and tokens[at] == "!" and tokens[at + 1] in GROUPS:
        return ("::" if absolute else "") + "::".join(path), at + 1
    return None


def scope_items(tokens, ends, start, stop, macro_starts=None):
    """Yield named declarations, imports, and macro items without entering other groups."""
    at, attributes = start, []
    item_start, statement = True, False
    while at < stop:
        previous = at
        token = tokens[at]
        if item_start and tokens[at:at + 3] == ["#", "!", "["]:
            at = ends[at + 2] + 1
            continue
        if item_start and tokens[at:at + 2] == ["#", "["]:
            end = ends[at + 1]
            attributes.append(tokens[at + 2:end])
            at = end + 1
            continue
        if item_start and token == "pub":
            at += 1
            if tokens[at:at + 1] == ["("]:
                at = ends[at] + 1
            continue
        if item_start and token == "mod" and at + 2 < stop:
            name, opening = tokens[at + 1:at + 3]
            if IDENTIFIER.fullmatch(name) and opening in (";", "{"):
                end = ends.get(at + 2, at + 2)
                body = (at + 3, end) if opening == "{" else None
                yield "module", name.removeprefix("r#"), attributes, body
                at = end + 1
        elif item_start and (token == "use" or tokens[at:at + 2] == ["extern", "crate"]):
            end = at + 1
            while end < stop and tokens[end] != ";":
                end = ends.get(end, end) + 1
            if end == stop:
                raise ValueError("unterminated Rust import")
            kind = "use" if token == "use" else "namespace"
            name = "" if token == "use" else tokens[end - 1].removeprefix("r#")
            yield kind, name, attributes, (at + 1, end)
            at = end + 1
        elif item_start and token == "macro" and at + 1 < stop:
            yield "macro_rule", tokens[at + 1].removeprefix("r#"), attributes, None
        elif item_start and tokens[at:at + 2] == ["macro_rules", "!"] and at + 3 in ends:
            yield "macro_rule", tokens[at + 2].removeprefix("r#"), attributes, None
            at = ends[at + 3] + 1
        elif item_start and (macro := macro_head(tokens, at, stop)):
            name, opening = macro
            end = ends[opening]
            if macro_starts is not None:
                macro_starts[opening + 1] = at
            yield "macro", name, attributes, (opening + 1, end)
            at = end + 1
        if at == previous:
            if item_start:
                statement = token in ("type", "static") or (
                    token == "const" and tokens[at + 1:at + 2] != ["fn"]
                )
            at = ends.get(at, at) + 1
            item_start = token == ";" or (token == "{" and not statement)
        attributes = []


def declarations(tokens, ends, start, stop, *, ghost=True):
    """Resolve the direct module declarations retained by the proof build."""
    for kind, name, attributes, body in scope_items(tokens, ends, start, stop):
        if kind != "module" or (active := proof_attributes(attributes, ghost=ghost)) is None:
            continue
        paths = [attr for attr in active if attr[0] == "path"]
        if len(paths) > 1:
            raise ValueError(f"ambiguous module path for {name}")
        path = None
        if paths:
            attr = paths[0]
            match = PATH.fullmatch(attr[2]) if len(attr) == 3 and attr[1] == "=" else None
            if match is None:
                raise ValueError(f"unsupported module path for {name}")
            path = match[1] if match[1] is not None else match[3]
        yield name, path, body


def modules_of(crate, texts, inherited_rules=None, *, ghost=True, owners=None, require_resolved=False):
    """Map declared Rust file paths to module names below the crate root."""
    modules = {}
    if owners is None:
        owners = {}
    roots = [root for root in ("src/lib.rs", "src/main.rs") if root in texts]
    if len(roots) != 1:
        raise ValueError(f"{crate}: expected one crate root, found {roots}")

    def claim(module, location):
        if module in owners:
            raise ValueError(f"ambiguous module {module}: {owners[module]} and {location}")
        owners[module] = location

    def visit_file(relative, module, ordinary_dir, outer_rules):
        tokens = list(source_tokens(texts[relative]))
        ends = group_ends(tokens)
        if not active_scope(tokens, ends, 0, ghost=ghost):
            return
        if relative in modules:
            raise ValueError(f"ambiguous module for {relative}: {modules[relative]} and {module}")
        claim(module, relative)
        modules[relative] = module
        if inherited_rules is not None:
            inherited_rules[relative] = outer_rules
        visit_scope(tokens, ends, 0, len(tokens), module, ordinary_dir, posixpath.dirname(relative), relative, outer_rules)

    def visit_scope(tokens, ends, start, stop, module, ordinary_dir, path_dir, relative, outer_rules):
        if inherited_rules is not None:
            outer_rules = set(outer_rules)
            for kind, name, attributes, _ in scope_items(tokens, ends, start, stop):
                if kind not in ("module", "namespace", "macro_rule"):
                    continue
                active = proof_attributes(attributes, ghost=ghost)
                if active is None:
                    continue
                if any(attr[0] == "macro_use" for attr in active):
                    raise ValueError(f"unsupported macro_use in {module}")
                if kind == "macro_rule":
                    outer_rules.add(name)
        for name, path, body in declarations(tokens, ends, start, stop, ghost=ghost):
            child = f"{module}::{name}"
            ordinary = posixpath.join(ordinary_dir, name)
            explicit = posixpath.normpath(posixpath.join(path_dir, path)) if path is not None else None
            if body is not None:
                if active_scope(tokens, ends, body[0], ghost=ghost):
                    claim(child, f"inline in {relative}")
                    directory = explicit if explicit is not None else ordinary
                    visit_scope(tokens, ends, *body, child, directory, directory, relative, outer_rules)
                continue
            candidates = [explicit] if explicit is not None else [ordinary + ".rs", posixpath.join(ordinary, "mod.rs")]
            candidates = [candidate for candidate in candidates if candidate in texts]
            if require_resolved and not candidates:
                build = "proof" if ghost else "native"
                raise ValueError(f"{relative}: unresolved active {build} module {child}")
            if len(candidates) > 1:
                raise ValueError(f"ambiguous module {child}: {', '.join(candidates)}")
            if candidates:
                target = candidates[0]
                directory = posixpath.dirname(target) if explicit is not None else ordinary
                visit_file(target, child, directory, outer_rules)

    visit_file(roots[0], crate, "src", set())
    return modules
