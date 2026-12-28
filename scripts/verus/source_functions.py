"""Inventory named Rust and Verus functions in the active proof source."""

import re
from bisect import bisect_right
from dataclasses import dataclass

from source_modules import (
    IDENTIFIER,
    active_scope,
    group_ends,
    macro_head,
    meta_arguments,
    proof_attributes,
    source_tokens,
)


@dataclass(frozen=True)
class Definition:
    module: str
    parent: str
    name: str
    mode: str
    position: tuple
    attribute: tuple | None
    declaration: bool
    derived: bool = False

    @property
    def container(self):
        return self.module + "::" + self.parent if self.parent else self.module


DERIVED = {"Clone": "clone", "Debug": "fmt", "PartialEq": "eq", "Eq": "assert_fields_are_eq"}


def terminator(tokens, ends, at, stop):
    """Skip parameters and attributes, including semicolons in array types."""
    while at < stop and tokens[at] not in (";", "{"):
        at = ends.get(at, at) + 1
    if at == stop:
        raise ValueError(f"unresolved item before token {stop}")
    return at


def template(tokens, ends, at):
    """Read a local single-arm item macro with positional arguments."""
    start = at + 1
    if tokens[start] != "(":
        raise ValueError("unsupported function macro pattern")
    body = ends[start] + 3
    if tokens[body - 2 : body + 1] != ["=", ">", "{"] or tokens[ends[body] + 1 : ends[at]] not in ([], [";"]):
        raise ValueError("unsupported function-generating macro")
    names = []
    for param in meta_arguments(tokens[start : ends[start] + 1]):
        if len(param) != 4 or param[0] != "$" or param[2] != ":":
            raise ValueError("unsupported function macro parameter")
        names.append(param[1])
    return names, body


def source_functions(text, module, machines):
    """Match spans at the fn token, also keeping the attribute for split verus_spec twins."""
    text = text.removeprefix("\ufeff")
    offsets = []
    tokens = list(source_tokens(text, offsets))
    ends = group_ends(tokens)
    lines = [0] + [m.end() for m in re.finditer("\n", text)]

    def position(at):
        line = bisect_right(lines, offsets[at])
        return line, offsets[at] - lines[line - 1] + 1

    def function(at, stop, owner, parent, arguments, attributes, attribute):
        name = tokens[at + 1].removeprefix("r#")
        if name == "$" and arguments:
            (name,) = arguments.get(tokens[at + 2], ())
        if not IDENTIFIER.fullmatch(name):
            raise ValueError(f"unresolved function in {owner} at {position(at)}")
        attrs = {attr[0] for attr in attributes if attr}
        mode = "Exec"
        if tokens[at - 1] == "spec" or (owner in machines and "invariant" in attrs):
            mode = "Spec"
        elif tokens[at - 1] == "proof" or (owner in machines and "inductive" in attrs):
            mode = "Proof"
        end = terminator(tokens, ends, at, stop)
        if parent not in ("", "impl"):
            # A trait contract can contain several match and if blocks before its semicolon.
            while tokens[end] == "{" and ends[end] + 1 < stop:
                following = ends[end] + 1
                if tokens[following] in (
                    "#",
                    "fn",
                    "proof",
                    "spec",
                    "unsafe",
                    "type",
                    "const",
                    "open",
                    "closed",
                    "async",
                    "extern",
                    "broadcast",
                    "exec",
                ):
                    break
                end = terminator(tokens, ends, following, stop)
        declaration = tokens[end] == ";"
        if declaration and parent in ("", "impl"):
            raise ValueError(f"unresolved body for {owner}::{name}")
        return Definition(owner, parent, name, mode, position(at), attribute, declaration), end

    def scope(start, stop, owner, parent="", arguments=None, outer_templates=None):
        if not active_scope(tokens, ends, start):
            return
        templates = dict(outer_templates or {})
        at = start
        attributes = []
        attribute = None
        derives = []
        while at < stop:
            token = tokens[at]
            if tokens[at : at + 2] == ["#", "["]:
                end = ends[at + 1]
                attr = tokens[at + 2 : end]
                if attr[:1] == ["verus_spec"]:
                    attribute = position(at)
                if attr[:2] == ["derive", "("]:
                    for i in range(at + 4, end - 1):
                        if name := DERIVED.get(tokens[i]):
                            derives.append(
                                Definition(owner, "impl", name, "Exec", position(i), None, False, derived=True)
                            )
                attributes.append(attr)
                at = end + 1
                continue
            if attributes and proof_attributes(attributes) is None:
                end = terminator(tokens, ends, at, stop)
                at = ends.get(end, end) + 1
                attributes = []
                attribute = None
                derives = []
                continue
            yield from derives
            derives = []
            if tokens[at : at + 2] == ["macro_rules", "!"]:
                end = ends[at + 3]
                if "fn" in tokens[at + 4 : end]:
                    templates[tokens[at + 2]] = template(tokens, ends, at + 3)
                at = end + 1
            elif token in ("mod", "trait", "impl"):
                end = terminator(tokens, ends, at, stop)
                if tokens[end] == "{":
                    child = tokens[at + 1].removeprefix("r#")
                    inner = f"{owner}::{child}" if token == "mod" else owner
                    container = {"mod": "", "trait": child, "impl": "impl"}[token]
                    yield from scope(end + 1, ends[end], inner, container, arguments, templates)
                at = ends.get(end, end) + 1
            elif token == "fn" and tokens[at + 1] != "(":
                definition, at = function(at, stop, owner, parent, arguments, attributes, attribute)
                yield definition
            elif macro := macro_head(tokens, at, stop):
                name, opening = macro
                end = ends[opening]
                if name in templates:
                    names, body = templates[name]
                    args = meta_arguments(tokens[opening : end + 1])
                    bindings = dict(zip(names, args, strict=True))
                    yield from scope(body + 1, ends[body], owner, parent, bindings)
                elif any(t in templates or t in ("fn", "derive") for t in tokens[opening + 1 : end]):
                    first = opening + 1
                    if f"{owner}::{tokens[first]}" in machines:
                        # State-machine invariants and inductive lemmas become methods.
                        inner = terminator(tokens, ends, first, end)
                        yield from scope(inner + 1, ends[inner], f"{owner}::{tokens[first]}", "impl")
                    else:
                        yield from scope(first, end, owner, parent, arguments, templates)
                at = end + 1
            elif token in (";", "{"):
                if token == "{" and "fn" in tokens[at + 1 : ends[at]]:
                    yield from scope(at + 1, ends[at], owner, arguments=arguments)
                at = ends.get(at, at) + 1
            else:
                at = ends.get(at, at) + 1
                continue
            attributes = []
            attribute = None

    yield from scope(0, len(tokens), module)
