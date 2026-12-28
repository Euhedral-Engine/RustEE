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
    body: tuple | None
    derived: bool = False
    templated: bool = False

    @property
    def declaration(self):
        return self.body is None

    @property
    def container(self):
        return self.module + "::" + self.parent if self.parent else self.module


DERIVED = {"Clone": "clone", "Debug": "fmt", "PartialEq": "eq", "Eq": "assert_fields_are_eq"}


ITEM_STARTS = frozenset(
    [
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
        "pub",
        "trait",
        "impl",
        "mod",
        "static",
        "struct",
        "enum",
        "union",
        "macro",
        "macro_rules",
        "global",
        "assume_specification",
        "axiom",
        "use",
        "uninterp",
    ]
)


def terminator(tokens, ends, at, stop):
    """Skip parameters and attributes, including semicolons in array types."""
    while at < stop and tokens[at] not in (";", "{"):
        at = ends.get(at, at) + 1
    if at == stop:
        raise ValueError(f"unresolved item before token {stop}")
    return at


def function_end(tokens, ends, at, stop):
    """Separate blocks in a contract from the final block preceding the next item."""
    end = terminator(tokens, ends, at, stop)
    if not any(
        token in ("requires", "ensures", "decreases", "recommends", "returns", "opens_invariants")
        for token in tokens[at:end]
    ):
        return end
    while tokens[end] == "{":
        following = ends[end] + 1
        if following == stop or tokens[following] in ITEM_STARTS or macro_head(tokens, following, stop):
            break
        end = terminator(tokens, ends, following, stop)
    return end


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

    def extent(start, end):
        row, column = position(end)
        return position(start), (row, column + len(tokens[end]))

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
        end = function_end(tokens, ends, at, stop)
        body = extent(end, ends[end]) if tokens[end] == "{" else None
        if body is None and parent in ("", "impl"):
            raise ValueError(f"unresolved body for {owner}::{name}")
        return Definition(
            owner, parent, name, mode, position(at), attribute, body, templated=arguments is not None
        ), end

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
                    attribute = extent(at, end)
                if attr[:2] == ["derive", "("]:
                    for i in range(at + 4, end - 1):
                        if name := DERIVED.get(tokens[i]):
                            derives.append(
                                Definition(owner, "impl", name, "Exec", position(i), None, extent(i, i), derived=True)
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
            elif at in ends:
                # An item can be inside a block passed as an argument or array element.
                if any(t == "fn" or t in templates for t in tokens[at + 1 : ends[at]]):
                    yield from scope(at + 1, ends[at], owner, arguments=arguments, outer_templates=templates)
                at = ends[at] + 1
                if token != "{":
                    continue
            elif token == ";":
                at += 1
            else:
                at = ends.get(at, at) + 1
                continue
            attributes = []
            attribute = None

    yield from scope(0, len(tokens), module)
