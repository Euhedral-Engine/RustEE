"""Inventory named Rust and Verus functions in the active proof source."""

import re
from bisect import bisect_left, bisect_right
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


DERIVED = {"Clone": "clone", "Debug": "fmt", "Default": "default", "PartialEq": "eq", "Eq": "assert_fields_are_eq"}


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
    """Find a body or declaration after the signature, including braced const arguments."""
    while at < stop and tokens[at] != ";":
        if tokens[at] == "{" and tokens[ends[at] + 1 : ends[at] + 2] not in ([">"], [","]):
            break
        at = ends.get(at, at) + 1
    if at == stop:
        raise ValueError(f"unresolved item before token {stop}")
    return at


def inactive_end(tokens, ends, at, stop):
    """Limit an inactive item, statement or list element to its own group or separator."""
    if tokens[at] in ("impl", "trait", "struct") or tokens[at:at + 2] in (
        ["pub", "trait"], ["pub", "struct"],
    ):
        end = terminator(tokens, ends, at, stop)
        return ends.get(end, end) + 1
    while at < stop:
        # Generic and closure parameters can end outside a delimiter group.
        if tokens[at] in (",", ";", ">", "|"):
            return at + 1
        if tokens[at] == "fn" and tokens[at + 1] != "(":
            end = terminator(tokens, ends, at, stop)
            return ends.get(end, end) + 1
        if tokens[at] == "{":
            return ends[at] + 1
        at = ends.get(at, at) + 1
    return stop


def executable_constant(tokens, at):
    return (at > 0 and tokens[at] == "const" and tokens[at - 1] == "exec"
            and tokens[at + 2 : at + 3] == [":"])


def function_sites(tokens, ends):
    """Locate functions, executable constants and references to local function templates."""
    templates = {
        tokens[i + 2].removeprefix("r#")
        for i, token in enumerate(tokens)
        if token == "macro_rules" and i + 3 in ends and tokens[i + 1] == "!" and "fn" in tokens[i + 4 : ends[i + 3]]
    }
    return [
        i
        for i, token in enumerate(tokens)
        if (
            token == "fn"
            or executable_constant(tokens, i)
            or (token.removeprefix("r#") in templates and (not i or tokens[i - 1] != "fn"))
        ) and tokens[i + 1 : i + 2] != ["("]
    ]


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


def positional_prefix(tokens, ends, start, body):
    """A trailing optional group can supply arguments inside existing calls and signatures."""
    stop = ends[start]
    repeat = next((i for i in range(start + 1, stop) if tokens[i : i + 2] == ["$", "("]), stop)
    if repeat == stop:
        return stop, False
    if tokens[repeat + 2] != "," or ends[repeat + 1] != stop - 2 or tokens[stop - 1] != "?":
        raise ValueError("unsupported function macro repetition")

    # An optional fragment may change the proof arguments, never the set of items to audit.
    for field in meta_arguments(["("] + tokens[repeat + 3 : stop - 2] + [")"]):
        if not re.fullmatch(r"\$ \w+ : ident(?: : \$ \w+ : ty)?", " ".join(field)):
            raise ValueError("unsupported optional function macro parameter")
    parents = []
    for at in range(body + 1, ends[body]):
        if parents and at == ends[parents[-1]]:
            parents.pop()
        elif at in ends:
            parents.append(at)
        if tokens[at : at + 2] != ["$", "("]:
            continue
        end = ends[at + 1]
        if tokens[end + 1] != "?" or not parents or tokens[parents[-1]] != "(":
            raise ValueError("optional item in function macro")
        if any(tokens[left - 1] in ("cfg", "cfg_attr", "derive") for left in parents):
            raise ValueError("optional item in function macro")
        if any(token in ("fn", "#", ";", "{", "!") for token in tokens[at + 2 : end]):
            raise ValueError("unsupported optional function macro expansion")
    return repeat, True


def template(tokens, ends, at):
    """Read a local single-arm item macro with positional arguments."""
    start = at + 1
    if tokens[start] != "(":
        raise ValueError("unsupported function macro pattern")
    body = ends[start] + 3
    if tokens[body - 2 : body + 1] != ["=", ">", "{"] or tokens[ends[body] + 1 : ends[at]] not in ([], [";"]):
        raise ValueError("unsupported function-generating macro")
    end, optional = positional_prefix(tokens, ends, start, body)
    names = []
    for param in meta_arguments(tokens[start:end] + [")"]):
        if len(param) != 4 or param[0] != "$" or param[2] != ":":
            raise ValueError("unsupported function macro parameter")
        names.append(param[1])
    return names, optional, body


def source_functions(text, module, machines):
    """Match spans at fn or exec const, keeping the attribute for split verus_spec twins."""
    text = text.removeprefix("\ufeff")
    offsets = []
    tokens = list(source_tokens(text, offsets))
    ends = group_ends(tokens)
    lines = [0] + [m.end() for m in re.finditer("\n", text)]

    sites = function_sites(tokens, ends)
    pending = set(sites)

    def candidates(start, stop):
        return sites[bisect_left(sites, start) : bisect_left(sites, stop)]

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

    def scope(start, stop, owner, parent="", arguments=None, outer_templates=None, *, header=False):
        if not header and not active_scope(tokens, ends, start):
            pending.difference_update(candidates(start, stop))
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
                end = inactive_end(tokens, ends, at, stop)
                pending.difference_update(candidates(at, end))
                at = end
                attributes = []
                attribute = None
                derives = []
                continue
            yield from derives
            derives = []
            if tokens[at : at + 2] == ["macro_rules", "!"]:
                end = ends[at + 3]
                if "fn" in tokens[at + 4 : end]:
                    entry = template(tokens, ends, at + 3)
                    templates[tokens[at + 2].removeprefix("r#")] = entry
                    _, _, body = entry
                    pending.discard(at + 2)
                    # A definition alone emits nothing. Check the body once per invocation.
                    pending.difference_update(candidates(body + 1, ends[body]))
                at = end + 1
            elif not header and token in ("mod", "trait", "impl"):
                end = terminator(tokens, ends, at, stop)
                if candidates(at + 1, end):
                    yield from scope(at + 1, end, owner, arguments=arguments, outer_templates=templates, header=True)
                if tokens[end] == "{":
                    child = tokens[at + 1].removeprefix("r#")
                    inner = f"{owner}::{child}" if token == "mod" else owner
                    container = {"mod": "", "trait": child, "impl": "impl"}[token]
                    yield from scope(end + 1, ends[end], inner, container, arguments, templates)
                at = ends.get(end, end) + 1
            elif (token == "fn" and tokens[at + 1] != "(") or executable_constant(tokens, at):
                definition, end = function(at, stop, owner, parent, arguments, attributes, attribute)
                pending.discard(at)
                yield definition
                if candidates(at + 2, end):
                    yield from scope(at + 2, end, owner, arguments=arguments, outer_templates=templates, header=True)
                at = end
            elif macro := macro_head(tokens, at, stop):
                name, opening = macro
                end = ends[opening]
                if name in templates:
                    names, optional, body = templates[name]
                    args = meta_arguments(tokens[opening : end + 1])
                    # Only the required prefix can name a method. Generic type arguments in
                    # the optional suffix can contain commas. Rust checks the suffix syntax.
                    if optional:
                        args = args[: len(names)]
                    bindings = dict(zip(names, args, strict=True))
                    pending.discard(opening - 2)
                    pending.update(candidates(body + 1, ends[body]))
                    yield from scope(body + 1, ends[body], owner, parent, bindings)
                elif candidates(opening + 1, end) or "derive" in tokens[opening + 1 : end]:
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
                if candidates(at + 1, ends[at]):
                    yield from scope(
                        at + 1, ends[at], owner, arguments=arguments, outer_templates=templates, header=token != "{"
                    )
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
    if pending:
        raise ValueError(f"unresolved function or template in {module} at {position(min(pending))}")
