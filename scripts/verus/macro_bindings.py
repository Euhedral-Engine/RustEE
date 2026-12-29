"""Find source macro invocations that can own VIR trust exemptions."""

from source_modules import IDENTIFIER, active_scope, group_ends, proof_attributes, scope_items, source_tokens

CANONICAL_MACROS = {
    "verus_state_machines_macros::tokenized_state_machine": "tokenized_state_machine",
    "euhedral_weak_memory::objective_tokens": "objective_tokens",
    "vstd::prelude::verus": "verus",
}
VERUS_PRELUDE = "vstd::prelude::*"


def use_bindings(tokens):
    """Yield the local spelling and origin for each leaf of a Rust use tree."""
    at = 0

    def tree(prefix):
        nonlocal at
        if tokens[at:at + 2] == [":", ":"]:
            prefix = ("",)
            at += 2
        while at < len(tokens):
            part = tokens[at].removeprefix("r#")
            at += 1
            if part == "{":
                while at < len(tokens) and tokens[at] != "}":
                    yield from tree(prefix)
                    if at < len(tokens) and tokens[at] == "}":
                        break
                    if at == len(tokens) or tokens[at] != ",":
                        raise ValueError("expected a comma between Rust imports")
                    at += 1
                if at == len(tokens):
                    raise ValueError("unclosed Rust import group")
                at += 1
                return
            if part == "*":
                yield "*", "::".join((*prefix, part))
                return
            if not IDENTIFIER.fullmatch(part):
                break
            if tokens[at:at + 2] == [":", ":"]:
                prefix = (*prefix, part)
                at += 2
                continue
            origin = prefix if part == "self" and prefix else (*prefix, part)
            name = origin[-1]
            if tokens[at:at + 1] == ["as"]:
                if at + 1 == len(tokens) or not IDENTIFIER.fullmatch(tokens[at + 1]):
                    raise ValueError("expected a Rust import alias")
                name = tokens[at + 1].removeprefix("r#")
                at += 2
            yield name, "::".join(origin)
            return
        raise ValueError("unsupported Rust import")

    yield from tree(())
    if at != len(tokens):
        raise ValueError("unsupported Rust import suffix")


class MacroBindings:
    """Resolve the admitted macro names through explicit or canonical prelude bindings."""

    def __init__(self, items, tokens, outer_rules, crate_externs):
        self.rules = set(outer_rules)
        self.externs = set(crate_externs)
        self.namespaces, self.imports = set(), {}
        for kind, name, _, body in items:
            if kind == "module":
                self.namespaces.add(name)
            elif kind == "namespace":
                self.externs.add(name)
            elif kind == "macro_rule":
                self.rules.add(name)
            elif kind == "use":
                start, stop = body
                for imported, origin in use_bindings(tokens[start:stop]):
                    self.imports.setdefault(imported, set()).add(origin)

    def external_path(self, path):
        if path.startswith("::"):
            external = path[2:]
            return external if external.split("::", 1)[0] not in self.externs else None
        root = path.split("::", 1)[0]
        # Rust rejects a conflicting glob-imported root as ambiguous.
        if root in self.externs or root in self.namespaces or root in self.imports:
            return None
        return path

    def resolve(self, name):
        if "::" in name:
            return CANONICAL_MACROS.get(self.external_path(name))
        if name in self.rules or name in self.namespaces:
            return None
        if explicit := self.imports.get(name):
            if len(explicit) != 1:
                return None
            return CANONICAL_MACROS.get(self.external_path(next(iter(explicit))))
        if name == "verus" and any(
            self.external_path(origin) == VERUS_PRELUDE for origin in self.imports.get("*", ())
        ):
            return "verus"
        return None


def crate_externs(text):
    """Find explicit crate-root extern names, which can shadow the extern prelude."""
    tokens = list(source_tokens(text))
    return {
        name for kind, name, attributes, _ in scope_items(tokens, group_ends(tokens), 0, len(tokens))
        if kind == "namespace" and proof_attributes(attributes) is not None
    }


def source_macro_calls(text, module, outer_rules=(), externs=()):
    """Yield active, canonically bound macro items and the source span of a supported state machine."""
    text = text.removeprefix("\ufeff")
    offsets = []
    tokens = list(source_tokens(text, offsets))
    ends = group_ends(tokens)
    macro_starts = {}

    def location(at):
        line = text.count("\n", 0, at) + 1
        column = at - text.rfind("\n", 0, at)
        return f"{line}:{column}"

    def active_items(start, stop):
        if active_scope(tokens, ends, start):
            yield from (
                item for item in scope_items(tokens, ends, start, stop, macro_starts)
                if proof_attributes(item[2]) is not None
            )

    def calls(start, stop, owner, outer_rules):
        items = list(active_items(start, stop))
        wrappers = {}
        while True:
            bindings = MacroBindings(items, tokens, outer_rules, externs)
            if any(bindings.resolve(name) != "verus" for name in wrappers.values()):
                raise ValueError(f"ambiguous Verus wrapper bindings in {owner}")
            new_wrappers = {
                body: name for kind, name, _, body in items
                if kind == "macro" and body not in wrappers and bindings.resolve(name) == "verus"
            }
            if not new_wrappers:
                break
            for body in new_wrappers:
                items.extend(active_items(*body))
            wrappers.update(new_wrappers)

        for kind, name, _, body in items:
            if kind == "module" and body is not None:
                yield from calls(*body, f"{owner}::{name}", bindings.rules)
            elif kind == "macro" and body not in wrappers and (macro := bindings.resolve(name)):
                first, end = body
                span = None
                simple = first + 2 < end and tokens[first + 1] == "{" and ends[first + 1] == end - 1
                generic = (
                    first + 5 < end
                    and tokens[first + 1] == "<" and IDENTIFIER.fullmatch(tokens[first + 2])
                    and tokens[first] != "_" and tokens[first + 2] != "_"
                    and tokens[first + 3:first + 5] == [">", "{"]
                    and ends[first + 4] == end - 1
                )
                if macro == "tokenized_state_machine" and (simple or generic):
                    # The compiler spans the complete call from the first path token through the closing delimiter.
                    span = f"{location(offsets[macro_starts[first]])}: {location(offsets[end] + 1)}"
                yield owner, macro, tokens[first:min(first + 2, end)], span

    yield from calls(0, len(tokens), module, outer_rules)
