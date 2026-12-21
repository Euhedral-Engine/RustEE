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


def source_tokens(text):
    """Read tokens without treating comments or literal contents as declarations."""
    at = 0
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


def declarations(tokens, ends, start, stop):
    """Yield direct module declarations, skipping unrelated groups such as macro bodies."""
    at, attributes = start, []
    while at < stop:
        if tokens[at:at + 2] in (["#", "["], ["!", "["]):
            end = ends[at + 1]
            if tokens[at] == "#":
                attributes.append(tokens[at + 2:end])
            at = end + 1
            continue
        if tokens[at] == "pub":
            at += 1
            if tokens[at:at + 1] == ["("]:
                at = ends[at] + 1
            continue
        if tokens[at] == "mod" and at + 2 < stop:
            name, opening = tokens[at + 1:at + 3]
            if IDENTIFIER.fullmatch(name) and opening in (";", "{"):
                paths = [attr for attr in attributes if attr[:1] == ["path"]]
                if len(paths) > 1 or any(attr[:1] == ["cfg_attr"] and "path" in attr for attr in attributes):
                    raise ValueError(f"ambiguous module path for {name}")
                path = None
                if paths:
                    attr = paths[0]
                    match = PATH.fullmatch(attr[2]) if len(attr) == 3 and attr[1] == "=" else None
                    if match is None:
                        raise ValueError(f"unsupported module path for {name}")
                    path = match[1] if match[1] is not None else match[3]
                body = (at + 3, ends[at + 2]) if opening == "{" else None
                yield name.removeprefix("r#"), path, body
                at = ends.get(at + 2, at + 2) + 1
                attributes.clear()
                continue
        at = ends.get(at, at) + 1
        attributes.clear()


def modules_of(crate, texts):
    """Map declared Rust file paths to module names below the crate root."""
    modules, owners = {}, {}
    roots = [root for root in ("src/lib.rs", "src/main.rs") if root in texts]
    if len(roots) != 1:
        raise ValueError(f"{crate}: expected one crate root, found {roots}")

    def claim(module, location):
        if module in owners:
            raise ValueError(f"ambiguous module {module}: {owners[module]} and {location}")
        owners[module] = location

    def visit_file(relative, module, ordinary_dir):
        if relative in modules:
            raise ValueError(f"ambiguous module for {relative}: {modules[relative]} and {module}")
        claim(module, relative)
        modules[relative] = module
        tokens = list(source_tokens(texts[relative]))
        ends = group_ends(tokens)
        visit_scope(tokens, ends, 0, len(tokens), module, ordinary_dir, posixpath.dirname(relative), relative)

    def visit_scope(tokens, ends, start, stop, module, ordinary_dir, path_dir, relative):
        for name, path, body in declarations(tokens, ends, start, stop):
            child = f"{module}::{name}"
            ordinary = posixpath.join(ordinary_dir, name)
            explicit = posixpath.normpath(posixpath.join(path_dir, path)) if path is not None else None
            if body is not None:
                claim(child, f"inline in {relative}")
                directory = explicit if explicit is not None else ordinary
                visit_scope(tokens, ends, *body, child, directory, directory, relative)
                continue
            candidates = [explicit] if explicit is not None else [ordinary + ".rs", posixpath.join(ordinary, "mod.rs")]
            candidates = [candidate for candidate in candidates if candidate in texts]
            if len(candidates) > 1:
                raise ValueError(f"ambiguous module {child}: {', '.join(candidates)}")
            if candidates:
                target = candidates[0]
                directory = posixpath.dirname(target) if explicit is not None else ordinary
                visit_file(target, child, directory)

    visit_file(roots[0], crate, "src")
    return modules
