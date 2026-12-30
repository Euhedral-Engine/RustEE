#!/usr/bin/env python3
"""Which workspace crates does a change affect?

A crate is affected when one of its files changed, or when it depends (transitively, through a normal, dev or
build path dependency) on an affected crate. Layers below a change are not affected. The graph is read from the
workspace's Cargo.toml files, never hard-coded, and with no tool run from the job's PATH but git, by its system path
(a workspace the reader does not understand, such as a glob in `members` or an inherited dependency, is an error).

Everything is affected when a root build file changed (see EVERYTHING), when a file belongs to no crate and is not
documentation or a known CI file (so an unknown file is never silently skipped), or when `--all` is given or the
diff cannot be computed. Nothing is affected when only documentation changed: `*.md`, `docs/**` (except BUILD files
under it, which are Bazel packages), `LICENSE*`, `.gitignore`. Two exceptions: a crate's own `README.md` (the crates
include it as their crate documentation, so its doctests are part of the crate) and any `.md` under a member's src/,
tests/, examples/ or benches/ (compile data there) count for their crate. A file that a member's BUILD.bazel names by
label (`//:docs/x.md` in a test's `data`) affects that member whatever it is, documentation included: the test reads it.

The root Bazel files (MODULE.bazel, MODULE.bazel.lock, .bazelrc, .bazelversion, .bazelignore and the root
BUILD.bazel) are root build files. A crate's own BUILD.bazel affects that crate. The stale test of the BUILD files is
a Bazel test of the root package, not a crate's: any change that affects a crate runs the Bazel job, which runs it.

The CI files select less than a root build file does:
  .github/workflows/ci.yml, .gitea/workflows/ci.yml   the workspace jobs run in full (they validate the workflow);
                                  Miri runs what the crate changes select, and the canary shard (the fastest
                                  single-threaded one, marked `"canary": true` in miri-shards.json), so Miri's wiring is
                                  exercised. Either file does it: they are twins, each run on its own forge
  .github/actionlint.yaml         no crate (actionlint's labels are read by the `workflows` job, which is not a crate's)
  .github/workflows/*, .gitea/workflows/*, scripts/ci/*   the workspace jobs run in full: a change to the CI is tested
                                  in full once it lands. For Miri, cache-warm.yml, wiki-sync.yml and scripts/ci/*.py
                                  select no shard (the `changes` job runs the script tests), except as below
  scripts/ci/miri-shards.json     Miri runs added or changed shards and changed or removed base definitions
  scripts/ci/miri-toolchain       the pinned nightly changes Miri's results, so Miri runs every shard
  tools/miri/, scripts/ci/{miri_build,run_miri_shard}.py   Miri runs every shard
Any other file under .github/, .gitea/ or scripts/ci/ is a root build file. build/module/** (the vendored build module,
whatever the file) and scripts/ci/check_vendored_module.py run the workspace jobs in full: the Bazel job compares the copy
with the published module.

On a pull request the `changes` job runs this script as the default branch has it, before any step runs the pull request's
code, so the pull request cannot edit its own selection. A Miri shard of the base that the pull request drops or changes
still runs, with the base's definition, when its crate is affected or the shard list changes.

A change that only touches comments in a crate's `.rs` files leaves that crate "lint only": it runs fmt, clippy and the
lock scanner (the `lint` job, plus a compile on Windows and under `--cfg loom`) and no test, and its dependents are not
affected (a comment changes no API). A `.rs` file is comment-only when every removed and added line is blank or a
whole-line `//`, `///` or `//!` comment that begins in code (not inside a string, raw string or block comment) and holds
no `/*` or `*/`. A file where any doc line, old or new, has a fence marker or leading whitespace (also after `>`) of a
tab or four spaces may hold a doctest: none of its doc lines count as comments. Code: a trailing comment, any `/*` or
`*/`, an added, deleted or renamed file, an unreadable diff, a file with a `doc = ...` attribute, a `build.rs`, a file whose
name ends a string literal argument of an `include!`, `include_str!` or `include_bytes!` call, and a file another crate's BUILD file names as data.
`--files` carries no diff, so every file there is code. A crate with any code change is affected as above, not lint only.
Limit: the line scan is a small lexer, not a parser (a macro that turns a comment into tokens is not seen).

Usage:
  affected.py --base REV [--head REV] [--merge-base]   diff `REV..HEAD` (`REV...HEAD` with --merge-base)
  affected.py --files PATH...                          use these changed paths instead of a git diff
  affected.py --all                                    everything (workflow_dispatch)
  Add --github-output FILE to append the outputs below to $GITHUB_OUTPUT.

Outputs (stdout as `key=value`, and to --github-output):
  any          `true` if any crate is affected (code changed), `false` if nothing is
  everything   `true` if the whole workspace is affected
  args         `--workspace` when everything is affected, else `-p a -p b ...`; for cargo
  packages     `-p a -p b ...` always
  crates       the affected crate names, space separated
  <crate>      `true` or `false` per workspace crate, the name with `-` as `_` (euhedral_core)
  lint_any     `true` if a crate is lint only (and not affected)
  lint_packages  `-p a -p b ...` of the lint-only crates
  lint_crates  the lint-only crate names, space separated
  miri         `true` if any Miri shard runs
  miri_matrix  a `{"include": [...]}` matrix of the Miri shards (scripts/ci/miri-shards.json) that run; each entry has
               the job's name, its commands (newline-joined), its seeds (how many), its seed range, the MIRIFLAGS it runs
               with, the cores (`cpu`), shard memory (`mem`), Bazel lease memory (`bazel_mem`), and why it runs. A shard with more seeds than
               SEEDS_PER_JOB becomes several jobs, each with a part of the range.
  miri_reasons the same reasons on one line (`name: why | name: why`)
  reason       one line saying why the workspace jobs run
"""

import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys
import tomllib

# The image's own git, by path: the changes job's PATH may lead through a directory an earlier job could write.
GIT = "/usr/bin/git"

# A change to any of these affects every crate. Patterns match the repo-relative path.
EVERYTHING = [
    "docs/euhedral-core/lock-free-hot-path-audit.md",
    "Cargo.toml",
    "Cargo.lock",
    "mise.toml",
    "clippy.toml",
    ".clippy.toml",
    "rustfmt.toml",
    ".rustfmt.toml",
    "rust-toolchain",
    "rust-toolchain.toml",
    "MODULE.bazel",
    "MODULE.bazel.lock",
    "cargo-bazel-lock.json",
    ".bazelrc",
    ".bazelversion",
    ".bazelignore",
    "BUILD.bazel",
    "build.rs",
    ".cargo/*",
    ".github/*",
    ".gitea/*",
    "scripts/ci/*",
]

# A member's directories whose files are compile data or targets: a `.md` there counts for its crate (the stale test of
# the BUILD files reads them too: docs/bazel/architecture.md). A BUILD file anywhere in a member is the generator's output.
STALE_INPUT_DIRS = ("src/", "tests/", "examples/", "benches/")
BUILD_FILES = ("BUILD.bazel", "BUILD")

# CI files that select less (see the module docstring); they are looked at before EVERYTHING.
CI_WORKFLOWS = [".github/workflows/ci.yml", ".gitea/workflows/ci.yml"]
SHARDS_FILE = "scripts/ci/miri-shards.json"
TOOLCHAIN_FILE = "scripts/ci/miri-toolchain"
CI_FILES_NOT_ROOT_BUILD = [
    ".github/workflows/cache-warm.yml",
    ".gitea/workflows/miri-cache-warm.yml",
    ".github/workflows/wiki-sync.yml",
    ".gitea/workflows/wiki-sync.yml",
    ".github/actionlint.yaml",
    "scripts/ci/*.py",
    SHARDS_FILE,
    TOOLCHAIN_FILE,
]
# What the CI runs is itself tested in full once it lands: a change here runs the workspace jobs in full, though
# the crates alone (and Miri, which has its own rules above) select nothing for most of these files.
CI_CODE = ["scripts/ci/*", ".github/workflows/*", ".gitea/workflows/*"]

# The vendored euhedral_build module and the script that compares it with the published one: the Bazel job runs that
# comparison, so a change to either runs the workspace jobs in full, even for a file the lists above would skip.
VENDORED_MODULE = ["build/module/*", "scripts/ci/check_vendored_module.py"]

# A change to only these affects nothing.
DOCS = ["*.md", "docs/*", "LICENSE*", ".gitignore"]


def matches(path, patterns):
    # fnmatch's `*` also crosses `/`, so `.github/*` covers the whole tree and `*.md` any depth.
    return any(fnmatch.fnmatchcase(path, p) for p in patterns)


DEPENDENCY_TABLES = ("dependencies", "dev-dependencies", "build-dependencies", "dev_dependencies", "build_dependencies")


def read_manifest(directory):
    with open(os.path.join(directory, "Cargo.toml"), "rb") as f:
        return tomllib.load(f)


def dependency_entries(manifest):
    """Every dependency a manifest declares: the plain tables and those under `[target.<cfg>]`."""
    for scope in (manifest, *manifest.get("target", {}).values()):
        for table in DEPENDENCY_TABLES:
            yield from scope.get(table, {}).values()


class Graph:
    """The workspace's crates: name -> directory (repo-relative, `` for the root), name -> dependencies, and the files
    outside a crate that a crate's targets read (repo-relative path -> the crates whose BUILD file names it)."""

    def __init__(self, dirs, deps, data=None):
        self.dirs = dirs
        self.deps = deps  # name -> set of workspace crates it depends on
        self.data = data or {}

    @classmethod
    def load(cls, root):
        """The graph of the workspace whose Cargo.toml is in `root`, read from the manifests. A form it does not read
        (a member glob, `workspace.dependencies`, a dependency inherited with `workspace = true`) raises ValueError."""
        root = os.path.realpath(root)
        manifest = read_manifest(root)
        workspace = manifest.get("workspace", {})
        members = workspace.get("members", [])
        if "package" in manifest or "dependencies" in workspace or not members:
            raise ValueError("Cargo.toml: expected a virtual workspace with explicit members and no workspace.dependencies")
        by_dir, manifests = {}, {}
        for member in members:
            if GLOB_CHARS.search(member):
                raise ValueError(f"Cargo.toml: the member {member!r} is a glob")
            path = os.path.normpath(member).replace(os.sep, "/")
            manifests[path] = read_manifest(os.path.join(root, path))
            by_dir[path] = manifests[path]["package"]["name"]
        deps = {name: set() for name in by_dir.values()}
        for path, member in manifests.items():
            for dep in dependency_entries(member):
                if not isinstance(dep, dict):
                    continue
                if dep.get("workspace"):
                    raise ValueError(f"{path}/Cargo.toml: a dependency inherited with `workspace = true`")
                if "path" in dep:
                    target = by_dir.get(os.path.normpath(os.path.join(path, dep["path"])).replace(os.sep, "/"))
                    if target is not None and target != by_dir[path]:
                        deps[by_dir[path]].add(target)
        graph = cls({name: path for path, name in by_dir.items()}, deps)
        graph.data = data_inputs(root, graph.dirs)
        return graph

    def crate_of(self, path):
        """The crate whose directory holds `path`, the longest directory winning."""
        best = None
        for name, d in self.dirs.items():
            if d not in ("", ".") and path.startswith(d + "/"):
                if best is None or len(d) > len(self.dirs[best]):
                    best = name
        return best

    def with_dependents(self, seed):
        """`seed` and every crate that depends on one of them, transitively."""
        out = set(seed)
        grew = True
        while grew:
            grew = False
            for name, deps in self.deps.items():
                if name not in out and deps & out:
                    out.add(name)
                    grew = True
        return out


# Every quoted string of a BUILD file: a label (`//:docs/x.md`, `//pkg:file`), a package-relative path or a glob.
STRING = re.compile(r'"([^"]*)"')
GLOB_CHARS = re.compile(r"[*?\[{]")


def glob_dir(pattern):
    """The literal directory a glob pattern starts with: `docs/` of `docs/**`, "" (the package) of `**/*.md`."""
    literal = pattern[: GLOB_CHARS.search(pattern).start()]
    return literal[: literal.rfind("/") + 1].rstrip("/")
BUILD_FILES = ("BUILD.bazel", "BUILD")


def label_path(package, text):
    """The repo-relative path a label or a package-relative path in `package`'s BUILD file names, or None for a label
    of an external repository or one outside the repository. A target's name (`//:workspace_sources`) comes out as a
    path that no change ever matches, so it costs nothing."""
    if text.startswith("@"):
        return None
    if text.startswith("//"):
        pkg, _, target = text[2:].partition(":")
        path = os.path.join(pkg, target)  # `//pkg` alone is the package's own directory
    else:
        path = os.path.join(package, text[1:] if text.startswith(":") else text)
    path = os.path.normpath(path) if path else "."
    if path == "." or path == ".." or path.startswith("../") or os.path.isabs(path):
        return None
    return path


def data_inputs(root, dirs):
    """{path: crates} for every path a member's BUILD file names (a test's `data`, say), as a label or relative to the
    member's package. Whether the path exists is not asked: a change that deletes or renames the file still affects the
    crate that names it. A path may be a directory, whose every file then affects the crate."""
    out = {}
    for name, d in dirs.items():
        for build in BUILD_FILES:
            try:
                with open(os.path.join(root, d, build)) as f:
                    text = f.read()
            except FileNotFoundError:
                continue
            for word in STRING.findall(text):
                if not word.strip():
                    continue  # names nothing (an empty string is no path of the package)
                if GLOB_CHARS.search(word):
                    # A glob names files under its literal directory (the package's own when it starts with one).
                    path = os.path.normpath(os.path.join(d, glob_dir(word)))
                    path = None if path == "." or path.startswith("..") else path
                else:
                    path = label_path(d, word)
                if path is not None:
                    out.setdefault(path, set()).add(name)
    return out


def data_crates(graph, f):
    """The crates whose BUILD files name `f` or a directory above it."""
    found = set()
    for path, crates in graph.data.items():
        if f == path or f.startswith(path + "/"):
            found |= crates
    return found


def affected(graph, files, workflow_is_everything=True):
    """(set of affected crates, everything?, reason) for the changed repo-relative `files`.

    `ci.yml` is everything for the workspace jobs and, with `workflow_is_everything` false, nothing for Miri."""
    seed = set()
    for f in files:
        seed |= data_crates(graph, f)  # read by a crate's target, whatever else the file is
        if matches(f, VENDORED_MODULE):
            return set(graph.dirs), True, f"{f} is the vendored build module or its check"
        if matches(f, CI_FILES_NOT_ROOT_BUILD) or f in CI_WORKFLOWS:
            if workflow_is_everything and matches(f, CI_CODE):
                return set(graph.dirs), True, f"{f} is part of the CI: its jobs run in full"
            continue
        crate = graph.crate_of(f)
        if crate is not None:
            inside = f[len(graph.dirs[crate]) + 1:]
            if f.endswith(".md") and os.path.basename(f) != "README.md" and not inside.startswith(STALE_INPUT_DIRS):
                continue
            seed.add(crate)
        elif matches(f, EVERYTHING):
            return set(graph.dirs), True, f"{f} is a root build file"
        elif os.path.basename(f) in BUILD_FILES:
            # Tested before DOCS: a BUILD file under docs/ is still a Bazel package outside every member.
            return set(graph.dirs), True, f"{f} is a BUILD file outside every member"
        elif matches(f, DOCS):
            continue
        else:
            return set(graph.dirs), True, f"{f} belongs to no crate and is not documentation"
    if not files:
        return set(), False, "no files changed"
    if not seed:
        return set(), False, "only documentation or CI files that select no crate changed"
    out = graph.with_dependents(seed)
    return out, out == set(graph.dirs), "changed: " + " ".join(sorted(seed))


def lintable(graph, f):
    """Whether a comment-only `f` may skip the full run: a `.rs` source of a crate that no other crate's BUILD file
    names as data (its own BUILD file names its sources, so that says nothing)."""
    return (
        f.endswith(".rs")
        and os.path.basename(f) != "build.rs"
        and graph.crate_of(f) is not None
        and not matches(f, VENDORED_MODULE)
        and data_crates(graph, f) <= {graph.crate_of(f)}
    )


def code_files(graph, files, comment_only):
    """(the files that are code, the crates of the comment-only ones) for the changed `files`."""
    quiet = {f for f in files if f in comment_only and lintable(graph, f)}
    return [f for f in files if f not in quiet], {graph.crate_of(f) for f in quiet}


def classify(graph, files, comment_only=frozenset()):
    """(affected crates, everything?, reason, lint-only crates): `affected` for the code files, and the crates whose
    only changes are comment-only files, less those the code files affect."""
    code, quiet = code_files(graph, files, comment_only)
    crates, everything, reason = affected(graph, code)
    lint = quiet - crates
    if lint:
        names = " ".join(sorted(lint))
        reason = f"only comments changed in: {names}" if not crates else f"{reason}; only comments in: {names}"
    return crates, everything, reason, lint


HUNK = re.compile(r"^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@")
FENCES = ("```", "~~~")
DOC_ATTR = re.compile(r"\bdoc\s*=")  # `#[doc = ...]`, also inside `cfg_attr`: doc text that is not a comment


def starts_raw(text, i):
    """Whether the `r` at `i` is a raw string's prefix (alone, or after `b` or `c`), not the end of an identifier."""
    def ident(k):
        return 0 <= k < len(text) and (text[k].isalnum() or text[k] == "_")

    return not ident(i - 1) or (text[i - 1] in "bc" and not ident(i - 2))


def lex(text):
    """The events of a small Rust lexer over `text`: ("newline", began_in_code) for each newline, where the line that
    ends is not inside a string (plain, byte or raw with any number of `#`) or a nested block comment; ("string", body)
    for each string literal, its raw text between the quotes; ("code", char) for every other character outside a comment
    and a char literal."""
    i, n = 0, len(text)
    mode, depth, hashes, start = "code", 0, 0, 0
    while i < n:
        c = text[i]
        if c == "\n":
            yield "newline", mode == "code"
            i += 1
        elif mode == "block":
            if text.startswith("/*", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("*/", i):
                depth, i = depth - 1, i + 2
                mode = "block" if depth else "code"
            else:
                i += 1
        elif mode == "str":
            if c == "\\" and text[i + 1 : i + 2] != "\n":
                i += 2
            else:
                if c == '"':
                    mode = "code"
                    yield "string", text[start:i]
                i += 1
        elif mode == "raw":
            end = c == '"' and text.startswith("#" * hashes, i + 1)
            if end:
                mode = "code"
                yield "string", text[start:i]
            i += 1 + hashes if end else 1
        elif text.startswith("//", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text.startswith("/*", i):
            mode, depth, i = "block", 1, i + 2
        elif c == '"':
            mode, start, i = "str", i + 1, i + 1
        elif c == "r" and starts_raw(text, i):
            j = i + 1
            while text[j : j + 1] == "#":
                j += 1
            if text[j : j + 1] == '"':
                mode, hashes, start, i = "raw", j - i - 1, j + 1, j + 1
            else:
                yield "code", c
                i += 1
        elif c == "'":
            if text[i + 1 : i + 2] == "\\":
                end = text.find("'", i + 3)
                i = n if end < 0 else end + 1
            else:
                i += 3 if text[i + 2 : i + 3] == "'" else 1  # a char literal, else a lifetime
        else:
            yield "code", c
            i += 1


def code_line_starts(text):
    """starts[n - 1]: whether line n of `text` (split on newlines, as git does) begins in code, not inside a string
    (plain, byte or raw with any number of `#`) or a nested block comment."""
    return [True] + [value for kind, value in lex(text) if kind == "newline"]


def indented(body):
    """Whether the leading whitespace of a doc line's text, or of what follows a `>` quote marker, holds a tab or four
    spaces (rustdoc's indented code block)."""
    while True:
        ws = body[: len(body) - len(body.lstrip(" \t"))]
        if "\t" in ws or "    " in ws:
            return True
        body = body[len(ws) :]
        if not body.startswith(">"):
            return False
        body = body[1:]


def has_doctest_lines(text):
    """Whether any doc line (`///`, `//!`) of `text` may be rustdoc code: a fence marker anywhere on it, or a tab or four
    spaces in its leading whitespace (after any `>` quote markers too)."""
    for line in text.split("\n"):
        s = line.lstrip()
        if s.startswith(("///", "//!")):
            body = s[3:]
            if any(f in body for f in FENCES) or indented(body):
                return True
    return False


def changed_lines(diff):
    """([(old line no, text)], [(new line no, text)]) of a `git diff -U0` of one file, or None for a diff that is not
    plain hunks of an existing file (added, deleted, mode-only or binary)."""
    old, new, hunks, header = [], [], 0, True
    o = n = 0
    for line in diff.split("\n"):
        if header:
            if line in ("--- /dev/null", "+++ /dev/null") or line.startswith(("new file", "deleted file", "Binary")):
                return None
            m = HUNK.match(line)
            if m:
                header, hunks = False, hunks + 1
                o, n = int(m[1]), int(m[2])
            continue
        m = HUNK.match(line)
        if m:
            hunks += 1
            o, n = int(m[1]), int(m[2])
        elif line.startswith("-"):
            old.append((o, line[1:]))
            o += 1
        elif line.startswith("+"):
            new.append((n, line[1:]))
            n += 1
    return (old, new) if hunks else None


def is_comment_only(diff, old_text, new_text):
    """True when every removed and added line of the diff is blank or a whole-line comment, begins in code (not in a
    string or block comment) and holds no `/*` or `*/`, and, in a file with a possible doctest, no doc line changed. A file
    with a `doc = ...` attribute is code."""
    lines = changed_lines(diff)
    if lines is None or DOC_ATTR.search(old_text) or DOC_ATTR.search(new_text):
        return False
    if has_doctest_lines(old_text) or has_doctest_lines(new_text):
        if any(line.strip().startswith(("///", "//!")) for side in lines for _, line in side):
            return False
    for side, text in zip(lines, (old_text, new_text)):
        starts = code_line_starts(text)
        for no, line in side:
            s = line.strip()
            if "/*" in s or "*/" in s or not starts[no - 1] or (s and not s.startswith("//")):
                return False
    return True


INCLUDE_CALL = re.compile(r"include(?:_str|_bytes)?!\s*[(\[{]")
BRACKETS = {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}
NAMED_RS = re.compile(r"[^/]\.rs\Z")


def include_calls(text):
    """[(argument, literals)] for every `include!`, `include_str!` and `include_bytes!` call in code in `text` (any
    bracket kind): the argument with each string literal as `"` and comments gone, and the literals' text. A call that
    is never closed runs to the end."""
    code, literals = [], []
    for kind, value in lex(text):
        if kind == "string":
            code.append('"')
            literals.append(value)
        elif kind == "code":
            code.append(value)
    code = "".join(code)
    calls = []
    for m in INCLUDE_CALL.finditer(code):
        depth, i = 1, m.end()
        while i < len(code) and depth:
            depth += BRACKETS.get(code[i], 0)
            i += 1
        argument = code[m.end() : i]
        first = code.count('"', 0, m.end())
        calls.append((argument, literals[first : first + argument.count('"')]))
    return calls


def include_text(root, head):
    """The calls (see `include_calls`) of every include macro in a `.rs` file at `head`: only the string literals in these
    name an included file, so a file name listed elsewhere in the same file is not one. A git error is raised: fail
    closed."""
    listed = subprocess.run(
        [GIT, "grep", "-l", "-E", r"include(_str|_bytes)?!", head, "--", "*.rs"], cwd=root, capture_output=True, text=True
    )
    if listed.returncode > 1:  # 1 is no match
        raise subprocess.CalledProcessError(listed.returncode, "git grep", stderr=listed.stderr)
    shown = [
        subprocess.run([GIT, "show", line], cwd=root, check=True, capture_output=True, text=True).stdout
        for line in listed.stdout.split("\n")
        if line
    ]
    return [call for text in shown for call in include_calls(text)]


def includes_file(calls, name):
    """Whether a literal of one of the include `calls` ends in the file name `name`, with or without a directory."""
    for argument, literals in calls:
        if any(lit == name or lit.endswith("/" + name) for lit in literals):
            return True
        # `concat!("lock_", "scanner.rs")` spells the name from pieces: the last piece being its end may be the name.
        if "concat!" in argument and literals and name.endswith(literals[-1]):
            return True
    return False


def hides_include_names(calls):
    """Whether an include call may name a `.rs` file that its literals do not spell: a `concat!` whose last literal ends
    in `s` without being a whole `.rs` file name (`".rs"`, `"rs"`) builds a name from pieces, and an argument with a `$`
    (a macro parameter) or no literal names a file elsewhere."""
    for argument, literals in calls:
        if "$" in argument or not literals:
            return True
        if "concat!" in argument and literals[-1].endswith("s") and not NAMED_RS.search(literals[-1]):
            return True
    return False


def comment_only_files(root, base, head, three_dot, files):
    """The `.rs` files among `files` whose diff is comment-only; any file that cannot be read is left out (code)."""
    rev = base
    if three_dot:
        rev = subprocess.run(
            [GIT, "merge-base", base, head], cwd=root, check=True, capture_output=True, text=True
        ).stdout.strip()
    quiet, included = set(), None
    for f in files:
        if not f.endswith(".rs"):
            continue
        if included is None:
            included = include_text(root, head)
        if includes_file(included, os.path.basename(f)) or hides_include_names(included):
            continue
        try:
            diff = subprocess.run(
                [GIT, "diff", "-U0", "--no-color", "--no-renames", rev, head, "--", f],
                cwd=root, check=True, capture_output=True, text=True,
            ).stdout
            old, new = (
                subprocess.run([GIT, "show", f"{r}:{f}"], cwd=root, check=True, capture_output=True, text=True).stdout
                for r in (rev, head)
            )
        except (subprocess.CalledProcessError, UnicodeDecodeError):
            continue
        if is_comment_only(diff, old, new):
            quiet.add(f)
    return quiet


BASE_DEFINITION_TAG = " (base definition)"


def shard_problems(shards):
    """What is wrong with the shard list: a shard needs a unique name, a crate, `seeds` (a positive whole number) and
    commands that are `cargo miri test` runs (the toolchain is the job's)."""
    problems, names = [], set()
    for s in shards:
        name = s.get("name")
        if not name or name in names:
            problems.append(f"shard name missing or repeated: {name!r}")
        if isinstance(name, str) and BASE_DEFINITION_TAG in name:
            problems.append(f"{name!r}: shard name may not contain reserved tag {BASE_DEFINITION_TAG!r}")
        names.add(name)
        if not s.get("crate"):
            problems.append(f"{name}: no crate")
        seeds = s.get("seeds")
        if type(seeds) is not int or seeds < 1:
            problems.append(f"{name}: seeds must be a positive whole number, not {seeds!r}")
        if "mem" in s and not (isinstance(s["mem"], str) and s["mem"][:-1].isdigit() and s["mem"][-1] in "MG"):
            problems.append(f"{name}: mem is a size such as 2G, not {s['mem']!r}")
        if "canary" in s and s["canary"] is not True:
            problems.append(f"{name}: canary is true or absent")
        commands = s.get("commands")
        if not commands or not all(c.startswith("cargo miri test ") for c in commands):
            problems.append(f"{name}: commands must be `cargo miri test ...` runs")
    if sum(1 for s in shards if s.get("canary")) > 1:
        problems.append("more than one canary shard")
    return problems


def miri_selection(graph, files, shards, old_shards=(), comment_only=frozenset(), tip_shards=None):
    """[(shard, why)] for the Miri shards that run for the changed `files`, in the shards' order.

    A shard runs because its crate is affected (the crate's files, or a root build file, or a crate it depends on), or
    because its entry in miri-shards.json was added or changed against `old_shards`, or because the pinned nightly
    changed, or as the canary when the workflow changed."""
    code, _ = code_files(graph, files, comment_only)
    crates, everything, reason = affected(graph, code, workflow_is_everything=False)
    old = {s["name"]: s for s in old_shards}
    mine = {s["name"]: s for s in shards}
    # A shard the base tip has that the pull request dropped or changed still runs with the base's definition.
    kept = [
        o if o["name"] not in mine else dict(o, name=o["name"] + BASE_DEFINITION_TAG)
        for o in (old_shards if tip_shards is None else tip_shards)
        if mine.get(o["name"]) != o
    ]
    why = {s["name"]: [] for s in shards + kept}
    rule_changed = any(
        path.startswith("tools/miri/") or path in {"scripts/ci/miri_build.py", "scripts/ci/run_miri_shard.py"}
        for path in files
    )
    for s in shards + kept:
        if s["crate"] in crates:
            why[s["name"]].append(f"{s['crate']} is affected ({reason})")
        elif s in kept and s["crate"] not in graph.dirs:
            why[s["name"]].append(f"{s['crate']} is not in the workspace any more: the base's shard must still pass")
        if SHARDS_FILE in files and s in kept:
            why[s["name"]].append("the base definition changed or was removed")
        if TOOLCHAIN_FILE in files:
            why[s["name"]].append(f"{TOOLCHAIN_FILE} changed: the nightly changes Miri's results")
    for s in shards:
        if SHARDS_FILE in files and old.get(s["name"]) != s:
            why[s["name"]].append("the shard is new or changed in " + SHARDS_FILE)
        if rule_changed:
            why[s["name"]].append("the Bazel Miri rule or shard tooling changed")
    changed_workflows = [w for w in CI_WORKFLOWS if w in files]
    if changed_workflows:
        canary = [s for s in shards if s.get("canary")]
        if canary:
            names = " and ".join(changed_workflows)
            why[canary[0]["name"]].append(f"canary: {names} changed, so Miri's wiring is exercised")
    return [(s, "; ".join(why[s["name"]])) for s in shards + kept if why[s["name"]]]


def miri_everything(shards, reason):
    """Every shard, for the same `reason`."""
    return [(s, reason) for s in shards]


# Miri runs the seeds of one job on one thread each (RAYON_NUM_THREADS does not limit it), so a job's seeds are the
# cores it uses: a shard with more seeds than this is split into jobs that each take a part of the range.
SEEDS_PER_JOB = 8
# The memory a Miri job asks for when its shard does not say (`"mem"`): the peak of a job measured at 0.5 GB and of
# eight seeds at 1 GB, with a margin.
MIRI_MEM = "2G"
# The minimum covers cold sysroot setup and the Bazel server.
MIRI_BAZEL_MIN_MEM_MIB = 4096
# Leaks are ignored: the lock-free sources park frames on purpose. (Running the tests one at a time made no difference
# to the time: Miri interleaves a process's threads on one core either way.)
MIRIFLAGS = "-Zmiri-ignore-leaks"


def seed_ranges(seeds):
    """`[(from, to)]`: `seeds` seeds in as few jobs of at most SEEDS_PER_JOB as are needed, of equal size."""
    jobs = -(-seeds // SEEDS_PER_JOB)
    size = -(-seeds // jobs)
    return [(lo, min(lo + size, seeds)) for lo in range(0, seeds, size)]


def miri_memory_mib(size):
    return int(size[:-1]) * (1024 if size.endswith("G") else 1)


def miri_matrix(selection):
    """The matrix for the Miri jobs: one entry per selected (shard, why) and seed range."""
    include = []
    for s, why in selection:
        ranges = seed_ranges(s["seeds"])
        memory = s.get("mem", MIRI_MEM)
        bazel_memory = max(MIRI_BAZEL_MIN_MEM_MIB, miri_memory_mib(memory))
        for lo, hi in ranges:
            include.append({
                "name": s["name"] if len(ranges) == 1 else f"{s['name']} (seeds {lo}..{hi})",
                "seeds": hi - lo,
                "seed_range": f"{lo}..{hi}",
                "miriflags": f"-Zmiri-many-seeds={lo}..{hi} {MIRIFLAGS}",
                "cpu": hi - lo,
                "mem": memory,
                "bazel_mem": f"{bazel_memory}M",
                "commands": "\n".join(s["commands"]),
                "reason": why,
            })
    return {"include": include}


def outputs(graph, crates, everything, reason, selection=(), lint=()):
    names = sorted(crates)
    packages = " ".join(f"-p {n}" for n in names)
    out = {
        "any": str(bool(names)).lower(),
        "everything": str(everything).lower(),
        "args": "--workspace" if everything else packages,
        "packages": packages,
        "crates": " ".join(names),
    }
    lint_names = sorted(lint)
    out["lint_any"] = str(bool(lint_names)).lower()
    out["lint_packages"] = " ".join(f"-p {n}" for n in lint_names)
    out["lint_crates"] = " ".join(lint_names)
    for n in sorted(graph.dirs):
        out[n.replace("-", "_")] = str(n in crates).lower()
    matrix = miri_matrix(selection)
    out["miri"] = str(bool(matrix["include"])).lower()
    out["miri_matrix"] = json.dumps(matrix, separators=(",", ":"))
    out["miri_reasons"] = " | ".join(f"{e['name']}: {e['reason']}" for e in matrix["include"])
    out["reason"] = reason
    return out


def changed_files(root, base, head, three_dot):
    span = f"{base}{'...' if three_dot else '..'}{head}"
    out = subprocess.run([GIT, "diff", "--name-only", "--no-renames", span], cwd=root, check=True, capture_output=True, text=True).stdout
    return [line for line in out.splitlines() if line]


def shards_at(root, base, head, three_dot):
    """The shard list as the base of the diff has it (the merge base for `three_dot`); empty if it had none."""
    rev = base
    if three_dot:
        rev = subprocess.run(
            [GIT, "merge-base", base, head], cwd=root, check=True, capture_output=True, text=True
        ).stdout.strip()
    shown = subprocess.run([GIT, "show", f"{rev}:{SHARDS_FILE}"], cwd=root, capture_output=True, text=True)
    return json.loads(shown.stdout) if shown.returncode == 0 else []


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
    ap.add_argument("--base")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--merge-base", action="store_true")
    ap.add_argument("--files", nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--miri-shards", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "miri-shards.json"))
    ap.add_argument("--github-output")
    args = ap.parse_args(argv)
    root = os.path.realpath(args.root)

    with open(args.miri_shards) as f:
        shards = json.load(f)
    for problem in shard_problems(shards):
        ap.error(f"{args.miri_shards}: {problem}")

    graph = Graph.load(root)
    unknown = {s["crate"] for s in shards} - set(graph.dirs)
    if unknown:
        ap.error(f"{args.miri_shards} names crates that are not in the workspace: {sorted(unknown)}")
    files, old_shards, tip_shards, quiet, lint = None, [], None, frozenset(), frozenset()
    if args.all:
        crates, everything, reason = set(graph.dirs), True, "everything was asked for"
        selection = miri_everything(shards, reason)
    else:
        files = args.files
        if files is None:
            if not args.base:
                ap.error("give --base, --files or --all")
            try:
                files = changed_files(root, args.base, args.head, args.merge_base)
                old_shards = shards_at(root, args.base, args.head, args.merge_base)
                tip_shards = shards_at(root, args.base, args.head, False)
                quiet = comment_only_files(root, args.base, args.head, args.merge_base, files)
            except subprocess.CalledProcessError as e:
                print(f"cannot diff {args.base}..{args.head}: {e.stderr.strip()}", file=sys.stderr)
                files = None
        if files is None:
            crates, everything, reason = set(graph.dirs), True, "the diff could not be computed"
            selection = miri_everything(shards, reason)
        else:
            crates, everything, reason, lint = classify(graph, files, quiet)
            selection = miri_selection(graph, files, shards, old_shards, quiet, tip_shards)
    out = outputs(graph, crates, everything, reason, selection, lint)
    lines = [f"{k}={v}" for k, v in out.items()]
    print("\n".join(lines))
    for shard, why in selection:
        print(f"miri shard {shard['name']}: {why}", file=sys.stderr)
    if args.github_output:
        with open(args.github_output, "a") as f:
            f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
