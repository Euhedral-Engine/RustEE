#!/usr/bin/env python3
"""Render and publish the progressive-disclosure wiki/ tree to a flat .wiki.git repository.

Reads `wiki/` as the single source of truth and produces a standalone flat wiki directory
compatible with both Gitea Wiki and GitHub Wiki:
  - `wiki/INDEX.md` -> `Home.md`
  - `_Sidebar.md` generated from the `wiki/` directory hierarchy in `INDEX.md` link order
  - Every other `wiki/**/*.md` -> unambiguous hyphenated page name (for example,
    `wiki/using/INDEX.md` -> `Using.md`, `wiki/using/execution-model.md` -> `Using-Execution-Model.md`,
    `wiki/internals/crates/euhedral-core/INDEX.md` -> `Internals-Crates-Euhedral-Core.md`)
  - Rewrites intra-wiki relative links to flat wiki page slugs (`Page-Name` or `Page-Name#anchor`)
    and validates target heading anchors
  - Rewrites relative links to repository files/directories outside `wiki/` against
    `--blob-base-url` / `--tree-base-url`, validating file existence and `#L..` / `#anchor` targets
  - Enforces pure ASCII on all inputs and outputs

Usage examples:
  # Dry-run validation against GitHub blob URLs (writes nothing):
  python3 scripts/ci/publish_wiki.py --target github --dry-run

  # Render flat wiki files into an output directory:
  python3 scripts/ci/publish_wiki.py --target gitea --output-dir target/wiki-gitea

  # Sync to a .wiki.git remote (stages in a temp clone; pass --push to push):
  python3 scripts/ci/publish_wiki.py --target gitea --init-gitea-wiki --push
"""

from __future__ import annotations

import argparse
import base64
import dataclasses
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]

TARGETS = ("gitea", "github")

RESERVED_WIKI_SLUGS = frozenset({"_sidebar", "_footer", "_header"})

FENCE_OPEN_RE = re.compile(r"^\s*(`{3,}|~{3,})")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$")
REF_DEF_RE = re.compile(r"^(\s{0,3}\[([^\]]+)\]:\s*)(\S+)(.*)$")
LINE_FRAGMENT_RE = re.compile(r"^L([1-9]\d*)(?:-L?([1-9]\d*))?$")
SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")

SHORT_PILLAR_TITLES: dict[str, str] = {
    "using": "Using",
    "optimizing": "Optimizing Performance",
    "internals": "Internals",
}

COLLAPSIBLE_PILLARS: frozenset[str] = frozenset({"optimizing", "internals"})

ACRONYM_WORDS: dict[str, str] = {
    "and": "&",
    "api": "API",
    "ci": "CI",
    "cpu": "CPU",
    "cuda": "CUDA",
    "dma": "DMA",
    "dns": "DNS",
    "gpu": "GPU",
    "hol": "HOL",
    "http": "HTTP",
    "io": "I/O",
    "ktls": "kTLS",
    "numa": "NUMA",
    "pgo": "PGO",
    "smt": "SMT",
    "tls": "TLS",
}

SIDEBAR_LABELS: dict[str, str] = {
    # Using
    "using/end-to-end-wiring.md": "End-to-End Wiring",
    "using/execution-model.md": "Execution Model",
    "using/frames-and-lattice.md": "Frames & Lattice",
    "using/dataflow": "Dataflow",
    "using/dataflow/completions-and-sequencing.md": "Completions & Sequencing",
    "using/dataflow/lakes-and-lanes.md": "Lakes & Lanes",
    "using/dataflow/stage-graphs.md": "Stage Graphs",
    "using/io-and-networking": "I/O & Networking",
    "using/io-and-networking/async-io.md": "Async I/O",
    "using/io-and-networking/http-server.md": "HTTP Server",
    "using/io-and-networking/http-client-and-dns.md": "HTTP Client & DNS",
    "using/memory-and-gpu": "Memory & GPU",
    "using/memory-and-gpu/memory-planning.md": "Memory Planning",
    "using/memory-and-gpu/gpu-streams-and-kernels.md": "Streams & Kernels",
    "using/memory-and-gpu/device-lifecycle-and-testing.md": "Lifecycle & Testing",
    # Optimizing
    "optimizing/locality-and-sharding.md": "Locality & Sharding",
    "optimizing/batching-and-hol-blocking.md": "Batching & HOL",
    "optimizing/zero-allocation-steady-state.md": "Zero Allocation",
    "optimizing/io-and-network-offloads.md": "I/O & Net Offloads",
    "optimizing/gpu-and-memory-transfers.md": "GPU & DMA",
    "optimizing/idling-and-power.md": "Idling & Power",
    "optimizing/observability-and-builds.md": "Metrics & Builds",
    # Internals
    "internals/architecture": "Architecture",
    "internals/architecture/layering-and-dependencies.md": "Layering",
    "internals/architecture/standing-contracts.md": "Standing Contracts",
    "internals/concurrency": "Concurrency",
    "internals/concurrency/lock-policy-and-hot-scope.md": "Lock Policy",
    "internals/concurrency/synchronization-primitives.md": "Sync Primitives",
    "internals/concurrency/cells-and-views.md": "Cells & Views",
    "internals/build-and-testing": "Build & Testing",
    "internals/build-and-testing/cargo-and-bazel.md": "Cargo & Bazel",
    "internals/build-and-testing/deterministic-testing.md": "Deterministic Tests",
    "internals/build-and-testing/benchmarks-and-profiling.md": "Benchmarks",
    "internals/crates": "Crates",
}


class WikiPublishError(Exception):
    """Raised when wiki validation, link rewriting, or remote sync fails."""

    def __init__(self, errors: list[str]) -> None:
        self.errors = list(errors)
        super().__init__("\n".join(self.errors))


@dataclasses.dataclass(frozen=True)
class SourcePage:
    rel_wiki: str
    abs_path: pathlib.Path
    slug: str
    out_filename: str
    title: str
    headings: frozenset[str]
    text: str


def check_ascii_bytes(raw: bytes, label: str) -> list[str]:
    """Return errors for any non-ASCII byte (>= 128) in `raw`."""
    errors: list[str] = []
    line_no = 1
    col_no = 1
    for byte in raw:
        if byte == 0x0A:
            line_no += 1
            col_no = 1
            continue
        if byte >= 128:
            errors.append(f"{label}:{line_no}:{col_no}: non-ASCII byte 0x{byte:02x}")
            if len(errors) >= 20:
                errors.append(f"{label}: truncated after 20 non-ASCII byte errors")
                break
        col_no += 1
    return errors


def update_fence(line: str, active_fence: str | None) -> tuple[str | None, bool]:
    """Track CommonMark backtick and tilde code fences."""
    stripped = line.strip()
    if active_fence is not None:
        if len(stripped) >= len(active_fence) and set(stripped) == {active_fence[0]}:
            return None, True
        return active_fence, False
    match = FENCE_OPEN_RE.match(line)
    if match:
        marker = match.group(1)
        if marker[0] == "`" and "`" in line[match.end() :]:
            return None, False
        return marker, True
    return None, False


def gfm_base_slug(heading: str) -> str:
    """Compute the base GFM anchor slug for a Markdown heading."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    text = text.replace("`", "").replace("*", "")
    text = text.strip().lower()
    text = re.sub(r"[^a-z0-9 _-]", "", text)
    return text.replace(" ", "-")


def extract_headings_and_title(text: str) -> tuple[str, frozenset[str]]:
    """Extract `(first_h1_title, all_gfm_heading_slugs)` ignoring fenced blocks."""
    first_h1 = ""
    slug_counts: dict[str, int] = {}
    slugs: set[str] = set()
    active_fence: str | None = None
    for line in text.splitlines():
        active_fence, is_fence = update_fence(line, active_fence)
        if is_fence or active_fence is not None:
            continue
        match = HEADING_RE.match(line)
        if not match:
            continue
        hashes, raw_heading = match.group(1), match.group(2).strip()
        raw_heading = re.sub(r"\s+#+\s*$", "", raw_heading).strip()
        if len(hashes) == 1 and not first_h1:
            first_h1 = raw_heading
        base = gfm_base_slug(raw_heading)
        if not base:
            continue
        seen = slug_counts.get(base, 0)
        slug_counts[base] = seen + 1
        slugs.add(base if seen == 0 else f"{base}-{seen}")
    return first_h1, frozenset(slugs)


def wiki_slug_for_rel_path(rel_wiki: str) -> str:
    """Map a `wiki/`-relative POSIX `.md` path to a flat wiki page slug."""
    if rel_wiki == "INDEX.md":
        return "Home"
    parts = rel_wiki.split("/")
    if parts[-1] == "INDEX.md":
        parts = parts[:-1]
    elif parts[-1].endswith(".md"):
        parts[-1] = parts[-1][:-3]
    else:
        raise ValueError(f"expected .md path, got {rel_wiki!r}")

    words: list[str] = []
    for segment in parts:
        seg_words = [w for w in re.split(r"[-_]+", segment) if w]
        if not seg_words or any(not w.isalnum() for w in seg_words):
            raise ValueError(
                f"wiki/{rel_wiki}: path segment {segment!r} must contain ASCII alphanumeric words"
            )
        for word in seg_words:
            words.append(word[0].upper() + word[1:].lower())
    if not words:
        raise ValueError(f"wiki/{rel_wiki}: produced empty wiki slug")
    return "-".join(words)


def derive_tree_base_url(blob_base_url: str, tree_base_url: str | None) -> str:
    """Derive directory view base URL when `--tree-base-url` is omitted."""
    if tree_base_url:
        return tree_base_url.rstrip("/")
    clean = blob_base_url.rstrip("/")
    if "/blob/" in clean:
        prefix, suffix = clean.rsplit("/blob/", 1)
        return f"{prefix}/tree/{suffix}"
    return clean


def iter_inline_links(line: str):
    """Yield `(start, end, bang, label, raw_target_and_title)` outside inline code spans."""
    i = 0
    n = len(line)
    while i < n:
        if line[i] == "\\":
            i += 2
            continue
        if line[i] == "`":
            j = i
            while j < n and line[j] == "`":
                j += 1
            ticks = j - i
            close = line.find("`" * ticks, j)
            if close != -1:
                i = close + ticks
                continue
            i = j
            continue

        start = i
        bang = ""
        if line[i] == "!" and i + 1 < n and line[i + 1] == "[":
            bang = "!"
            bracket_open = i + 1
        elif line[i] == "[":
            bracket_open = i
        else:
            i += 1
            continue

        j = bracket_open + 1
        while j < n:
            if line[j] == "\\":
                j += 2
                continue
            if line[j] == "`":
                k = j
                while k < n and line[k] == "`":
                    k += 1
                ticks = k - j
                close = line.find("`" * ticks, k)
                if close != -1:
                    j = close + ticks
                    continue
                j = k
                continue
            if line[j] == "]":
                break
            j += 1

        if j < n and line[j] == "]" and j + 1 < n and line[j + 1] == "(":
            k = j + 2
            depth = 1
            in_quotes: str | None = None
            while k < n and depth > 0:
                ch = line[k]
                if ch == "\\":
                    k += 2
                    continue
                if in_quotes is not None:
                    if ch == in_quotes:
                        in_quotes = None
                elif ch in ('"', "'"):
                    in_quotes = ch
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            if depth == 0:
                label = line[bracket_open + 1 : j]
                inner = line[j + 2 : k]
                yield (start, k + 1, bang, label, inner)
                i = k + 1
                continue
        i = bracket_open + 1


def split_target_and_title(inner: str) -> tuple[str, str]:
    """Split `(url "optional title")` into `(url, trailing_title_with_leading_space)`."""
    stripped = inner.strip()
    if not stripped:
        return "", ""
    if stripped.startswith("<") and ">" in stripped:
        end = stripped.index(">")
        return stripped[1:end].strip(), stripped[end + 1 :]
    match = re.match(r"^(\S+)(\s+[\"'(\[].*)?$", stripped)
    if match:
        return match.group(1), match.group(2) or ""
    return stripped, ""


def sidebar_label_for_entry(rel_entry: str) -> str:
    """Return a concise 1-3 word sidebar label for a `wiki/`-relative file or directory."""
    if rel_entry in SIDEBAR_LABELS:
        return SIDEBAR_LABELS[rel_entry]
    name = rel_entry.rsplit("/", 1)[-1]
    if name.endswith(".md"):
        name = name[:-3]
    if rel_entry.startswith("internals/crates/") and name.startswith("euhedral-"):
        return name[len("euhedral-") :]
    words = [w for w in re.split(r"[-_]+", name) if w]
    formatted = [ACRONYM_WORDS.get(w.lower(), w.capitalize()) for w in words]
    return " ".join(formatted) or name


def _index_child_order(
    index_page: SourcePage,
    wiki_root: pathlib.Path,
) -> list[str]:
    """Return ordered child names (file stems or subdir names) linked from `index_page`."""
    order: list[str] = []
    seen: set[str] = set()
    dir_path = index_page.abs_path.parent
    active_fence: str | None = None
    for line in index_page.text.splitlines():
        active_fence, is_fence = update_fence(line, active_fence)
        if is_fence or active_fence is not None:
            continue
        for _s, _e, _bang, _label, inner in iter_inline_links(line):
            url, _title = split_target_and_title(inner)
            if not url or url.startswith("#") or SCHEME_RE.match(url):
                continue
            path_part = url.split("#", 1)[0]
            if not path_part:
                continue
            resolved = (dir_path / path_part).resolve()
            try:
                rel_to_dir = resolved.relative_to(dir_path.resolve()).as_posix()
            except ValueError:
                continue
            if not rel_to_dir or rel_to_dir == "INDEX.md":
                continue
            top_child = rel_to_dir.split("/", 1)[0]
            if (dir_path / top_child).resolve().parent == dir_path.resolve() and top_child not in seen:
                # Verify it is within wiki_root.
                if (dir_path / top_child).resolve().is_relative_to(wiki_root.resolve()):
                    seen.add(top_child)
                    order.append(top_child)
    return order


def build_sidebar(pages_by_rel: dict[str, SourcePage], wiki_root: pathlib.Path) -> str:
    """Generate a compact `_Sidebar.md` using short labels and collapsible `<details>` groups."""
    lines: list[str] = ["**[Home](Home)**"]

    def ordered_entries(rel_dir: str) -> list[str]:
        dir_abs = wiki_root if not rel_dir else wiki_root / rel_dir
        idx_key = "INDEX.md" if not rel_dir else f"{rel_dir}/INDEX.md"
        preferred = _index_child_order(pages_by_rel[idx_key], wiki_root) if idx_key in pages_by_rel else []

        actual: list[str] = []
        for entry in sorted(dir_abs.iterdir(), key=lambda p: p.name):
            if entry.name == "INDEX.md" or entry.name.startswith("."):
                continue
            if entry.is_dir():
                sub_rel = entry.name if not rel_dir else f"{rel_dir}/{entry.name}"
                if f"{sub_rel}/INDEX.md" in pages_by_rel:
                    actual.append(entry.name)
            elif entry.is_file() and entry.suffix == ".md":
                actual.append(entry.name)

        actual_set = set(actual)
        ordered = [name for name in preferred if name in actual_set]
        ordered_set = set(ordered)
        for name in actual:
            if name not in ordered_set:
                ordered.append(name)
        return ordered

    def append_section_details(sec_rel: str) -> None:
        sec_idx = pages_by_rel[f"{sec_rel}/INDEX.md"]
        sec_title = sidebar_label_for_entry(sec_rel)
        if lines and lines[-1] != "":
            lines.append("")
        lines.append("<details>")
        lines.append(f"<summary><b>{sec_title}</b></summary>")
        lines.append("")
        lines.append(f"- [Overview]({sec_idx.slug})")
        for leaf_entry in ordered_entries(sec_rel):
            leaf_rel = f"{sec_rel}/{leaf_entry}"
            leaf_path = wiki_root / leaf_rel
            leaf_page = (
                pages_by_rel[leaf_rel]
                if leaf_path.is_file()
                else pages_by_rel[f"{leaf_rel}/INDEX.md"]
            )
            lines.append(f"- [{sidebar_label_for_entry(leaf_rel)}]({leaf_page.slug})")
        lines.append("")
        lines.append("</details>")

    def append_pillar_children(top_entry: str) -> None:
        for sec_entry in ordered_entries(top_entry):
            sec_rel = f"{top_entry}/{sec_entry}"
            sec_path = wiki_root / sec_rel
            if sec_path.is_file():
                page = pages_by_rel[sec_rel]
                if lines and lines[-1] == "</details>":
                    lines.append("")
                lines.append(f"- [{sidebar_label_for_entry(sec_rel)}]({page.slug})")
            else:
                append_section_details(sec_rel)

    for top_entry in ordered_entries(""):
        top_path = wiki_root / top_entry
        if top_path.is_file():
            page = pages_by_rel[top_entry]
            if lines and lines[-1] == "</details>":
                lines.append("")
            lines.append(f"- [{sidebar_label_for_entry(top_entry)}]({page.slug})")
            continue

        pillar_idx = pages_by_rel[f"{top_entry}/INDEX.md"]
        pillar_title = SHORT_PILLAR_TITLES.get(top_entry, sidebar_label_for_entry(top_entry))
        if top_entry in COLLAPSIBLE_PILLARS:
            if lines and lines[-1] != "":
                lines.append("")
            lines.append("<details>")
            lines.append(f"<summary><b>{pillar_title}</b></summary>")
            lines.append("")
            lines.append(f"- [Overview]({pillar_idx.slug})")
            append_pillar_children(top_entry)
            if lines[-1] != "":
                lines.append("")
            lines.append("</details>")
        else:
            lines.append("")
            lines.append(f"### [{pillar_title}]({pillar_idx.slug})")
            append_pillar_children(top_entry)

    return "\n".join(lines) + "\n"


def load_source_pages(wiki_root: pathlib.Path, errors: list[str]) -> dict[str, SourcePage]:
    """Scan `wiki_root`, validate files/ASCII/collisions, and return `{rel_wiki: SourcePage}`."""
    if not wiki_root.is_dir():
        errors.append(f"{wiki_root}: wiki directory does not exist")
        return {}

    pages_by_rel: dict[str, SourcePage] = {}
    slug_owners: dict[str, str] = {}

    for dirpath, dirnames, filenames in os.walk(wiki_root):
        dirnames.sort()
        rel_dir = pathlib.Path(dirpath).relative_to(wiki_root).as_posix()
        rel_dir = "" if rel_dir == "." else rel_dir

        for dname in list(dirnames):
            if dname.startswith("."):
                sub_rel = dname if not rel_dir else f"{rel_dir}/{dname}"
                errors.append(f"wiki/{sub_rel}: hidden directories are not allowed in wiki/")
                dirnames.remove(dname)

        has_md = any(fn.endswith(".md") for fn in filenames)
        if has_md and "INDEX.md" not in filenames:
            loc = "wiki" if not rel_dir else f"wiki/{rel_dir}"
            errors.append(f"{loc}: directory is missing INDEX.md")

        for fname in sorted(filenames):
            abs_path = pathlib.Path(dirpath) / fname
            rel_wiki = fname if not rel_dir else f"{rel_dir}/{fname}"
            rel_label = f"wiki/{rel_wiki}"

            if abs_path.is_symlink() or not abs_path.is_file():
                errors.append(f"{rel_label}: symlinks and special files are not allowed")
                continue
            if fname.startswith(".") or not fname.endswith(".md"):
                errors.append(f"{rel_label}: only non-hidden .md files are allowed in wiki/")
                continue

            raw = abs_path.read_bytes()
            ascii_errs = check_ascii_bytes(raw, rel_label)
            if ascii_errs:
                errors.extend(ascii_errs)
                continue

            text = raw.decode("ascii")
            if not text.strip():
                errors.append(f"{rel_label}: markdown file is empty")
                continue

            try:
                slug = wiki_slug_for_rel_path(rel_wiki)
            except ValueError as exc:
                errors.append(str(exc))
                continue

            slug_key = slug.lower()
            if slug_key in RESERVED_WIKI_SLUGS:
                errors.append(f"{rel_label}: maps to reserved wiki page name '{slug}.md'")
                continue
            if slug_key in slug_owners:
                errors.append(
                    f"{rel_label}: flat wiki filename '{slug}.md' collides with wiki/{slug_owners[slug_key]}"
                )
                continue
            slug_owners[slug_key] = rel_wiki

            title, headings = extract_headings_and_title(text)
            if not title:
                errors.append(f"{rel_label}: missing top-level '# Heading'")

            pages_by_rel[rel_wiki] = SourcePage(
                rel_wiki=rel_wiki,
                abs_path=abs_path,
                slug=slug,
                out_filename=f"{slug}.md",
                title=title or slug,
                headings=headings,
                text=text,
            )

    if "INDEX.md" not in pages_by_rel and not any("INDEX.md" in e for e in errors):
        errors.append("wiki/INDEX.md: root INDEX.md is missing")

    return pages_by_rel


def render_wiki_tree(
    repo_root: pathlib.Path,
    blob_base_url: str,
    tree_base_url: str | None = None,
    raw_base_url: str | None = None,
) -> dict[str, str]:
    """Validate and render `repo_root / 'wiki'` into `{flat_filename: ascii_markdown_text}`.

    Raises `WikiPublishError` if any input file, link, anchor, or output byte is invalid.
    """
    repo_root = repo_root.resolve()
    wiki_root = (repo_root / "wiki").resolve()
    clean_blob = blob_base_url.rstrip("/")
    if not clean_blob:
        raise WikiPublishError(["--blob-base-url must not be empty"])
    clean_tree = derive_tree_base_url(clean_blob, tree_base_url)
    clean_raw = raw_base_url.rstrip("/") if raw_base_url else None

    errors: list[str] = []
    pages_by_rel = load_source_pages(wiki_root, errors)
    if errors:
        raise WikiPublishError(errors)

    pages_by_abs: dict[pathlib.Path, SourcePage] = {
        page.abs_path.resolve(): page for page in pages_by_rel.values()
    }
    repo_file_lines_cache: dict[pathlib.Path, int] = {}
    repo_md_headings_cache: dict[pathlib.Path, frozenset[str]] = {}

    def file_line_count(path: pathlib.Path) -> int:
        if path not in repo_file_lines_cache:
            with path.open("rb") as fh:
                data = fh.read()
            if not data:
                repo_file_lines_cache[path] = 0
            else:
                lines = data.count(b"\n")
                if not data.endswith(b"\n"):
                    lines += 1
                repo_file_lines_cache[path] = lines
        return repo_file_lines_cache[path]

    def repo_md_headings(path: pathlib.Path) -> frozenset[str]:
        if path not in repo_md_headings_cache:
            content = path.read_text(encoding="utf-8", errors="replace")
            _, slugs = extract_headings_and_title(content)
            repo_md_headings_cache[path] = slugs
        return repo_md_headings_cache[path]

    def rewrite_url(
        page: SourcePage,
        line_no: int,
        raw_url: str,
        is_image: bool,
    ) -> tuple[str, str | None]:
        """Return `(rewritten_url, replacement_slug_if_wiki_page)` and record any errors."""
        loc = f"wiki/{page.rel_wiki}:{line_no}"
        if not raw_url:
            errors.append(f"{loc}: empty link target")
            return raw_url, None

        if SCHEME_RE.match(raw_url):
            lower = raw_url.lower()
            if lower.startswith(("http://", "https://", "mailto:")):
                return raw_url, None
            errors.append(f"{loc}: unsupported URI scheme in link target '{raw_url}'")
            return raw_url, None

        if raw_url.startswith("/"):
            errors.append(f"{loc}: absolute path link '{raw_url}' is forbidden; use relative paths")
            return raw_url, None

        if "#" in raw_url:
            path_part, fragment = raw_url.split("#", 1)
            if not fragment:
                errors.append(f"{loc}: empty '#anchor' fragment in '{raw_url}'")
                return raw_url, None
        else:
            path_part, fragment = raw_url, None

        if path_part == "":
            # Intra-page `#anchor` link.
            if is_image:
                errors.append(f"{loc}: image target '{raw_url}' cannot be a '#anchor'")
                return raw_url, None
            assert fragment is not None
            if fragment not in page.headings:
                errors.append(
                    f"{loc}: broken self-anchor '#{fragment}' (available: {sorted(page.headings)})"
                )
            return f"#{fragment}", None

        unquoted_path = urllib.parse.unquote(path_part)
        resolved = (page.abs_path.parent / unquoted_path).resolve()
        if not resolved.is_relative_to(repo_root):
            errors.append(f"{loc}: relative link '{raw_url}' escapes repository root")
            return raw_url, None
        if not resolved.exists():
            errors.append(f"{loc}: broken relative link '{raw_url}' (resolved missing path)")
            return raw_url, None

        if resolved == wiki_root or resolved.is_relative_to(wiki_root):
            target_path = resolved / "INDEX.md" if resolved.is_dir() else resolved
            target_page = pages_by_abs.get(target_path.resolve())
            if target_page is None:
                errors.append(
                    f"{loc}: wiki link '{raw_url}' does not resolve to a valid wiki markdown page"
                )
                return raw_url, None
            if is_image:
                errors.append(f"{loc}: image syntax cannot target wiki markdown page '{raw_url}'")
                return raw_url, None
            if fragment is not None and fragment not in target_page.headings:
                errors.append(
                    f"{loc}: broken anchor '#{fragment}' on wiki/{target_page.rel_wiki} "
                    f"(available: {sorted(target_page.headings)})"
                )
                return raw_url, None
            dest = f"{target_page.slug}#{fragment}" if fragment else target_page.slug
            return dest, target_page.slug

        # Target lives inside the repository outside `wiki/`.
        rel_repo = resolved.relative_to(repo_root).as_posix()
        quoted_rel = "/".join(urllib.parse.quote(seg) for seg in rel_repo.split("/"))

        if resolved.is_dir():
            if is_image:
                errors.append(f"{loc}: image link '{raw_url}' cannot target a directory")
                return raw_url, None
            suffix = f"#{fragment}" if fragment else ""
            return f"{clean_tree}/{quoted_rel}{suffix}", None

        # Regular repository file outside `wiki/`.
        if fragment is not None:
            line_match = LINE_FRAGMENT_RE.match(fragment)
            if line_match:
                start_ln = int(line_match.group(1))
                end_ln = int(line_match.group(2)) if line_match.group(2) else start_ln
                n_lines = file_line_count(resolved)
                if start_ln > end_ln or end_ln > n_lines:
                    errors.append(
                        f"{loc}: line anchor '#{fragment}' on {rel_repo} out of bounds (1..{n_lines})"
                    )
            elif resolved.suffix.lower() == ".md":
                md_slugs = repo_md_headings(resolved)
                if fragment not in md_slugs:
                    errors.append(
                        f"{loc}: broken heading anchor '#{fragment}' on {rel_repo}"
                    )

        if is_image:
            if clean_raw is None:
                errors.append(
                    f"{loc}: image '{raw_url}' references repo file '{rel_repo}' without --raw-base-url"
                )
                return raw_url, None
            return f"{clean_raw}/{quoted_rel}", None

        suffix = f"#{fragment}" if fragment else ""
        return f"{clean_blob}/{quoted_rel}{suffix}", None

    def rewrite_label_if_raw_path(label: str, raw_url: str, wiki_slug: str | None) -> str:
        """Replace path-literal link labels like ``[`../using/INDEX.md`]`` with the wiki slug."""
        if wiki_slug is None:
            return label
        path_only = raw_url.split("#", 1)[0]
        frag_suffix = f"#{raw_url.split('#', 1)[1]}" if "#" in raw_url else ""
        stripped = label.strip()
        if stripped.startswith("`") and stripped.endswith("`") and len(stripped) >= 2:
            inner = stripped[1:-1]
            if inner in (raw_url, path_only):
                suffix = frag_suffix if inner == raw_url else ""
                return f"`{wiki_slug}{suffix}`"
            if inner.endswith("/") and len(inner) > 1:
                return f"`{inner.rstrip('/')}`"
        elif stripped in (raw_url, path_only):
            suffix = frag_suffix if stripped == raw_url else ""
            return f"{wiki_slug}{suffix}"
        elif stripped.endswith("/") and len(stripped) > 1:
            return stripped.rstrip("/")
        return label

    rendered: dict[str, str] = {}
    for page in sorted(pages_by_rel.values(), key=lambda p: p.out_filename):
        out_lines: list[str] = []
        active_fence: str | None = None
        for line_no, line in enumerate(page.text.splitlines(), 1):
            active_fence, is_fence = update_fence(line, active_fence)
            if is_fence or active_fence is not None:
                out_lines.append(line)
                continue

            ref_match = REF_DEF_RE.match(line)
            if ref_match:
                prefix, _ref_id, raw_target, rest = ref_match.groups()
                url = raw_target[1:-1] if raw_target.startswith("<") and raw_target.endswith(">") else raw_target
                new_url, _slug = rewrite_url(page, line_no, url, is_image=False)
                out_lines.append(f"{prefix}{new_url}{rest}")
                continue

            pieces: list[str] = []
            cursor = 0
            for start, end, bang, label, inner in iter_inline_links(line):
                pieces.append(line[cursor:start])
                raw_url, title_part = split_target_and_title(inner)
                new_url, target_wiki_slug = rewrite_url(
                    page, line_no, raw_url, is_image=(bang == "!")
                )
                new_label = rewrite_label_if_raw_path(label, raw_url, target_wiki_slug)
                pieces.append(f"{bang}[{new_label}]({new_url}{title_part})")
                cursor = end
            pieces.append(line[cursor:])
            out_lines.append("".join(pieces))

        out_text = "\n".join(out_lines) + "\n"
        out_ascii_errs = check_ascii_bytes(out_text.encode("utf-8"), page.out_filename)
        errors.extend(out_ascii_errs)
        rendered[page.out_filename] = out_text

    sidebar_text = build_sidebar(pages_by_rel, wiki_root)
    errors.extend(check_ascii_bytes(sidebar_text.encode("utf-8"), "_Sidebar.md"))
    rendered["_Sidebar.md"] = sidebar_text

    if errors:
        raise WikiPublishError(errors)

    return rendered


def write_rendered_directory(rendered: dict[str, str], output_dir: pathlib.Path) -> None:
    """Write rendered `.md` files into `output_dir`, removing stale `.md` files."""
    output_dir.mkdir(parents=True, exist_ok=True)
    for existing in output_dir.iterdir():
        if existing.name == ".git":
            continue
        if existing.is_file() and existing.suffix == ".md" and existing.name not in rendered:
            existing.unlink()
    for filename, content in sorted(rendered.items()):
        (output_dir / filename).write_bytes(content.encode("ascii"))


def _git_http_env(remote_url: str, forge_token: str | None) -> dict[str, str]:
    """Build an isolated subprocess environment scoping any HTTP token strictly to `remote_url`'s origin."""
    env = dict(os.environ)
    env["GIT_TERMINAL_PROMPT"] = "0"
    if not forge_token:
        return env
    parsed = urllib.parse.urlsplit(remote_url)
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        return env
    origin = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, "", "", ""))
    basic = base64.b64encode(f"x-access-token:{forge_token}".encode("ascii")).decode("ascii")
    env["GIT_CONFIG_COUNT"] = "2"
    env["GIT_CONFIG_KEY_0"] = f"http.{origin}/.extraHeader"
    env["GIT_CONFIG_VALUE_0"] = f"Authorization: Basic {basic}"
    env["GIT_CONFIG_KEY_1"] = "http.followRedirects"
    env["GIT_CONFIG_VALUE_1"] = "false"
    return env


def _redact_url(url: str) -> str:
    parsed = urllib.parse.urlsplit(url)
    if not parsed.scheme or not parsed.hostname:
        return url
    host = parsed.hostname + (f":{parsed.port}" if parsed.port else "")
    if parsed.username or parsed.password:
        host = f"<redacted>@{host}"
    return urllib.parse.urlunsplit((parsed.scheme, host, parsed.path, parsed.query, parsed.fragment))


def _resolve_gitea_token(remote_url: str, explicit_token: str | None) -> str | None:
    if explicit_token:
        return explicit_token
    parsed = urllib.parse.urlsplit(remote_url)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        return None
    host = parsed.hostname + (f":{parsed.port}" if parsed.port else "")
    query = f"protocol={parsed.scheme}\nhost={host}\n\n"
    proc = subprocess.run(
        ["git", "credential", "fill"],
        input=query,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    for line in proc.stdout.splitlines():
        if line.startswith("password="):
            return line.split("=", 1)[1].strip() or None
    return None


def _init_gitea_wiki_via_api(remote_url: str, home_markdown: str, token: str | None) -> None:
    """Bootstrap an uninitialized Gitea `<owner>/<repo>.wiki.git` via Gitea's REST API."""
    parsed = urllib.parse.urlsplit(remote_url)
    if parsed.scheme not in ("http", "https") or not parsed.netloc or not parsed.path.endswith(".wiki.git"):
        raise WikiPublishError(
            [f"cannot initialize non-Gitea-HTTP wiki remote {_redact_url(remote_url)} via API"]
        )
    repo_path = parsed.path[: -len(".wiki.git")].strip("/")
    origin = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, "", "", ""))
    resolved_token = _resolve_gitea_token(remote_url, token)
    if not resolved_token:
        raise WikiPublishError(
            [f"no token available to initialize Gitea wiki at {origin}/api/v1/repos/{repo_path}/wiki/new"]
        )

    payload = json.dumps(
        {
            "title": "Home",
            "content_base64": base64.b64encode(home_markdown.encode("ascii")).decode("ascii"),
            "message": "Initialize wiki",
        }
    ).encode("ascii")
    req = urllib.request.Request(
        f"{origin}/api/v1/repos/{repo_path}/wiki/new",
        data=payload,
        method="POST",
        headers={
            "Authorization": f"token {resolved_token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            resp.read()
    except urllib.error.HTTPError as exc:
        if exc.code == 409:
            return
        raise WikiPublishError(
            [f"Gitea wiki API initialization failed with HTTP {exc.code} for {repo_path}"]
        ) from exc
    except urllib.error.URLError as exc:
        raise WikiPublishError(
            [f"Gitea wiki API initialization failed for {repo_path}: {exc.reason}"]
        ) from exc


def sync_to_wiki_remote(
    rendered: dict[str, str],
    remote_url: str,
    *,
    push: bool,
    source_sha: str | None = None,
    forge_token: str | None = None,
    init_gitea_wiki: bool = False,
    author_name: str = "euhedral-bot",
    author_email: str = "bot@euhedral.local",
) -> dict[str, object]:
    """Stage `rendered` against `remote_url` in a temporary clone, pushing iff `push=True`."""
    safe_remote = _redact_url(remote_url)
    env = _git_http_env(remote_url, forge_token)

    ls_proc = subprocess.run(
        ["git", "ls-remote", "--symref", remote_url, "HEAD"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if ls_proc.returncode != 0:
        stderr_clean = ls_proc.stderr.strip()
        if init_gitea_wiki and "wiki doesn't exist" in stderr_clean.lower():
            _init_gitea_wiki_via_api(remote_url, rendered["Home.md"], forge_token)
            ls_proc = subprocess.run(
                ["git", "ls-remote", "--symref", remote_url, "HEAD"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
        if ls_proc.returncode != 0:
            raise WikiPublishError(
                [
                    f"cannot access wiki remote {safe_remote}: {ls_proc.stderr.strip() or 'ls-remote failed'} "
                    "(ensure Wikis are enabled in repository settings and initialized with a first page)"
                ]
            )

    default_branch = "master"
    has_remote_head = False
    for line in ls_proc.stdout.splitlines():
        if line.startswith("ref: refs/heads/") and line.endswith("\tHEAD"):
            default_branch = line[len("ref: refs/heads/") : -len("\tHEAD")]
        elif line.endswith("\tHEAD"):
            has_remote_head = True

    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        subprocess.run(["git", "init", "-q", "."], cwd=work, env=env, check=True)
        if has_remote_head:
            subprocess.run(
                ["git", "fetch", "-q", "--depth", "1", remote_url, f"refs/heads/{default_branch}"],
                cwd=work,
                env=env,
                check=True,
            )
            subprocess.run(
                ["git", "checkout", "-q", "-B", default_branch, "FETCH_HEAD"],
                cwd=work,
                env=env,
                check=True,
            )
            # Remove any tracked files that are no longer in `rendered`.
            tracked = subprocess.run(
                ["git", "ls-files", "-z"],
                cwd=work,
                env=env,
                capture_output=True,
                check=True,
            ).stdout.split(b"\0")
            for raw_rel in tracked:
                if not raw_rel:
                    continue
                rel_name = raw_rel.decode("utf-8", errors="surrogateescape")
                if rel_name not in rendered:
                    target = work / rel_name
                    if target.exists() or target.is_symlink():
                        target.unlink()
        else:
            subprocess.run(
                ["git", "checkout", "-q", "--orphan", default_branch],
                cwd=work,
                env=env,
                check=True,
            )

        write_rendered_directory(rendered, work)
        subprocess.run(["git", "add", "-A"], cwd=work, env=env, check=True)
        status_lines = [
            ln
            for ln in subprocess.run(
                ["git", "status", "--porcelain"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.splitlines()
            if ln.strip()
        ]

        if not status_lines:
            return {
                "remote": safe_remote,
                "branch": default_branch,
                "changed": 0,
                "pushed": False,
                "pages": len(rendered),
            }

        msg = f"Sync wiki from {source_sha[:12]}" if source_sha else "Sync wiki"
        commit_env = dict(
            env,
            GIT_AUTHOR_NAME=author_name,
            GIT_AUTHOR_EMAIL=author_email,
            GIT_COMMITTER_NAME=author_name,
            GIT_COMMITTER_EMAIL=author_email,
        )
        subprocess.run(
            ["git", "commit", "-q", "-m", msg],
            cwd=work,
            env=commit_env,
            check=True,
        )

        if push:
            push_proc = subprocess.run(
                ["git", "push", "-q", remote_url, f"HEAD:refs/heads/{default_branch}"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if push_proc.returncode != 0:
                raise WikiPublishError(
                    [f"git push to {safe_remote} ({default_branch}) failed: {push_proc.stderr.strip()}"]
                )

        return {
            "remote": safe_remote,
            "branch": default_branch,
            "changed": len(status_lines),
            "pushed": push,
            "pages": len(rendered),
        }


def _resolve_target_urls(repo_root: pathlib.Path, target: str, branch: str = "main") -> dict[str, str]:
    """Derive default `(blob_base_url, tree_base_url, remote_url)` from git remotes or fallbacks."""
    remote_name = "gitea" if target == "gitea" else "origin"
    proc = subprocess.run(
        ["git", "remote", "get-url", remote_name],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    raw = proc.stdout.strip() if proc.returncode == 0 else ""

    if target == "gitea":
        if raw.startswith(("http://", "https://")):
            parsed = urllib.parse.urlsplit(raw)
            host = parsed.hostname + (f":{parsed.port}" if parsed.port else "")
            repo_path = re.sub(r"\.git/?$", "", parsed.path).strip("/")
            base_repo = f"{parsed.scheme}://{host}/{repo_path}"
            return {
                "blob_base_url": f"{base_repo}/src/branch/{branch}",
                "tree_base_url": f"{base_repo}/src/branch/{branch}",
                "remote_url": f"{base_repo}.wiki.git",
            }
        server = (os.environ.get("GITHUB_SERVER_URL") or "").rstrip("/")
        repo_slug = os.environ.get("GITHUB_REPOSITORY") or "euhedral/RustEE"
        if server:
            return {
                "blob_base_url": f"{server}/{repo_slug}/src/branch/{branch}",
                "tree_base_url": f"{server}/{repo_slug}/src/branch/{branch}",
                "remote_url": f"{server}/{repo_slug}.wiki.git",
            }
        raise WikiPublishError(
            ["cannot infer Gitea URL: configure git remote 'gitea' or pass --blob-base-url"]
        )

    # target == "github"
    server = (os.environ.get("FORGE_URL") or os.environ.get("GITHUB_SERVER_URL") or "https://github.com").rstrip("/")
    repo_slug = os.environ.get("THIS_REPO") or os.environ.get("GITHUB_REPOSITORY") or "Euhedral-Engine/RustEE"
    has_http_token = bool(os.environ.get("FORGE_TOKEN"))
    wiki_remote = f"{server}/{repo_slug}.wiki.git" if has_http_token else f"git@github.com:{repo_slug}.wiki.git"
    if raw:
        ssh_match = re.match(r"^git@github\.com:([^/\s]+/[^/\s]+?)(?:\.git)?/?$", raw)
        https_match = re.match(r"^https://github\.com/([^/\s]+/[^/\s]+?)(?:\.git)?/?$", raw)
        if ssh_match:
            repo_slug = ssh_match.group(1)
            wiki_remote = f"{server}/{repo_slug}.wiki.git" if has_http_token else f"git@github.com:{repo_slug}.wiki.git"
        elif https_match:
            repo_slug = https_match.group(1)
            wiki_remote = f"https://github.com/{repo_slug}.wiki.git"
    return {
        "blob_base_url": f"{server}/{repo_slug}/blob/{branch}",
        "tree_base_url": f"{server}/{repo_slug}/tree/{branch}",
        "remote_url": wiki_remote,
    }


def _current_head_sha(repo_root: pathlib.Path) -> str | None:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.stdout.strip() if proc.returncode == 0 else None


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=REPO_ROOT,
        help="Repository root containing wiki/ (default: workspace root).",
    )
    parser.add_argument(
        "--target",
        choices=TARGETS,
        help="Preset configuring --blob-base-url, --tree-base-url, and default --remote-url.",
    )
    parser.add_argument(
        "--blob-base-url",
        help="Base URL for repository file links outside wiki/ (overrides --target).",
    )
    parser.add_argument(
        "--tree-base-url",
        help="Base URL for repository directory links outside wiki/ (derived from --blob-base-url if omitted).",
    )
    parser.add_argument(
        "--raw-base-url",
        help="Optional base URL for embedded images outside wiki/.",
    )
    parser.add_argument(
        "--output-dir",
        type=pathlib.Path,
        help="Write the rendered flat .wiki.git markdown files into this directory.",
    )
    parser.add_argument(
        "--remote-url",
        help="Optional .wiki.git URL to stage against (or push to with --push).",
    )
    parser.add_argument(
        "--use-target-remote",
        action="store_true",
        help="Use the preset's default .wiki.git URL when --target is set.",
    )
    parser.add_argument(
        "--source-sha",
        help="Commit SHA recorded in the wiki sync commit message (defaults to HEAD).",
    )
    parser.add_argument(
        "--init-gitea-wiki",
        action="store_true",
        help="Initialize an empty Gitea wiki via REST API if .wiki.git does not exist yet.",
    )
    parser.add_argument(
        "--push",
        action="store_true",
        help="Push staged wiki changes to --remote-url (without --push, runs in dry-run mode).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate and render in memory (and stage without pushing if --remote-url is given).",
    )
    args = parser.parse_args(argv)

    if args.push and args.dry_run:
        parser.error("--push and --dry-run are mutually exclusive")

    try:
        preset = _resolve_target_urls(args.root, args.target) if args.target else {}
        blob_base = args.blob_base_url or preset.get("blob_base_url")
        tree_base = args.tree_base_url or preset.get("tree_base_url")
        remote_url = args.remote_url or (
            preset.get("remote_url") if args.use_target_remote or args.push else None
        )

        if not blob_base:
            parser.error("provide --blob-base-url or --target {gitea,github}")
        if args.push and not remote_url:
            parser.error("--push requires --remote-url or --target {gitea,github}")

        rendered = render_wiki_tree(
            args.root,
            blob_base_url=blob_base,
            tree_base_url=tree_base,
            raw_base_url=args.raw_base_url,
        )
        if args.output_dir and not args.dry_run:
            if args.output_dir.exists() and not args.output_dir.is_dir():
                raise WikiPublishError([f"--output-dir {args.output_dir} is not a directory"])
            write_rendered_directory(rendered, args.output_dir)
            print(f"rendered {len(rendered)} wiki files to {args.output_dir}")
        elif not remote_url:
            print(f"validated {len(rendered)} wiki files (dry-run)")

        if remote_url:
            sha = args.source_sha or _current_head_sha(args.root)
            forge_token = os.environ.get("FORGE_TOKEN") or None
            summary = sync_to_wiki_remote(
                rendered,
                remote_url,
                push=bool(args.push),
                source_sha=sha,
                forge_token=forge_token,
                init_gitea_wiki=bool(args.init_gitea_wiki),
            )
            mode = "pushed" if summary["pushed"] else "staged (dry-run)"
            print(
                f"{mode}: remote={summary['remote']} branch={summary['branch']} "
                f"pages={summary['pages']} changed={summary['changed']}"
            )
    except WikiPublishError as exc:
        for err in exc.errors:
            print(f"publish_wiki: error: {err}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
