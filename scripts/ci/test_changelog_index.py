#!/usr/bin/env python3
"""Validate CHANGELOG.md index parity, anchor links, schema, and ASCII-only text.

Run directly:
    python3 scripts/ci/test_changelog_index.py
Or via unittest discovery:
    python3 -m unittest discover -s scripts/ci -p "test_*.py"
"""

import datetime
import pathlib
import re
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]

ALLOWED_LABELS = frozenset(
    {
        "breaking",
        "api",
        "behavior",
        "lock-free",
        "perf",
        "fix",
        "build",
        "ci",
        "tests",
        "docs",
    }
)
ALLOWED_IMPACTS = frozenset({"Breaking", "Behavior", "Additive", "None"})

ARCHIVE_FILENAME_RE = re.compile(r"^(\d{4})-(0[1-9]|1[0-2])\.md$")
MONTH_HEADING_RE = re.compile(r"^(\d{4})-(0[1-9]|1[0-2])$")
DATE_RE = re.compile(r"^(\d{4})-(\d{2})-(\d{2})$")
ARCHIVE_LINK_RE = re.compile(
    r"\[[^\]]+\]\((docs/changelog/(\d{4}-(?:0[1-9]|1[0-2])\.md))#([a-z0-9_-]+)\)"
)
ANY_MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
INLINE_CODE_RE = re.compile(r"(?<!`)(`+)(?!`).*?(?<!`)\1(?!`)")
FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
HEADING_DATE_RE = re.compile(r"\((\d{4}-\d{2}-\d{2})\)$")
TABLE_SEP_RE = re.compile(r"^\|(?:\s*:?-{3,}:?\s*\|)+$")


def gfm_slug(heading: str) -> str:
    """Compute the GitHub/Gitea Flavored Markdown anchor slug for a heading."""
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", heading)
    text = text.replace("`", "")
    text = text.strip().lower()
    text = re.sub(r"[^a-z0-9 _-]", "", text)
    return text.replace(" ", "-")


def _check_ascii(path: pathlib.Path, rel_label: str) -> list[str]:
    """Return errors for any non-ASCII byte (>= 128) in the given file."""
    raw = path.read_bytes()
    errors: list[str] = []
    line_no = 1
    col_no = 1
    for byte in raw:
        if byte == 0x0A:
            line_no += 1
            col_no = 1
            continue
        if byte >= 128:
            errors.append(
                f"{rel_label}:{line_no}:{col_no}: non-ASCII byte 0x{byte:02x}"
            )
            if len(errors) >= 20:
                errors.append(f"{rel_label}: truncated after 20 non-ASCII byte errors")
                break
        col_no += 1
    return errors


def _valid_date(date_str: str) -> bool:
    """Return True if date_str is a valid YYYY-MM-DD calendar date."""
    match = DATE_RE.match(date_str)
    if not match:
        return False
    year, month, day = (int(match.group(i)) for i in (1, 2, 3))
    try:
        datetime.date(year, month, day)
    except ValueError:
        return False
    return True


def _split_table_row(line: str) -> list[str]:
    """Split a Markdown table row `| a | b |` into stripped cell strings."""
    stripped = line.strip()
    if not (stripped.startswith("|") and stripped.endswith("|")):
        return []
    return [cell.strip() for cell in stripped[1:-1].split("|")]


def _update_fence(line: str, active_fence: str | None) -> tuple[str | None, bool]:
    """Track backtick and tilde fenced code blocks, returning `(next_fence, is_fence_line)`."""
    stripped = line.strip()
    if active_fence is not None:
        if len(stripped) >= len(active_fence) and set(stripped) == {active_fence[0]}:
            return None, True
        return active_fence, False
    match = FENCE_RE.match(line)
    if match:
        marker = match.group(1)
        if marker[0] == "`" and "`" in line[match.end() :]:
            return None, False
        return marker, True
    return None, False


def _parse_sections(text: str) -> list[tuple[str, int, list[tuple[int, str]]]]:
    """Split Markdown text into `(heading, heading_line, [(line_no, line), ...])` for `## ` sections."""
    sections: list[tuple[str, int, list[tuple[int, str]]]] = []
    cur_heading: str | None = None
    cur_line = 0
    cur_body: list[tuple[int, str]] = []
    active_fence: str | None = None
    for line_no, line in enumerate(text.splitlines(), 1):
        active_fence, is_fence_line = _update_fence(line, active_fence)
        if is_fence_line or active_fence is not None:
            if cur_heading is not None:
                cur_body.append((line_no, line))
            continue
        if line.startswith("## "):
            if cur_heading is not None:
                sections.append((cur_heading, cur_line, cur_body))
            cur_heading = line[3:].strip()
            cur_line = line_no
            cur_body = []
        elif cur_heading is not None:
            cur_body.append((line_no, line))
    if cur_heading is not None:
        sections.append((cur_heading, cur_line, cur_body))
    return sections


def _extract_table_rows(
    section_name: str,
    body_lines: list[tuple[int, str]],
    expected_cols: int,
    errors: list[str],
) -> list[tuple[int, list[str]]]:
    """Extract data rows from the first Markdown table in a section."""
    table_lines: list[tuple[int, str]] = []
    active_fence: str | None = None
    for ln, line in body_lines:
        active_fence, is_fence_line = _update_fence(line, active_fence)
        if is_fence_line or active_fence is not None:
            if table_lines:
                break
            continue
        if line.strip().startswith("|"):
            table_lines.append((ln, line))
        elif table_lines:
            break
    if len(table_lines) < 2:
        errors.append(
            f"CHANGELOG.md: section '## {section_name}' is missing a Markdown table"
        )
        return []

    header_ln, header_line = table_lines[0]
    sep_ln, sep_line = table_lines[1]
    header_cells = _split_table_row(header_line)
    if len(header_cells) != expected_cols:
        errors.append(
            f"CHANGELOG.md:{header_ln}: section '## {section_name}' header has "
            f"{len(header_cells)} columns, expected {expected_cols}"
        )
    if not TABLE_SEP_RE.match(sep_line.strip()):
        errors.append(
            f"CHANGELOG.md:{sep_ln}: section '## {section_name}' has invalid table separator"
        )

    rows: list[tuple[int, list[str]]] = []
    for ln, line in table_lines[2:]:
        cells = _split_table_row(line)
        if len(cells) != expected_cols:
            errors.append(
                f"CHANGELOG.md:{ln}: section '## {section_name}' row has "
                f"{len(cells)} columns, expected {expected_cols}"
            )
            continue
        rows.append((ln, cells))
    return rows


def _load_archives(
    root: pathlib.Path, errors: list[str]
) -> dict[str, list[tuple[str, int, str]]]:
    """Validate docs/changelog/*.md files and return `{month: [(slug, line_no, heading), ...]}`."""
    archive_dir = root / "docs" / "changelog"
    if not archive_dir.is_dir():
        errors.append("docs/changelog: directory is missing")
        return {}

    archives: dict[str, list[tuple[str, int, str]]] = {}
    entries = sorted(archive_dir.iterdir(), key=lambda p: p.name)
    if not entries:
        errors.append("docs/changelog: directory contains no archive files")
        return {}

    for path in entries:
        rel = f"docs/changelog/{path.name}"
        if not path.is_file():
            errors.append(f"{rel}: expected a regular file")
            continue
        match = ARCHIVE_FILENAME_RE.match(path.name)
        if not match:
            errors.append(f"{rel}: filename must match YYYY-MM.md")
            continue

        ascii_errors = _check_ascii(path, rel)
        errors.extend(ascii_errors)
        if ascii_errors:
            continue

        text = path.read_text(encoding="ascii")
        if not text.strip():
            errors.append(f"{rel}: archive file is empty")
            continue

        month = path.stem
        headings: list[tuple[str, int, str]] = []
        seen_slugs: dict[str, int] = {}
        active_fence: str | None = None
        for line_no, line in enumerate(text.splitlines(), 1):
            active_fence, is_fence_line = _update_fence(line, active_fence)
            if is_fence_line or active_fence is not None:
                continue
            if line.startswith("## "):
                heading = line[3:].strip()
                if not heading:
                    errors.append(f"{rel}:{line_no}: empty '##' entry heading")
                    continue
                slug = gfm_slug(heading)
                if not slug:
                    errors.append(f"{rel}:{line_no}: heading produces empty slug")
                    continue
                if slug in seen_slugs:
                    errors.append(
                        f"{rel}:{line_no}: duplicate heading slug '{slug}' "
                        f"(first seen on line {seen_slugs[slug]})"
                    )
                    continue
                seen_slugs[slug] = line_no
                headings.append((slug, line_no, heading))

            # Verify relative file links inside archive entries resolve on disk.
            line_without_code = INLINE_CODE_RE.sub("x", line)
            for link_match in ANY_MD_LINK_RE.finditer(line_without_code):
                target = link_match.group(1).strip()
                if target.startswith(("http://", "https://", "#")):
                    continue
                file_part = target.split("#", 1)[0]
                if not file_part:
                    continue
                resolved = (path.parent / file_part).resolve()
                if not resolved.exists():
                    errors.append(
                        f"{rel}:{line_no}: broken relative link target '{target}'"
                    )

        if not headings:
            errors.append(f"{rel}: contains no '## ...' changelog entries")
        archives[month] = headings

    return archives


def validate_changelog(root: pathlib.Path) -> list[str]:
    """Validate CHANGELOG.md and docs/changelog/*.md under root, returning error messages."""
    errors: list[str] = []
    changelog_path = root / "CHANGELOG.md"
    if not changelog_path.is_file():
        return ["CHANGELOG.md: file is missing"]

    ascii_errors = _check_ascii(changelog_path, "CHANGELOG.md")
    errors.extend(ascii_errors)
    archives = _load_archives(root, errors)
    if ascii_errors:
        return errors

    changelog_text = changelog_path.read_text(encoding="ascii")
    sections = _parse_sections(changelog_text)

    breaking_section: tuple[int, list[tuple[int, str]]] | None = None
    month_sections: list[tuple[str, int, list[tuple[int, str]]]] = []
    seen_months: set[str] = set()

    for heading, line_no, body in sections:
        if heading == "Breaking Changes":
            if breaking_section is not None:
                errors.append(
                    f"CHANGELOG.md:{line_no}: duplicate '## Breaking Changes' section"
                )
            breaking_section = (line_no, body)
        elif MONTH_HEADING_RE.match(heading):
            if heading in seen_months:
                errors.append(
                    f"CHANGELOG.md:{line_no}: duplicate month section '## {heading}'"
                )
            seen_months.add(heading)
            month_sections.append((heading, line_no, body))

    if breaking_section is None:
        errors.append("CHANGELOG.md: missing '## Breaking Changes' section")

    # Verify month sections match archive files and appear newest-first.
    indexed_months = [m for m, _, _ in month_sections]
    expected_months = sorted(archives.keys(), reverse=True)
    if indexed_months != expected_months:
        if set(indexed_months) != set(expected_months):
            missing = sorted(set(expected_months) - set(indexed_months))
            extra = sorted(set(indexed_months) - set(expected_months))
            if missing:
                errors.append(
                    f"CHANGELOG.md: missing month sections for archive files: {', '.join(missing)}"
                )
            if extra:
                errors.append(
                    f"CHANGELOG.md: month sections with no archive file: {', '.join(extra)}"
                )
        else:
            errors.append(
                f"CHANGELOG.md: month sections out of descending order: "
                f"found {indexed_months}, expected {expected_months}"
            )

    # Validate each monthly table and build the set of indexed entries + breaking entries.
    archive_headings: dict[tuple[str, str], tuple[int, str]] = {
        (f"docs/changelog/{month}.md", slug): (arch_ln, heading)
        for month, items in archives.items()
        for slug, arch_ln, heading in items
    }
    seen_targets: dict[tuple[str, str], int] = {}
    monthly_dates: dict[tuple[str, str], tuple[str, int]] = {}
    monthly_breaking: list[tuple[str, str]] = []

    for month, _section_ln, body in month_sections:
        rows = _extract_table_rows(month, body, expected_cols=6, errors=errors)
        month_targets: list[str] = []
        expected_file = f"docs/changelog/{month}.md"

        for ln, cells in rows:
            date_str, crates, label_raw, impact, summary, details = cells
            date_valid = _valid_date(date_str)
            if not date_valid:
                errors.append(
                    f"CHANGELOG.md:{ln}: invalid Date '{date_str}' (expected YYYY-MM-DD)"
                )
            elif not date_str.startswith(f"{month}-"):
                errors.append(
                    f"CHANGELOG.md:{ln}: Date '{date_str}' does not belong to section '## {month}'"
                )

            if not crates:
                errors.append(f"CHANGELOG.md:{ln}: empty Crates column")
            if not summary:
                errors.append(f"CHANGELOG.md:{ln}: empty Summary column")

            label = label_raw.strip("`").strip()
            if label not in ALLOWED_LABELS:
                errors.append(
                    f"CHANGELOG.md:{ln}: unknown Label '{label_raw}' "
                    f"(allowed: {', '.join(sorted(ALLOWED_LABELS))})"
                )

            if impact not in ALLOWED_IMPACTS:
                errors.append(
                    f"CHANGELOG.md:{ln}: invalid Upgrade Impact '{impact}' "
                    f"(allowed: {', '.join(sorted(ALLOWED_IMPACTS))})"
                )
            elif label == "breaking" and impact != "Breaking":
                errors.append(
                    f"CHANGELOG.md:{ln}: Label '`breaking`' requires Upgrade Impact "
                    f"'Breaking', got '{impact}'"
                )

            link_matches = ARCHIVE_LINK_RE.findall(details)
            if len(link_matches) != 1:
                errors.append(
                    f"CHANGELOG.md:{ln}: Details column must contain exactly one "
                    f"docs/changelog/YYYY-MM.md#<slug> link"
                )
                continue

            rel_file, _fname, slug = link_matches[0]
            if rel_file != expected_file:
                errors.append(
                    f"CHANGELOG.md:{ln}: link targets '{rel_file}' inside section '## {month}'"
                )

            target = (rel_file, slug)
            if target in seen_targets:
                errors.append(
                    f"CHANGELOG.md:{ln}: duplicate index row for '{rel_file}#{slug}' "
                    f"(first seen on line {seen_targets[target]})"
                )
                continue
            seen_targets[target] = ln
            monthly_dates[target] = (date_str, ln)

            arch_entry = archive_headings.get(target)
            if arch_entry is None:
                errors.append(
                    f"CHANGELOG.md:{ln}: broken anchor link '{rel_file}#{slug}'"
                )
            else:
                month_targets.append(slug)
                arch_ln, arch_heading = arch_entry
                heading_date_match = HEADING_DATE_RE.search(arch_heading)
                if heading_date_match and date_valid:
                    heading_date = heading_date_match.group(1)
                    if date_str != heading_date:
                        errors.append(
                            f"CHANGELOG.md:{ln}: Date '{date_str}' does not match archive "
                            f"heading date '{heading_date}' at {rel_file}:{arch_ln}"
                        )

            if impact == "Breaking":
                monthly_breaking.append(target)

        # Verify 1:1 bijection and order for this month.
        archive_order = [slug for slug, _, _ in archives.get(month, [])]
        missing_from_index = [s for s in archive_order if s not in set(month_targets)]
        for slug in missing_from_index:
            errors.append(
                f"CHANGELOG.md: unindexed entry '{expected_file}#{slug}'"
            )
        if not missing_from_index and len(month_targets) == len(archive_order):
            if month_targets != archive_order:
                errors.append(
                    f"CHANGELOG.md: section '## {month}' row order does not match '{expected_file}' heading order"
                )

    # Validate ## Breaking Changes table parity against Upgrade Impact == Breaking rows.
    if breaking_section is not None:
        _, b_body = breaking_section
        b_rows = _extract_table_rows(
            "Breaking Changes", b_body, expected_cols=4, errors=errors
        )
        breaking_targets: list[tuple[str, str]] = []
        seen_breaking: dict[tuple[str, str], int] = {}

        for ln, cells in b_rows:
            date_str, crates, summary, migration = cells
            date_valid = _valid_date(date_str)
            if not date_valid:
                errors.append(
                    f"CHANGELOG.md:{ln}: Breaking Changes has invalid Date '{date_str}'"
                )
            if not crates:
                errors.append(f"CHANGELOG.md:{ln}: Breaking Changes has empty Crates")
            if not summary:
                errors.append(f"CHANGELOG.md:{ln}: Breaking Changes has empty Summary")

            link_matches = ARCHIVE_LINK_RE.findall(migration)
            if len(link_matches) != 1:
                errors.append(
                    f"CHANGELOG.md:{ln}: Breaking Changes Migration / Details must contain "
                    f"exactly one docs/changelog/YYYY-MM.md#<slug> link"
                )
                continue

            rel_file, _fname, slug = link_matches[0]
            target = (rel_file, slug)
            if target in seen_breaking:
                errors.append(
                    f"CHANGELOG.md:{ln}: duplicate Breaking Changes row for '{rel_file}#{slug}'"
                )
                continue
            seen_breaking[target] = ln

            if target not in archive_headings:
                errors.append(
                    f"CHANGELOG.md:{ln}: Breaking Changes has broken anchor link '{rel_file}#{slug}'"
                )
            monthly_info = monthly_dates.get(target)
            if monthly_info is not None and date_valid:
                monthly_date, monthly_ln = monthly_info
                if date_str != monthly_date:
                    errors.append(
                        f"CHANGELOG.md:{ln}: Breaking Changes Date '{date_str}' does not match "
                        f"monthly row Date '{monthly_date}' on line {monthly_ln} "
                        f"for '{rel_file}#{slug}'"
                    )
            breaking_targets.append(target)

        monthly_set = set(monthly_breaking)
        breaking_set = set(breaking_targets)
        for rel_file, slug in monthly_breaking:
            if (rel_file, slug) not in breaking_set:
                errors.append(
                    f"CHANGELOG.md: Breaking entry '{rel_file}#{slug}' is missing from '## Breaking Changes'"
                )
        for rel_file, slug in breaking_targets:
            if (rel_file, slug) not in monthly_set:
                errors.append(
                    f"CHANGELOG.md: '## Breaking Changes' entry '{rel_file}#{slug}' "
                    f"does not have Upgrade Impact 'Breaking' in monthly tables"
                )
        if monthly_set == breaking_set and breaking_targets != monthly_breaking:
            errors.append(
                "CHANGELOG.md: '## Breaking Changes' row order does not match monthly tables"
            )

    return errors


class RepoChangelogTest(unittest.TestCase):
    def test_repository_changelog_is_valid(self) -> None:
        errors = validate_changelog(REPO_ROOT)
        self.assertEqual(
            errors,
            [],
            "CHANGELOG.md validation failed:\n" + "\n".join(errors),
        )


class ChangelogValidatorTest(unittest.TestCase):
    def _write_valid_tree(self, root: pathlib.Path) -> None:
        archive_dir = root / "docs" / "changelog"
        archive_dir.mkdir(parents=True, exist_ok=True)
        (archive_dir / "2026-11.md").write_text(
            "# Changelog -- 2026-11\n\n"
            "Detailed entries for 2026-11. See [CHANGELOG.md](../../CHANGELOG.md).\n\n"
            "## Breaking API rename (`euhedral-core`) (2026-11-10)\n\n"
            "**What.** Renamed `foo` to `bar`.\n\n"
            "## Internal speed-up (`euhedral-io`) (2026-11-02)\n\n"
            "**What.** Avoided redundant copy.\n",
            encoding="ascii",
        )
        (archive_dir / "2026-10.md").write_text(
            "# Changelog -- 2026-10\n\n"
            "Detailed entries for 2026-10. See [CHANGELOG.md](../../CHANGELOG.md).\n\n"
            "## Initial crate release (2026-10-20)\n\n"
            "**What.** Added crate.\n",
            encoding="ascii",
        )
        (root / "CHANGELOG.md").write_text(
            "# Changelog\n\n"
            "## Breaking Changes\n\n"
            "| Date | Crates | Summary | Migration / Details |\n"
            "|---|---|---|---|\n"
            "| 2026-11-10 | core | Rename foo to bar | Call `bar()` instead of `foo()` -- "
            "[Details](docs/changelog/2026-11.md#breaking-api-rename-euhedral-core-2026-11-10) |\n\n"
            "## 2026-11\n\n"
            "| Date | Crates | Label | Upgrade Impact | Summary | Details |\n"
            "|---|---|---|---|---|---|\n"
            "| 2026-11-10 | core | `breaking` | Breaking | Rename foo to bar | "
            "[Entry](docs/changelog/2026-11.md#breaking-api-rename-euhedral-core-2026-11-10) |\n"
            "| 2026-11-02 | io | `perf` | None | Avoid redundant copy | "
            "[Entry](docs/changelog/2026-11.md#internal-speed-up-euhedral-io-2026-11-02) |\n\n"
            "## 2026-10\n\n"
            "| Date | Crates | Label | Upgrade Impact | Summary | Details |\n"
            "|---|---|---|---|---|---|\n"
            "| 2026-10-20 | core | `api` | Additive | Add initial crate | "
            "[Entry](docs/changelog/2026-10.md#initial-crate-release-2026-10-20) |\n",
            encoding="ascii",
        )

    def test_valid_tree_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            self.assertEqual(validate_changelog(root), [])

    def test_gfm_slug_rules(self) -> None:
        self.assertEqual(
            gfm_slug("`Planner::orders_pending` counts, and `GiveBacks` / `Moves` (2026-11-29)"),
            "plannerorders_pending-counts-and-givebacks--moves-2026-11-29",
        )
        self.assertEqual(
            gfm_slug("Lock-free io_uring hot path (`euhedral-io`) (2026-11-30)"),
            "lock-free-io_uring-hot-path-euhedral-io-2026-11-30",
        )

    def test_unindexed_archive_entry_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            p.write_text(
                p.read_text(encoding="ascii")
                + "\n## Forgotten entry (2026-11-01)\n\n**What.** Missing from index.\n",
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("unindexed entry" in e for e in errors), errors)

    def test_broken_anchor_link_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace(
                    "#internal-speed-up-euhedral-io-2026-11-02",
                    "#does-not-exist-2026-11-02",
                ),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("broken anchor link" in e for e in errors), errors)

    def test_duplicate_slug_in_archive_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            p.write_text(
                p.read_text(encoding="ascii")
                + "\n## Internal speed-up (`euhedral-io`) (2026-11-02)\n\n**What.** Duplicate.\n",
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("duplicate heading slug" in e for e in errors), errors)

    def test_duplicate_index_row_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            dup_row = (
                "| 2026-11-02 | io | `perf` | None | Avoid redundant copy | "
                "[Entry](docs/changelog/2026-11.md#internal-speed-up-euhedral-io-2026-11-02) |"
            )
            p.write_text(
                p.read_text(encoding="ascii").replace(dup_row, dup_row + "\n" + dup_row),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("duplicate index row" in e for e in errors), errors)

    def test_order_mismatch_within_month_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            text = p.read_text(encoding="ascii")
            row_a = (
                "| 2026-11-10 | core | `breaking` | Breaking | Rename foo to bar | "
                "[Entry](docs/changelog/2026-11.md#breaking-api-rename-euhedral-core-2026-11-10) |"
            )
            row_b = (
                "| 2026-11-02 | io | `perf` | None | Avoid redundant copy | "
                "[Entry](docs/changelog/2026-11.md#internal-speed-up-euhedral-io-2026-11-02) |"
            )
            p.write_text(
                text.replace(row_a + "\n" + row_b, row_b + "\n" + row_a),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("row order does not match" in e for e in errors), errors)

    def test_month_sections_out_of_order_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            text = p.read_text(encoding="ascii")
            idx_11 = text.index("## 2026-11")
            idx_10 = text.index("## 2026-10")
            swapped = text[:idx_11] + text[idx_10:] + "\n" + text[idx_11:idx_10].rstrip() + "\n"
            p.write_text(swapped, encoding="ascii")
            errors = validate_changelog(root)
            self.assertTrue(any("out of descending order" in e for e in errors), errors)

    def test_unknown_label_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace("`perf`", "`cleanup`"),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("unknown Label" in e for e in errors), errors)

    def test_invalid_upgrade_impact_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace("| None |", "| Low |"),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("invalid Upgrade Impact" in e for e in errors), errors)

    def test_invalid_date_and_wrong_month_fail(self) -> None:
        cases = [
            ("2026-10-02", "does not belong to section"),
            ("2026-11-31", "invalid Date"),
            ("not-a-date", "invalid Date"),
        ]
        for bad_date, expected_substr in cases:
            with self.subTest(bad_date=bad_date):
                with tempfile.TemporaryDirectory() as tmp:
                    root = pathlib.Path(tmp)
                    self._write_valid_tree(root)
                    p = root / "CHANGELOG.md"
                    p.write_text(
                        p.read_text(encoding="ascii").replace(
                            "| 2026-11-02 |", f"| {bad_date} |"
                        ),
                        encoding="ascii",
                    )
                    errors = validate_changelog(root)
                    self.assertTrue(
                        any(expected_substr in e for e in errors), errors
                    )

    def test_breaking_label_requires_breaking_impact(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace(
                    "| 2026-11-02 | io | `perf` | None |",
                    "| 2026-11-02 | io | `breaking` | Behavior |",
                ),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any("Label '`breaking`' requires Upgrade Impact 'Breaking'" in e for e in errors),
                errors,
            )

    def test_breaking_table_date_mismatch_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace(
                    "| 2026-11-10 | core | Rename foo to bar |",
                    "| 2026-11-11 | core | Rename foo to bar |",
                ),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any("Breaking Changes Date '2026-11-11' does not match monthly row Date" in e for e in errors),
                errors,
            )

    def test_monthly_date_mismatch_with_archive_heading_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace(
                    "| 2026-11-02 |", "| 2026-11-03 |"
                ),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any("does not match archive heading date '2026-11-02'" in e for e in errors),
                errors,
            )

    def test_breaking_table_missing_entry_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            lines = [
                line
                for line in p.read_text(encoding="ascii").splitlines()
                if "Call `bar()` instead of `foo()`" not in line
            ]
            p.write_text("\n".join(lines) + "\n", encoding="ascii")
            errors = validate_changelog(root)
            self.assertTrue(
                any("missing from '## Breaking Changes'" in e for e in errors), errors
            )

    def test_breaking_table_extra_entry_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            text = p.read_text(encoding="ascii")
            extra = (
                "| 2026-11-02 | io | Avoid redundant copy | None -- "
                "[Details](docs/changelog/2026-11.md#internal-speed-up-euhedral-io-2026-11-02) |\n"
            )
            p.write_text(
                text.replace("\n\n## 2026-11", "\n" + extra + "\n## 2026-11"),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any("does not have Upgrade Impact 'Breaking'" in e for e in errors),
                errors,
            )

    def test_non_ascii_in_index_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            text = p.read_text(encoding="ascii").replace(" -- ", " \u2014 ")
            p.write_bytes(text.encode("utf-8"))
            errors = validate_changelog(root)
            self.assertTrue(any("non-ASCII byte" in e for e in errors), errors)

    def test_non_ascii_in_archive_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            text = p.read_text(encoding="ascii").replace("copy.", "copy \u00b5s.")
            p.write_bytes(text.encode("utf-8"))
            errors = validate_changelog(root)
            self.assertTrue(any("non-ASCII byte" in e for e in errors), errors)

    def test_invalid_archive_filename_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            (root / "docs" / "changelog" / "notes.md").write_text(
                "# Notes\n", encoding="ascii"
            )
            errors = validate_changelog(root)
            self.assertTrue(any("filename must match YYYY-MM.md" in e for e in errors), errors)

    def test_empty_crates_and_summary_fail(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            p.write_text(
                p.read_text(encoding="ascii").replace(
                    "| 2026-11-02 | io | `perf` | None | Avoid redundant copy |",
                    "| 2026-11-02 |  | `perf` | None |  |",
                ),
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("empty Crates" in e for e in errors), errors)
            self.assertTrue(any("empty Summary" in e for e in errors), errors)

    def test_broken_relative_link_in_archive_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            p.write_text(
                p.read_text(encoding="ascii")
                + "\nSee [missing](../../no/such/file.rs).\n",
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(any("broken relative link target" in e for e in errors), errors)

    def test_inline_code_link_in_archive_is_ignored_while_bare_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            base = p.read_text(encoding="ascii")
            p.write_text(
                base
                + "\nInline examples: `[text](missing)`, `callbacks[0](arg)`, "
                + "and `` `[Entry](docs/changelog/YYYY-MM.md#slug)` ``.\n",
                encoding="ascii",
            )
            self.assertEqual(validate_changelog(root), [])

            p.write_text(
                p.read_text(encoding="ascii")
                + "Bare broken link after `inline`: [text](missing).\n",
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any("broken relative link target 'missing'" in e for e in errors),
                errors,
            )

    def test_backticked_link_label_in_archive_is_validated(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            base = p.read_text(encoding="ascii")
            p.write_text(
                base + "\nSee [`CHANGELOG.md`](../../CHANGELOG.md).\n",
                encoding="ascii",
            )
            self.assertEqual(validate_changelog(root), [])

            p.write_text(
                base + "\nSee [`Broken`](../../missing.rs).\n",
                encoding="ascii",
            )
            errors = validate_changelog(root)
            self.assertTrue(
                any(
                    "broken relative link target '../../missing.rs'" in e
                    for e in errors
                ),
                errors,
            )

    def test_inline_code_between_bracket_and_paren_is_not_a_link(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            p.write_text(
                p.read_text(encoding="ascii") + "\nPattern: foo[bar]`baz`(qux).\n",
                encoding="ascii",
            )
            self.assertEqual(validate_changelog(root), [])

    def test_fenced_code_heading_is_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "docs" / "changelog" / "2026-11.md"
            p.write_text(
                p.read_text(encoding="ascii")
                + "\n```markdown\n## Not an entry heading\n```\n"
                + "\n~~~markdown\n## Also not an entry heading\n~~~\n",
                encoding="ascii",
            )
            self.assertEqual(validate_changelog(root), [])

    def test_fenced_block_and_second_table_in_section_are_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._write_valid_tree(root)
            p = root / "CHANGELOG.md"
            text = p.read_text(encoding="ascii")
            fenced_prefix = (
                "## 2026-11\n\n"
                "```markdown\n"
                "| Ignored | Backtick | Table |\n"
                "|---|---|---|\n"
                "| a | b | c |\n"
                "```\n\n"
                "~~~\n"
                "| Ignored | Tilde |\n"
                "|---|---|\n"
                "| x | y |\n"
                "~~~\n"
            )
            second_table_suffix = (
                "\nExtra notes:\n\n"
                "| Note | Value |\n"
                "|---|---|\n"
                "| second | table |\n\n"
                "## 2026-10"
            )
            text = text.replace("## 2026-11\n", fenced_prefix, 1)
            text = text.replace("\n## 2026-10", second_table_suffix, 1)
            p.write_text(text, encoding="ascii")
            self.assertEqual(validate_changelog(root), [])


if __name__ == "__main__":
    unittest.main()
