#!/usr/bin/env python3
"""Unit and repository validation tests for scripts/ci/publish_wiki.py.

Run directly:
    python3 scripts/ci/test_publish_wiki.py
"""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import publish_wiki as W  # noqa: E402


class RepoWikiPublishTest(unittest.TestCase):
    """Validate that the live repository `wiki/` renders cleanly for both Gitea and GitHub."""

    def test_live_wiki_renders_cleanly_for_github_and_gitea(self) -> None:
        gh_rendered = W.render_wiki_tree(
            REPO_ROOT,
            blob_base_url="https://github.com/Euhedral-Engine/RustEE/blob/main",
            tree_base_url="https://github.com/Euhedral-Engine/RustEE/tree/main",
        )
        gt_rendered = W.render_wiki_tree(
            REPO_ROOT,
            blob_base_url="https://forge.example/euhedral/RustEE/src/branch/main",
            tree_base_url="https://forge.example/euhedral/RustEE/src/branch/main",
        )
        self.assertEqual(set(gh_rendered.keys()), set(gt_rendered.keys()))
        self.assertIn("Home.md", gh_rendered)
        self.assertIn("_Sidebar.md", gh_rendered)
        self.assertIn("Using.md", gh_rendered)
        self.assertIn("Optimizing.md", gh_rendered)
        self.assertIn("Internals.md", gh_rendered)
        self.assertGreaterEqual(len(gh_rendered), 66)

        slug_to_headings = {
            fname[:-3]: W.extract_headings_and_title(text)[1]
            for fname, text in gh_rendered.items()
            if fname.endswith(".md")
        }

        # Every link in every rendered page must be pure ASCII and resolve to either a valid
        # wiki page slug (with optional verified #anchor) or the configured blob/tree URL.
        for fname, text in gh_rendered.items():
            self.assertEqual(W.check_ascii_bytes(text.encode("utf-8"), fname), [])
            active_fence: str | None = None
            for ln, line in enumerate(text.splitlines(), 1):
                active_fence, is_fence = W.update_fence(line, active_fence)
                if is_fence or active_fence is not None:
                    continue
                for _s, _e, _bang, _label, inner in W.iter_inline_links(line):
                    url, _title = W.split_target_and_title(inner)
                    if url.startswith(("https://", "http://", "mailto:")):
                        continue
                    self.assertFalse(
                        _label.strip().strip("`").endswith("/"),
                        f"{fname}:{ln}: intra-wiki link label '{_label}' has trailing slash",
                    )
                    self.assertFalse(
                        url.startswith("../") or url.endswith(".md"),
                        f"{fname}:{ln}: unrewritten markdown link '{url}'",
                    )
                    if url.startswith("#"):
                        frag = url[1:]
                        self.assertIn(frag, slug_to_headings[fname[:-3]], f"{fname}:{ln}: {url}")
                        continue
                    slug_part, _, frag = url.partition("#")
                    self.assertIn(slug_part, slug_to_headings, f"{fname}:{ln}: missing wiki page '{slug_part}'")
                    if frag:
                        self.assertIn(frag, slug_to_headings[slug_part], f"{fname}:{ln}: bad anchor '{url}'")

        # Verify `_Sidebar.md` uses concise labels and CommonMark-compliant `<details>` blocks
        # (including nested `<details>` inside `Internals`, collapsible `Optimizing Performance`,
        # top-level `Home` and `Using`, no 4-space code-block indentation, and blank lines around
        # `<details>`, `<summary>`, and `</details>`).
        sidebar_text = gh_rendered["_Sidebar.md"]
        sidebar_lines = sidebar_text.splitlines()
        self.assertEqual(sidebar_lines[0], "**[Home](Home)**")
        self.assertIn("### [Using](Using)", sidebar_lines)
        self.assertNotIn("### [Optimizing](Optimizing)", sidebar_lines)
        self.assertNotIn("### [Internals](Internals)", sidebar_lines)
        self.assertIn("<summary><b>Optimizing Performance</b></summary>", sidebar_lines)
        self.assertIn("<summary><b>Internals</b></summary>", sidebar_lines)
        for sub_sec in ("Architecture", "Concurrency", "Build & Testing", "Crates"):
            self.assertIn(f"<summary><b>{sub_sec}</b></summary>", sidebar_lines)

        details_depth = 0
        max_details_depth = 0
        for idx, line in enumerate(sidebar_lines):
            self.assertFalse(
                line.startswith("    "),
                f"_Sidebar.md:{idx + 1}: 4-space indent creates a CommonMark code block: {line!r}",
            )
            if line == "<details>":
                self.assertEqual(sidebar_lines[idx - 1], "", "blank line required before <details>")
                details_depth += 1
                max_details_depth = max(max_details_depth, details_depth)
            if line.startswith("<summary>"):
                self.assertEqual(sidebar_lines[idx + 1], "", "blank line required after <summary>")
            if line == "</details>":
                self.assertEqual(sidebar_lines[idx - 1], "", "blank line required before </details>")
                if idx + 1 < len(sidebar_lines):
                    self.assertEqual(sidebar_lines[idx + 1], "", "blank line required after </details>")
                details_depth -= 1
                self.assertGreaterEqual(details_depth, 0, "unmatched </details>")
            for _s, _e, _bang, label, _inner in W.iter_inline_links(line):
                self.assertLessEqual(
                    len(label), 28, f"_Sidebar.md label '{label}' exceeds 28-char conciseness budget"
                )
        self.assertEqual(details_depth, 0, "unclosed <details> block in _Sidebar.md")
        self.assertEqual(max_details_depth, 2, "expected nested <details> depth 2 for Internals")


class WikiTransformTest(unittest.TestCase):
    def _make_tree(self, files: dict[str, bytes | str]) -> pathlib.Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        for rel, content in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(content, bytes):
                p.write_bytes(content)
            else:
                p.write_bytes(content.encode("utf-8"))
        return root

    def _valid_files(self) -> dict[str, str]:
        return {
            "src/lib.rs": "pub fn alpha() {}\npub fn beta() {}\npub fn gamma() {}\n",
            "docs/notes.md": "# Notes\n\n## Design Details\n\nBody.\n",
            "wiki/INDEX.md": (
                "# Documentation\n\n"
                "- [`using/`](using/INDEX.md)\n"
                "- [`internals/`](internals/INDEX.md)\n"
                "- [Source]( ../src/lib.rs#L1-L2 )\n"
                "- [Dir](../src)\n"
            ),
            "wiki/using/INDEX.md": (
                "# Building on RustEE\n\n"
                "See [`../INDEX.md`](../INDEX.md) and [`execution-model.md`](execution-model.md#core-rules).\n"
            ),
            "wiki/using/execution-model.md": (
                "# Execution Model\n\n"
                "## Core Rules\n\n"
                "Code span `[untouched](missing.md)` and [`Frame`](../../src/lib.rs#L2).\n"
                "Also [notes](../../docs/notes.md#design-details) and [self](#core-rules-1).\n\n"
                "## Core Rules\n\n"
                "```markdown\n"
                "[not rewritten](../../does-not-exist.md)\n"
                "```\n"
            ),
            "wiki/internals/INDEX.md": (
                "# Internals\n\n"
                "[ref-link][model]\n\n"
                "[model]: ../using/execution-model.md#core-rules\n"
            ),
        }

    def test_renders_pages_sidebar_links_and_code_exclusions(self) -> None:
        root = self._make_tree(self._valid_files())
        rendered = W.render_wiki_tree(
            root,
            blob_base_url="https://github.com/Example/Repo/blob/main",
        )
        self.assertEqual(
            sorted(rendered.keys()),
            [
                "Home.md",
                "Internals.md",
                "Using-Execution-Model.md",
                "Using.md",
                "_Sidebar.md",
            ],
        )
        self.assertIn("[`using`](Using)", rendered["Home.md"])
        self.assertIn("(https://github.com/Example/Repo/blob/main/src/lib.rs#L1-L2)", rendered["Home.md"])
        self.assertIn("(https://github.com/Example/Repo/tree/main/src)", rendered["Home.md"])
        self.assertIn("[`Home`](Home)", rendered["Using.md"])
        self.assertIn("[`Using-Execution-Model`](Using-Execution-Model#core-rules)", rendered["Using.md"])
        self.assertIn("`[untouched](missing.md)`", rendered["Using-Execution-Model.md"])
        self.assertIn("(https://github.com/Example/Repo/blob/main/docs/notes.md#design-details)", rendered["Using-Execution-Model.md"])
        self.assertIn("[self](#core-rules-1)", rendered["Using-Execution-Model.md"])
        self.assertIn("[not rewritten](../../does-not-exist.md)", rendered["Using-Execution-Model.md"])
        self.assertIn("[model]: Using-Execution-Model#core-rules", rendered["Internals.md"])
        self.assertLess(
            rendered["_Sidebar.md"].index("### [Using](Using)"),
            rendered["_Sidebar.md"].index("<summary><b>Internals</b></summary>"),
        )
        self.assertIn("- [Overview](Internals)", rendered["_Sidebar.md"])

    def test_rejects_broken_links_anchors_line_bounds_and_escapes(self) -> None:
        cases = [
            ("missing wiki page", "[bad](nope.md)", "broken relative link"),
            ("missing repo file", "[bad](../../src/nope.rs)", "broken relative link"),
            ("outside repo root", "[bad](../../../outside.md)", "escapes repository root"),
            ("absolute path", "[bad](/etc/passwd)", "absolute path link"),
            ("unsupported scheme", "[bad](javascript:alert(1))", "unsupported URI scheme"),
            ("bad wiki anchor", "[bad](execution-model.md#no-such-heading)", "broken anchor"),
            ("bad self anchor", "[bad](#no-such-self)", "broken self-anchor"),
            ("bad repo md anchor", "[bad](../../docs/notes.md#wrong)", "broken heading anchor"),
            ("line range out of bounds", "[bad](../../src/lib.rs#L1-L99)", "out of bounds"),
        ]
        for desc, bad_link, expected in cases:
            with self.subTest(desc):
                files = self._valid_files()
                files["wiki/using/INDEX.md"] += f"\n{bad_link}\n"
                root = self._make_tree(files)
                with self.assertRaises(W.WikiPublishError) as ctx:
                    W.render_wiki_tree(root, blob_base_url="https://example.invalid/blob/main")
                self.assertTrue(
                    any(expected in e for e in ctx.exception.errors),
                    f"{desc}: {ctx.exception.errors}",
                )

    def test_rejects_slug_collisions_missing_index_and_non_ascii(self) -> None:
        # 1. `using/execution/model.md` collides with `using/execution-model.md` -> `Using-Execution-Model.md`.
        files = self._valid_files()
        files["wiki/using/execution/INDEX.md"] = "# Execution\n"
        files["wiki/using/execution/model.md"] = "# Model\n"
        root = self._make_tree(files)
        with self.assertRaises(W.WikiPublishError) as ctx:
            W.render_wiki_tree(root, blob_base_url="https://example.invalid/blob/main")
        self.assertTrue(any("collides with" in e for e in ctx.exception.errors), ctx.exception.errors)

        # 2. Subdirectory without INDEX.md fails.
        files = self._valid_files()
        files["wiki/orphan/leaf.md"] = "# Leaf\n"
        root = self._make_tree(files)
        with self.assertRaises(W.WikiPublishError) as ctx:
            W.render_wiki_tree(root, blob_base_url="https://example.invalid/blob/main")
        self.assertTrue(any("missing INDEX.md" in e for e in ctx.exception.errors), ctx.exception.errors)

        # 3. Non-ASCII byte fails.
        files_bytes: dict[str, bytes | str] = dict(self._valid_files())
        files_bytes["wiki/using/INDEX.md"] = b"# Non-ASCII \xc3\xa9\n"
        root = self._make_tree(files_bytes)
        with self.assertRaises(W.WikiPublishError) as ctx:
            W.render_wiki_tree(root, blob_base_url="https://example.invalid/blob/main")
        self.assertTrue(any("non-ASCII byte" in e for e in ctx.exception.errors), ctx.exception.errors)

    def test_write_rendered_directory_prunes_stale_markdown_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp)
            (out / "Stale-Page.md").write_text("# Old\n", encoding="ascii")
            W.write_rendered_directory({"Home.md": "# Home\n", "_Sidebar.md": "**[Home](Home)**\n"}, out)
            self.assertEqual(sorted(p.name for p in out.iterdir()), ["Home.md", "_Sidebar.md"])


class WikiRemoteSyncTest(unittest.TestCase):
    def test_dry_run_push_idempotency_and_stale_pruning_against_bare_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bare = pathlib.Path(tmp) / "RustEE.wiki.git"
            subprocess.run(["git", "init", "-q", "--bare", str(bare)], check=True)

            initial = {
                "Home.md": "# Home\n\nWelcome.\n",
                "Using.md": "# Using\n\nGuide.\n",
                "_Sidebar.md": "**[Home](Home)**\n",
            }

            # Dry-run stages without pushing to the empty bare remote.
            dry = W.sync_to_wiki_remote(initial, str(bare), push=False, source_sha="abcdef1234567890")
            self.assertEqual(dry["changed"], 3)
            self.assertFalse(dry["pushed"])
            refs = subprocess.run(
                ["git", "ls-remote", str(bare)], capture_output=True, text=True, check=True
            ).stdout.strip()
            self.assertEqual(refs, "")

            # Push populates the bare wiki repository.
            pushed = W.sync_to_wiki_remote(initial, str(bare), push=True, source_sha="abcdef1234567890")
            self.assertEqual(pushed["changed"], 3)
            self.assertTrue(pushed["pushed"])

            # Repeating with identical pages is a zero-change no-op.
            noop = W.sync_to_wiki_remote(initial, str(bare), push=True, source_sha="abcdef1234567890")
            self.assertEqual(noop["changed"], 0)
            self.assertFalse(noop["pushed"])

            # Removing a page from `rendered` deletes it from `.wiki.git` on the next push.
            trimmed = {"Home.md": "# Home\n\nUpdated.\n", "_Sidebar.md": "**[Home](Home)**\n"}
            updated = W.sync_to_wiki_remote(trimmed, str(bare), push=True, source_sha="1122334455667788")
            self.assertEqual(updated["changed"], 2)
            self.assertTrue(updated["pushed"])

            tree = subprocess.run(
                ["git", "--git-dir", str(bare), "ls-tree", "--name-only", "HEAD"],
                capture_output=True,
                text=True,
                check=True,
            ).stdout.splitlines()
            self.assertEqual(sorted(tree), ["Home.md", "_Sidebar.md"])

    def test_redact_url_strips_credentials(self) -> None:
        self.assertEqual(
            W._redact_url("https://user:super-secret@example.com:8443/org/repo.wiki.git"),
            "https://<redacted>@example.com:8443/org/repo.wiki.git",
        )


if __name__ == "__main__":
    unittest.main()
