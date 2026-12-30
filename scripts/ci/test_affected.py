#!/usr/bin/env python3
"""Tests for affected.py on a synthetic graph shaped like the workspace's layers. Run: python3 scripts/ci/test_affected.py"""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import affected as A  # noqa: E402
from run_miri_shard import gitea_bazel_options, test_arguments as miri_test_arguments  # noqa: E402

NAMES = ["ds", "hash", "hw", "core", "graph", "io", "mem", "net", "gpu", "bench"]
DEPS = {
    "ds": set(),
    "hash": set(),
    "hw": {"ds"},
    "core": {"ds", "hw", "hash"},
    "graph": {"core", "ds", "hw", "hash"},
    "io": {"core", "ds"},
    "mem": {"core", "ds", "hash", "graph"},
    "net": set(),
    "gpu": {"core", "graph", "mem", "ds", "hash", "hw"},
    "bench": {"core", "ds", "hw"},
    }  # as the real workspace: benchmarks does not depend on graph, io, memory or gpu
DIRS = {n: f"euhedral-{n}" for n in NAMES}
G = A.Graph(DIRS, DEPS)


def run(*files):
    crates, everything, _ = A.affected(G, list(files))
    return sorted(crates), everything


class Affected(unittest.TestCase):
    def test_docs_only_is_nothing(self):
        for f in ["README.md", "CHANGELOG.md", "docs/x/y.md", "LICENSE", "euhedral-core/NOTES.md", ".gitignore"]:
            self.assertEqual(run(f), ([], False), f)

    def test_no_files_is_nothing(self):
        self.assertEqual(run(), ([], False))

    def test_core_change(self):
        self.assertEqual(
            run("euhedral-core/src/lib.rs"), (["bench", "core", "gpu", "graph", "io", "mem"], False)
        )

    def test_gpu_change(self):
        # Nothing depends on gpu (benchmarks sits above it by layer but does not depend on it).
        self.assertEqual(run("euhedral-gpu/src/x.rs"), (["gpu"], False))

    def test_leaf_and_layers_below_are_unrelated(self):
        self.assertEqual(run("euhedral-io/src/a.rs"), (["io"], False))
        # The net crate has no dependency yet: nothing below it is affected by it, and it by nothing below.
        self.assertEqual(run("euhedral-net/src/a.rs"), (["net"], False))
        self.assertEqual(run("euhedral-hash/src/a.rs")[0], sorted(set(NAMES) - {"ds", "hw", "net"}))

    def test_lowest_layer_change_is_everything_above(self):
        crates, everything = run("euhedral-ds/src/a.rs")
        self.assertEqual(sorted(crates), sorted(set(NAMES) - {"hash", "net"}))
        self.assertFalse(everything)

    def test_root_build_files_are_everything(self):
        for f in [
            "docs/euhedral-core/lock-free-hot-path-audit.md",
            "Cargo.lock", "Cargo.toml", "mise.toml", "clippy.toml", ".clippy.toml", "rustfmt.toml", ".rustfmt.toml",
            "rust-toolchain", "rust-toolchain.toml", ".cargo/config.toml", "build.rs",
            "MODULE.bazel", "MODULE.bazel.lock", "cargo-bazel-lock.json", ".bazelrc", ".bazelversion", ".bazelignore", "BUILD.bazel",
        ]:
            crates, everything = run(f)
            self.assertTrue(everything, f)
            self.assertEqual(sorted(crates), sorted(NAMES), f)
            self.assertIn("root build file", A.affected(G, [f])[2], f)  # not merely a file that belongs to no crate

    def test_a_build_file_under_docs_is_not_documentation(self):
        for f in ["docs/x/BUILD.bazel", "docs/BUILD"]:
            crates, everything = run(f)
            self.assertTrue(everything, f)
            self.assertEqual(sorted(crates), sorted(NAMES), f)

    def test_a_crates_build_file_affects_that_crate_and_the_stale_check(self):
        # A hand edit to a generated file makes it stale: the generator crate's stale test must run.
        self.assertEqual(run("euhedral-io/BUILD.bazel"), (["io"], False))
        self.assertEqual(run("euhedral-gpu/BUILD.bazel"), (["gpu"], False))
        self.assertEqual(run("euhedral-gpu/kernels/BUILD.bazel"), (["gpu"], False))

    def test_the_workflow_runs_the_workspace_jobs_in_full(self):
        for f in [".github/workflows/ci.yml", ".gitea/workflows/ci.yml"]:
            self.assertEqual(run(f), (sorted(NAMES), True), f)

    def test_the_gitea_directory_is_a_root_build_file_apart_from_the_workflow(self):
        for f in [".gitea/CODEOWNERS", ".gitea/workflows/other.yml", ".gitea/rollover.toml"]:
            self.assertEqual(run(f), (sorted(NAMES), True), f)

    def test_the_actionlint_configuration_selects_no_crate(self):
        self.assertEqual(run(".github/actionlint.yaml"), ([], False))

    def test_a_change_to_the_ci_scripts_or_workflows_runs_the_workspace_jobs_in_full(self):
        for f in [
            "scripts/ci/affected.py", "scripts/ci/test_affected.py", "scripts/ci/publish_wiki.py", "scripts/ci/miri_build.py",
            "scripts/ci/miri-shards.json", "scripts/ci/miri-toolchain", "scripts/ci/verus-version", "scripts/ci/merge_push.py",
            ".github/workflows/cache-warm.yml", ".github/workflows/wiki-sync.yml", ".gitea/workflows/wiki-sync.yml",
        ]:
            self.assertEqual(run(f), (sorted(NAMES), True), f)

    def test_a_verus_version_change_selects_the_crate_the_proofs_cover(self):
        # The `verus` job runs when the data-structures crate is affected, so a new Verus release reruns the proofs.
        crates, everything = run("scripts/ci/verus-version")
        self.assertIn("ds", crates)
        self.assertTrue(everything)

    def test_changes_to_verus_proofs_or_weak_memory_probes_select_the_proof_job(self):
        graph = A.Graph(
            {"weak-memory": "euhedral-weak-memory", "data-structures": "euhedral-data-structures"},
            {"weak-memory": set(), "data-structures": {"weak-memory"}},
        )
        for path in (
            "euhedral-weak-memory/probes/cases/invariant/open_through_inner_PASS.rs",
            "euhedral-data-structures/src/pool/verus/composition.rs",
            "scripts/verus/probes.py",
        ):
            affected, _, _ = A.affected(graph, [path])
            self.assertIn("data-structures", affected, path)

    def test_a_change_to_a_crate_above_the_proven_one_leaves_the_proofs_alone(self):
        self.assertNotIn("ds", run("euhedral-gpu/src/a.rs")[0])
        self.assertIn("ds", run("euhedral-ds/src/a.rs")[0])

    def test_the_vendored_build_module_and_its_check_run_the_workspace_jobs(self):
        for f in ["build/module/bazel-gen/README.md", "build/module/tags.bzl", "scripts/ci/check_vendored_module.py"]:
            self.assertEqual(run(f), (sorted(NAMES), True), f)

    def test_other_ci_files_are_still_root_build_files(self):
        for f in [".github/CODEOWNERS", ".github/workflows/other.yml", "scripts/ci/run.sh"]:
            self.assertEqual(run(f), (sorted(NAMES), True), f)

    def test_a_ci_file_beside_a_crate_change_runs_the_workspace_jobs_in_full(self):
        self.assertEqual(run("scripts/ci/miri-toolchain", "euhedral-gpu/src/a.rs"), (sorted(NAMES), True))
        self.assertEqual(run("scripts/ci/affected.py", "euhedral-gpu/src/a.rs"), (sorted(NAMES), True))

    def test_unknown_file_is_everything(self):
        self.assertTrue(run("tools/new.sh")[1])

    def test_crate_readme_counts_but_other_md_does_not(self):
        self.assertEqual(run("euhedral-ds/README.md")[0], sorted(set(NAMES) - {"hash", "net"}))
        self.assertEqual(run("euhedral-ds/NOTES.md"), ([], False))

    def test_a_md_under_a_crates_target_directories_counts(self):
        # The BUILD globs take it as compile data (`src/**`, `tests/**`), so it is an input of the crate's targets.
        for d in ("src", "tests", "examples", "benches"):
            self.assertEqual(run(f"euhedral-net/{d}/notes.md"), (["net"], False), d)

    def test_a_doc_that_a_crates_target_reads_affects_that_crate(self):
        audit = "docs/specs/audit.md"
        g = A.Graph(DIRS, DEPS, {audit: {"net"}})
        crates, everything, _ = A.affected(g, [audit])
        self.assertEqual((sorted(crates), everything), (["net"], False))
        self.assertEqual(run(audit), ([], False))  # without the label it is documentation

    def data(self, files, dirs):
        """data_inputs over a temporary tree holding `files` ({path: text}) and nothing else."""
        with tempfile.TemporaryDirectory() as root:
            for path, text in files.items():
                os.makedirs(os.path.join(root, os.path.dirname(path)), exist_ok=True)
                with open(os.path.join(root, path), "w") as f:
                    f.write(text)
            return A.data_inputs(root, dirs)

    def crates_of(self, data, f):
        crates, everything, _ = A.affected(A.Graph({n: n for n in "cde"}, {n: set() for n in "cde"}, data), [f])
        return sorted(crates), everything

    def test_the_data_labels_are_read_from_the_build_files(self):
        data = self.data(
            {
                "c/BUILD.bazel": 'data = ["//:docs/audit.md", "//:workspace_sources", "//build/module:x.txt"]',
                "d/BUILD.bazel": 'data = ["//:docs/audit.md", "@rules_rust//rust:defs.bzl", "../up.txt"]',
            },
            {"c": "c", "d": "d", "e": "e"},  # e has no BUILD file
        )
        self.assertEqual(data["docs/audit.md"], {"c", "d"})
        self.assertEqual(data["build/module/x.txt"], {"c"})
        # Another repository's label and a path out of the repository name no file of this one.
        self.assertFalse([p for p in data if p.startswith(("rules_rust", "..", "/"))])

    def test_a_deleted_or_renamed_data_file_still_affects_its_crate(self):
        # The tree is the head's: the labelled doc is gone (deleted, or renamed: CI diffs with --no-renames).
        data = self.data({"c/BUILD.bazel": 'data = ["//:docs/audit.md"]'}, {"c": "c"})
        self.assertEqual(self.crates_of(data, "docs/audit.md"), (["c"], False))

    def test_a_package_relative_data_path_is_resolved_in_its_package(self):
        data = self.data({"c/BUILD.bazel": 'data = ["docs/x.md", ":docs/y.md"]'}, {"c": "c"})
        self.assertEqual(self.crates_of(data, "c/docs/x.md"), (["c"], False))
        self.assertEqual(self.crates_of(data, "c/docs/y.md"), (["c"], False))

    def test_a_change_under_a_data_directory_affects_its_crate(self):
        data = self.data({"c/BUILD.bazel": 'data = ["//:docs/specs", "//docs/more"]'}, {"c": "c"})
        self.assertEqual(self.crates_of(data, "docs/specs/new.md"), (["c"], False))
        self.assertEqual(self.crates_of(data, "docs/more/deep/a.txt"), (["c"], False))
        self.assertEqual(self.crates_of(data, "docs/specs-other.md"), ([], False))  # a directory, not a prefix

    def test_a_glob_names_every_file_under_its_literal_directory(self):
        data = self.data({"c/BUILD.bazel": 'data = glob(["docs/**"])', "d/BUILD.bazel": 'data = glob(["**/*.md"])'}, {"c": "c", "d": "d"})
        self.assertEqual(self.crates_of(data, "c/docs/notes.md"), (["c"], False))
        self.assertEqual(self.crates_of(data, "c/GUIDE.md"), ([], False))  # outside the glob's directory
        self.assertEqual(self.crates_of(data, "d/GUIDE.md"), (["d"], False))  # a leading wildcard: the whole package

    def test_a_quoted_path_with_spaces_is_a_path(self):
        data = self.data({"c/BUILD.bazel": 'data = ["//:docs/release notes.md", "my notes.md", ""]'}, {"c": "c"})
        self.assertEqual(self.crates_of(data, "docs/release notes.md"), (["c"], False))
        self.assertEqual(self.crates_of(data, "c/my notes.md"), (["c"], False))
        self.assertEqual(self.crates_of(data, "c/OTHER.md"), ([], False))  # the empty string names no path

    def test_a_crates_BUILD_file_is_read_like_its_BUILD_bazel(self):
        data = self.data({"c/BUILD": 'data = ["//:docs/a.md"]', "d/BUILD.bazel": 'data = ["//:docs/a.md"]'}, {"c": "c", "d": "d"})
        self.assertEqual(self.crates_of(data, "docs/a.md"), (["c", "d"], False))

    def test_docs_plus_one_crate(self):
        self.assertEqual(run("README.md", "euhedral-gpu/src/a.rs"), (["gpu"], False))

    def test_nested_directories_map_to_the_longest_prefix(self):
        g = A.Graph({"a": "a", "b": "a/b"}, {"a": set(), "b": set()})
        self.assertEqual(g.crate_of("a/b/src/x.rs"), "b")
        self.assertEqual(g.crate_of("a/src/x.rs"), "a")

    def test_outputs(self):
        crates, everything, reason = A.affected(G, ["euhedral-gpu/src/a.rs"])
        out = A.outputs(G, crates, everything, reason)
        self.assertEqual(out["any"], "true")
        self.assertEqual(out["args"], "-p gpu")
        self.assertEqual(out["gpu"], "true")
        self.assertEqual(out["core"], "false")
        crates, everything, reason = A.affected(G, ["Cargo.lock"])
        out = A.outputs(G, crates, everything, reason)
        self.assertEqual(out["args"], "--workspace")
        self.assertEqual(out["core"], "true")
        crates, everything, reason = A.affected(G, ["README.md"])
        self.assertEqual(A.outputs(G, crates, everything, reason)["any"], "false")


BASE_SOURCE = (
    "//! Crate docs.\n"
    "\n"
    "/// Adds one.\n"
    "pub fn add(x: u32) -> u32 {\n"
    "    // plain note\n"
    "    x + 1 // trailing\n"
    "}\n"
    "/* block */\n"
    "\n"
    "/// Doubles.\n"
    "pub fn double(x: u32) -> u32 {\n"
    '    let s = r#"\n'
    "// kernel line\n"
    '"#;\n'
    "    x * 2\n"
    "}\n"
)


class CommentOnly(unittest.TestCase):
    """Real git diffs in a scratch repository: what is lint only and what is code."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.git("init", "-q")
        for crate in ("core", "net"):
            self.write(f"euhedral-{crate}/src/lib.rs", BASE_SOURCE)
        self.commit("base")

    def git(self, *args):
        cmd = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *args]
        return subprocess.run(cmd, cwd=self.tmp.name, check=True, capture_output=True, text=True).stdout

    def write(self, path, text):
        full = os.path.join(self.tmp.name, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w") as f:
            f.write(text)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def edit(self, path, old, new):
        full = os.path.join(self.tmp.name, path)
        with open(full) as f:
            text = f.read()
        self.assertIn(old, text)
        self.write(path, text.replace(old, new, 1))

    def classify(self):
        """(code crates, lint-only crates) of the working tree committed on top of base."""
        self.commit("change")
        files = self.git("diff", "--name-only", "--no-renames", "HEAD~1..HEAD").split()
        quiet = A.comment_only_files(self.tmp.name, "HEAD~1", "HEAD", False, files)
        crates, _, _, lint = A.classify(G, files, quiet)
        return sorted(crates), sorted(lint)

    def test_a_doc_comment_prose_edit_is_lint_only_and_touches_no_dependent(self):
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds one to a number.")
        self.assertEqual(self.classify(), ([], ["core"]))

    def test_a_plain_comment_edit_and_a_blank_line_are_lint_only(self):
        self.edit("euhedral-core/src/lib.rs", "    // plain note\n", "    // a better note\n\n")
        self.assertEqual(self.classify(), ([], ["core"]))

    def doc_edit(self, source, old, new, path="euhedral-core/src/z.rs"):
        self.committed(path, source)
        self.edit(path, old, new)
        return self.classify()

    def test_a_change_inside_a_doc_code_fence_is_code(self):
        crates, lint = self.doc_edit("/// ```\n/// let x = 1;\n/// ```\npub fn a() {}\n", "let x = 1", "let x = 2")
        self.assertIn("core", crates)
        self.assertEqual(lint, [])

    def test_a_doc_edit_is_code_in_a_file_with_a_fence_anywhere(self):
        source = "/// Prose.\npub fn a() {}\n/// ```\n/// x\n/// ```\npub fn b() {}\n"
        self.assertIn("core", self.doc_edit(source, "Prose.", "Prose, edited.")[0])

    def test_a_plain_comment_edit_is_lint_only_in_a_file_with_a_fence(self):
        source = "// Note.\n/// ```\n/// x\n/// ```\npub fn b() {}\n"
        self.assertEqual(self.doc_edit(source, "// Note.", "// Better note."), ([], ["core"]))

    def test_every_rustdoc_code_form_makes_a_doc_edit_code(self):
        forms = {
            "a fence in a blockquote": "/// > ```\n/// > x\n/// > ```\n/// Prose.\npub fn a() {}\n",
            "an indented block in a blockquote": "/// >     x\n/// Prose.\npub fn a() {}\n",
            "a fence split by attributes": "/// ```\n#[inline]\n/// Prose.\n#[must_use]\n/// ```\npub fn a() {}\n",
            "a fence across a multi-line attribute": "/// ```\n#[cfg_attr(\n    all(),\n    inline\n)]\n/// Prose.\n#[must_use]\n/// ```\npub fn a() {}\n",
            "a space then a tab": "/// \tx\n/// Prose.\npub fn a() {}\n",
            "four spaces after the marker": "///    x\n/// Prose.\npub fn a() {}\n",
            "four spaces and no space": "///     x\n/// Prose.\npub fn a() {}\n",
            "a tilde fence in an inner block": "//! ~~~\n//! x\n//! ~~~\n//! Prose.\n",
            "an unclosed fence": "/// ```\n/// Prose.\npub fn a() {}\n",
        }
        for name, source in forms.items():
            with self.subTest(name):
                crates, lint = self.doc_edit(source, "Prose.", "Prose, edited.")
                self.assertIn("core", crates)
                self.assertEqual(lint, [])
                self.git("reset", "-q", "--hard", "HEAD~2")

    def test_an_include_names_a_file_however_the_path_is_built_or_wrapped(self):
        includes = {
            "a literal": 'include!("h.rs");\n',
            "a built path": 'include!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/h.rs"));\n',
            "a wrapped path": 'const S: &str = include_str!(\n    "sub/h.rs"\n);\n',
        }
        for name, text in includes.items():
            with self.subTest(name):
                self.committed("euhedral-core/src/h.rs", "// note\nfn h() {}\n")
                self.committed("euhedral-core/src/i.rs", text)
                self.edit("euhedral-core/src/h.rs", "// note", "// other")
                self.assertIn("core", self.classify()[0])
                self.git("reset", "-q", "--hard", "HEAD~3")

    def test_a_file_name_listed_outside_an_include_does_not_make_the_file_code(self):
        lister = 'const FILES: &[&str] = &["h.rs", "lib.rs"];\nconst T: &str = include_str!("data.txt");\n// include!("x.rs")\n'
        self.committed("euhedral-core/src/h.rs", "// note\nfn h() {}\n")
        self.committed("euhedral-core/src/scan.rs", lister)
        self.edit("euhedral-core/src/h.rs", "// note", "// other")
        self.assertEqual(self.classify(), ([], ["core"]))

    def test_an_include_after_a_listed_name_still_makes_the_file_code(self):
        lister = 'const FILES: &[&str] = &["h.rs", "lib.rs"];\nconst T: &str = include_str!("data.txt");\ninclude!("h.rs");\n'
        self.committed("euhedral-core/src/h.rs", "// note\nfn h() {}\n")
        self.committed("euhedral-core/src/scan.rs", lister)
        self.edit("euhedral-core/src/h.rs", "// note", "// other")
        self.assertIn("core", self.classify()[0])

    def test_an_include_in_any_bracket_or_with_a_comment_in_it_names_its_file(self):
        includes = {
            "square brackets": 'include!["h.rs"];\n',
            "braces": 'include! { "h.rs" }\n',
            "a comment with a bracket": 'include!(\n    // )\n    "h.rs"\n);\n',
            "brackets in a string": 'include!(concat!("(", "h.rs"));\n',
        }
        for name, text in includes.items():
            with self.subTest(name):
                self.committed("euhedral-core/src/h.rs", "// note\nfn h() {}\n")
                self.committed("euhedral-core/src/i.rs", text)
                self.edit("euhedral-core/src/h.rs", "// note", "// other")
                self.assertIn("core", self.classify()[0])
                self.git("reset", "-q", "--hard", "HEAD~3")

    def test_an_include_with_a_macro_parameter_makes_every_rs_change_code(self):
        self.committed("euhedral-core/src/i.rs", "macro_rules! m { ($f:literal) => { include_str!($f) }; }\n")
        self.edit("euhedral-net/src/lib.rs", "// plain note", "// other note")
        self.assertIn("net", self.classify()[0])

    def test_an_include_that_splits_the_file_name_makes_every_rs_change_code(self):
        self.committed("euhedral-core/src/i.rs", 'include!(concat!("h", ".rs"));\n')
        self.edit("euhedral-net/src/lib.rs", "// plain note", "// other note")
        self.assertIn("net", self.classify()[0])

    def test_an_include_that_ends_the_file_name_in_its_last_piece_names_the_file(self):
        self.committed("euhedral-core/src/lock_scanner.rs", "// note\nfn h() {}\n")
        self.committed("euhedral-core/src/i.rs", 'include!(concat!("lock_", "scanner.rs"));\n')
        self.edit("euhedral-core/src/lock_scanner.rs", "// note", "// other")
        self.assertIn("core", self.classify()[0])

    def test_a_trailing_comment_on_a_code_line_is_code(self):
        self.edit("euhedral-core/src/lib.rs", "x + 1 // trailing", "x + 1 // changed")
        self.assertIn("core", self.classify()[0])

    def test_a_block_comment_edit_is_code(self):
        self.edit("euhedral-core/src/lib.rs", "/* block */", "/* other */")
        self.assertIn("core", self.classify()[0])

    def test_a_code_edit_with_a_comment_edit_in_one_file_is_code(self):
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds two.")
        self.edit("euhedral-core/src/lib.rs", "x + 1 //", "x + 2 //")
        crates, lint = self.classify()
        self.assertIn("core", crates)
        self.assertEqual(lint, [])

    def test_a_comment_edit_in_one_crate_and_a_code_edit_in_another(self):
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds one more.")
        self.edit("euhedral-net/src/lib.rs", "x + 1 //", "x + 3 //")
        self.assertEqual(self.classify(), (["net"], ["core"]))

    def test_a_comment_edit_in_a_crate_a_code_edit_reaches_is_not_lint_only(self):
        self.write("euhedral-ds/src/lib.rs", BASE_SOURCE)
        self.commit("ds")
        self.edit("euhedral-ds/src/lib.rs", "x + 1 //", "x + 3 //")
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds one more.")
        crates, lint = self.classify()
        self.assertIn("core", crates)
        self.assertEqual(lint, [])

    def test_a_new_file_made_only_of_comments_is_code(self):
        self.write("euhedral-core/src/extra.rs", "//! Only a comment.\n")
        self.assertIn("core", self.classify()[0])

    def test_a_deleted_file_is_code(self):
        self.git("rm", "-q", "euhedral-core/src/lib.rs")
        self.assertIn("core", self.classify()[0])

    def test_a_non_rs_file_is_never_lint_only(self):
        self.write("euhedral-core/src/data.txt", "a\n")
        self.commit("data")
        self.write("euhedral-core/src/data.txt", "b\n")
        self.assertIn("core", self.classify()[0])

    def test_a_build_script_is_code(self):
        self.write("euhedral-core/build.rs", "// a\nfn main() {}\n")
        self.commit("build script")
        self.edit("euhedral-core/build.rs", "// a", "// b")
        self.assertIn("core", self.classify()[0])

    def test_a_file_another_crates_build_file_names_is_code_but_its_own_is_not(self):
        g = A.Graph(DIRS, DEPS, {"euhedral-core/src/lib.rs": {"io"}})
        crates, _, _, lint = A.classify(g, ["euhedral-core/src/lib.rs"], {"euhedral-core/src/lib.rs"})
        self.assertEqual((sorted(crates), sorted(lint)), (["bench", "core", "gpu", "graph", "io", "mem"], []))
        own = A.Graph(DIRS, DEPS, {"euhedral-core/src/lib.rs": {"core"}})
        crates, _, _, lint = A.classify(own, ["euhedral-core/src/lib.rs"], {"euhedral-core/src/lib.rs"})
        self.assertEqual((sorted(crates), sorted(lint)), ([], ["core"]))

    def committed(self, path, text):
        self.write(path, text)
        self.commit(f"add {path}")

    def test_a_line_inside_a_raw_string_is_code(self):
        self.edit("euhedral-core/src/lib.rs", "// kernel line", "// other kernel line")
        self.assertIn("core", self.classify()[0])

    def test_a_blank_line_added_inside_a_string_is_code(self):
        self.committed("euhedral-core/src/s.rs", 'const S: &str = "a\nb";\n')
        self.edit("euhedral-core/src/s.rs", "a\nb", "a\n\nb")
        self.assertIn("core", self.classify()[0])

    def test_a_comment_line_that_opens_a_block_comment_is_code(self):
        self.committed("euhedral-core/src/b.rs", "/* a\n// x\n*/\nfn f() {}\n")
        self.edit("euhedral-core/src/b.rs", "// x\n", "// x /*\n")
        self.assertIn("core", self.classify()[0])

    def test_a_line_inside_a_block_comment_is_code(self):
        self.committed("euhedral-core/src/b.rs", "/* a\n// x\n*/\nfn f() {}\n")
        self.edit("euhedral-core/src/b.rs", "// x\n", "// y\n")
        self.assertIn("core", self.classify()[0])

    def test_a_lifetime_or_char_quote_does_not_hide_a_comment(self):
        self.committed("euhedral-core/src/c.rs", "fn f<'a>(x: &'a str) -> char { '\"' }\n// note\n")
        self.edit("euhedral-core/src/c.rs", "// note", "// better note")
        self.assertEqual(self.classify(), ([], ["core"]))

    def test_a_doc_attribute_makes_the_file_code(self):
        self.committed("euhedral-core/src/e.rs", '#[doc = "```"]\n/// let y = 1;\n#[doc = "```"]\npub fn a() {}\n')
        self.edit("euhedral-core/src/e.rs", "/// let y = 1;", "/// let y = 2;")
        self.assertIn("core", self.classify()[0])

    def test_form_feeds_do_not_shift_line_numbers(self):
        self.committed("euhedral-core/src/j.rs", "// a\x0c b\nfn f() {}\n// c\n")
        self.edit("euhedral-core/src/j.rs", "// c", "// d")
        self.assertEqual(self.classify(), ([], ["core"]))

    def test_the_merge_base_path_and_main_publish_a_lint_only_change(self):
        self.write("Cargo.toml", '[workspace]\nresolver = "2"\nmembers = ["euhedral-core", "euhedral-net"]\n')
        for crate in ("core", "net"):
            self.write(f"euhedral-{crate}/Cargo.toml", f'[package]\nname = "euhedral-{crate}"\nversion = "0.0.0"\nedition = "2021"\n')
        self.commit("workspace")
        self.git("checkout", "-q", "-b", "topic")
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds one more.")
        self.commit("comment")
        self.git("checkout", "-q", "-b", "main2", "HEAD~1")
        self.write("euhedral-net/src/other.rs", "fn n() {}\n")  # main moved on: the merge base is the fork point
        self.commit("main moves")
        shards = os.path.join(self.tmp.name, "shards.json")
        out = os.path.join(self.tmp.name, "out")
        with open(shards, "w") as f:
            f.write("[]")
        with contextlib.redirect_stdout(io.StringIO()):
            A.main(["--root", self.tmp.name, "--base", "main2", "--head", "topic", "--merge-base",
                   "--miri-shards", shards, "--github-output", out])
        with open(out) as f:
            published = dict(line.split("=", 1) for line in f.read().splitlines())
        self.assertEqual(
            (published["any"], published["lint_any"], published["lint_crates"], published["miri"]),
            ("false", "true", "euhedral-core", "false"),
        )

    def test_lint_only_crates_are_published_and_select_no_miri_shard(self):
        self.edit("euhedral-core/src/lib.rs", "/// Adds one.", "/// Adds one more.")
        self.commit("change")
        files = ["euhedral-core/src/lib.rs"]
        quiet = A.comment_only_files(self.tmp.name, "HEAD~1", "HEAD", False, files)
        crates, everything, reason, lint = A.classify(G, files, quiet)
        out = A.outputs(G, crates, everything, reason, (), lint)
        self.assertEqual((out["any"], out["args"], out["core"]), ("false", "", "false"))
        self.assertEqual((out["lint_any"], out["lint_packages"], out["lint_crates"]), ("true", "-p core", "core"))
        shards = [{"name": "s", "crate": "core", "seeds": 1, "commands": ["cargo miri test x"]}]
        self.assertEqual(A.miri_selection(G, files, shards, (), quiet), [])
        self.assertEqual(len(A.miri_selection(G, files, shards)), 1)


class Miri(unittest.TestCase):
    SHARDS = [
        {"name": "a", "crate": "core", "seeds": 16, "commands": ["c1", "c2"]},
        {"name": "b", "crate": "graph", "seeds": 4, "commands": ["c3"]},
        {"name": "c", "crate": "ds", "seeds": 1, "canary": True, "commands": ["c4"]},
    ]

    def select(self, *files, old=None):
        old = self.SHARDS if old is None else old
        return A.miri_selection(G, list(files), self.SHARDS, old)

    def names(self, *files, **kw):
        return [s["name"] for s, _ in self.select(*files, **kw)]

    def matrix(self, *files):
        crates, everything, reason = A.affected(G, list(files))
        return A.outputs(G, crates, everything, reason, self.select(*files))

    def test_only_affected_crates_have_shards(self):
        out = self.matrix("euhedral-graph/src/a.rs")
        include = json.loads(out["miri_matrix"])["include"]
        self.assertEqual([(e["name"], e["seeds"], e["commands"]) for e in include], [("b", 4, "c3")])
        self.assertIn("graph is affected", include[0]["reason"])
        self.assertEqual(out["miri"], "true")
        self.assertTrue(out["miri_reasons"].startswith("b: graph is affected"))

    def test_a_lower_layer_brings_the_shards_above(self):
        self.assertEqual(self.names("euhedral-ds/src/a.rs"), ["a", "b", "c"])

    def test_no_shard_when_none_is_affected(self):
        for f in ["README.md", "euhedral-io/src/a.rs", ".github/workflows/cache-warm.yml", "scripts/ci/affected.py"]:
            out = self.matrix(f)
            self.assertEqual((out["miri"], json.loads(out["miri_matrix"])["include"]), ("false", []), f)

    def test_root_build_files_run_every_shard(self):
        for f in ["Cargo.lock", "mise.toml", ".cargo/config.toml", ".github/CODEOWNERS", "scripts/ci/run.sh"]:
            self.assertEqual(self.names(f), ["a", "b", "c"], f)

    def test_the_pinned_nightly_runs_every_shard_and_nothing_else_runs(self):
        self.assertEqual(self.names("scripts/ci/miri-toolchain"), ["a", "b", "c"])
        crates, everything, reason = A.affected(G, ["scripts/ci/miri-toolchain"], workflow_is_everything=False)
        self.assertEqual((crates, everything), (set(), False))
        self.assertIn("nightly", self.select("scripts/ci/miri-toolchain")[0][1])

    def test_the_workflow_runs_the_canary_and_what_the_crates_select(self):
        self.assertEqual(self.names(".github/workflows/ci.yml"), ["c"])
        self.assertIn("canary", self.select(".github/workflows/ci.yml")[0][1])
        self.assertEqual(self.names(".github/workflows/ci.yml", "euhedral-core/src/a.rs"), ["a", "b", "c"])
        self.assertEqual(self.names(".github/workflows/ci.yml", "euhedral-graph/src/a.rs"), ["b", "c"])

    def test_the_gitea_workflow_runs_the_canary_too(self):
        self.assertEqual(self.names(".gitea/workflows/ci.yml"), ["c"])
        why = self.select(".gitea/workflows/ci.yml")[0][1]
        self.assertIn("canary", why)
        self.assertIn(".gitea/workflows/ci.yml", why)
        self.assertEqual(self.names(".gitea/workflows/ci.yml", "euhedral-graph/src/a.rs"), ["b", "c"])

    def test_both_workflows_changed_name_both_in_the_canary_reason(self):
        why = self.select(".github/workflows/ci.yml", ".gitea/workflows/ci.yml")
        self.assertEqual([s["name"] for s, _ in why], ["c"])
        self.assertIn(".github/workflows/ci.yml and .gitea/workflows/ci.yml", why[0][1])

    def test_the_actionlint_labels_run_no_shard(self):
        self.assertEqual(self.names(".github/actionlint.yaml"), [])

    def test_the_gitea_directory_runs_every_shard_but_the_workflow(self):
        for f in [".gitea/CODEOWNERS", ".gitea/workflows/other.yml"]:
            self.assertEqual(self.names(f), ["a", "b", "c"], f)

    def test_a_shard_the_pull_request_drops_or_changes_still_runs_with_the_base_definition(self):
        base = self.SHARDS
        dropped = [s for s in base if s["name"] != "a"]
        # Only "a" (crate core) is dropped: a change to core still runs it, as the base has it.
        got = A.miri_selection(G, ["euhedral-core/src/a.rs"], dropped, base)
        self.assertEqual(sorted(s["name"] for s, _ in got), ["a", "b"])
        self.assertIn(base[0], [s for s, _ in got])
        neutered = [dict(base[0], commands=["true"])] + base[1:]
        got = A.miri_selection(G, ["euhedral-core/src/a.rs"], neutered, base)
        self.assertIn(base[0]["commands"], [s["commands"] for s, _ in got])

    def test_a_base_shard_whose_crate_the_pull_request_renamed_still_runs(self):
        # The workspace G has no package "old": the pull request renamed it and pointed its own shard at the new name.
        base = self.SHARDS + [{"name": "x", "crate": "old", "seeds": 1, "commands": ["-p old t"]}]
        mine = self.SHARDS + [{"name": "x", "crate": "kore", "seeds": 1, "commands": ["-p kore matches_nothing"]}]
        got = A.miri_selection(G, ["euhedral-gpu/src/a.rs"], mine, base)
        self.assertIn(["-p old t"], [s["commands"] for s, _ in got])

    def test_the_shards_kept_are_the_base_tips_not_the_merge_bases(self):
        merge_base = [self.SHARDS[1], self.SHARDS[2]]
        tip = self.SHARDS
        dropped = merge_base
        got = A.miri_selection(G, ["euhedral-core/src/a.rs"], dropped, merge_base, frozenset(), tip)
        self.assertIn("a", [s["name"] for s, _ in got])

    def test_the_workflow_without_a_canary_runs_no_shard(self):
        shards = [{k: v for k, v in s.items() if k != "canary"} for s in self.SHARDS]
        self.assertEqual(A.miri_selection(G, [".github/workflows/ci.yml"], shards, shards), [])

    def test_the_shards_file_runs_the_shards_added_or_changed(self):
        shards_file = "scripts/ci/miri-shards.json"
        self.assertEqual(self.names(shards_file), [])
        changed = [dict(self.SHARDS[0], seeds=4), self.SHARDS[1], self.SHARDS[2]]
        self.assertEqual(self.names(shards_file, old=changed), ["a", "a (base definition)"])
        self.assertIn("new or changed", self.select(shards_file, old=changed)[0][1])
        self.assertEqual(self.names(shards_file, old=self.SHARDS[:2]), ["c"])
        self.assertEqual(self.names(shards_file, old=[]), ["a", "b", "c"])

    def test_the_shards_file_adds_to_what_the_crates_select(self):
        changed = [self.SHARDS[0], dict(self.SHARDS[1], seeds=16), self.SHARDS[2]]
        names = self.names("scripts/ci/miri-shards.json", "euhedral-core/src/a.rs", old=changed)
        self.assertEqual(names, ["a", "b", "b (base definition)"])
        why = dict((s["name"], w) for s, w in self.select("scripts/ci/miri-shards.json", "euhedral-gpu/src/x.rs", old=changed))
        self.assertEqual(list(why), ["b", "b (base definition)"])
        self.assertIn("new or changed", why["b"])

    def test_gitea_sysroot_warmup_workflow_does_not_select_shards(self):
        path = ".gitea/workflows/miri-cache-warm.yml"
        self.assertEqual(self.names(path), [])

    def test_miri_rule_and_launcher_changes_run_all_shards(self):
        for path in ("tools/miri/BUILD.bazel", "tools/miri/toolchain/pin.bzl",
                     "scripts/ci/miri_build.py", "scripts/ci/run_miri_shard.py"):
            with self.subTest(path=path):
                self.assertEqual(self.names(path), ["a", "b", "c"])

    def test_current_matrix_rows_select_their_named_bazel_shard_and_seed_range(self):
        shard = {**self.SHARDS[0], "name": "Core: pins / lifecycle", "seeds": 12}
        rows = A.miri_matrix([(shard, "changed")])["include"]
        self.assertEqual([miri_test_arguments(row, [shard]) for row in rows], [
            ["//tools/miri:core_pins_lifecycle_seeds_0_6"],
            ["//tools/miri:core_pins_lifecycle_seeds_6_12"],
        ])

    def test_removed_and_changed_shards_pass_the_base_inputs_as_one_argument(self):
        shard = {**self.SHARDS[0], "commands": ["cargo miri test -p core --lib -- --exact 'test_name'"]}
        row = A.miri_matrix([(shard, "changed")])["include"][0]
        tagged_shard = {**shard, "name": shard["name"] + A.BASE_DEFINITION_TAG}
        tagged = A.miri_matrix([(tagged_shard, "changed")])["include"][0]
        changed = {**shard, "commands": ["cargo miri test -p core --lib -- changed"]}
        for base_row, current, validate_names in (
            (row, [], True),
            (tagged, [], True),
            (row, [changed], True),
            (tagged, [changed], False),
        ):
            with self.subTest(row=base_row, validate_names=validate_names):
                target, arg = miri_test_arguments(base_row, current)
                self.assertEqual(target, "//tools/miri:historical")
                self.assertEqual(
                    json.loads(arg.removeprefix("--test_arg=")),
                    [row["commands"], row["seed_range"], validate_names],
                )
        bogus = {**row, "miriflags": "-Zmiri-disable-isolation"}
        with self.assertRaisesRegex(ValueError, "invalid Miri flags"):
            miri_test_arguments(bogus, [])

    def test_miri_leases_cover_cold_setup_and_preserve_larger_shard_requests(self):
        for request, expected in (("2G", "4096M"), ("6G", "6144M"), ("4608M", "4608M")):
            with self.subTest(memory=request):
                shard = {**self.SHARDS[0], "mem": request, "seeds": 12}
                rows = A.miri_matrix([(shard, "selected base definition")])["include"]
                self.assertEqual([row["bazel_mem"] for row in rows], [expected, expected])
                self.assertEqual(rows[0]["mem"], request)
        self.assertEqual(gitea_bazel_options({"mem": "2G"}), [
            "--local_resources=memory=2867", "--test_timeout=360",
        ])
        self.assertEqual(gitea_bazel_options({"bazel_mem": "6144M"})[0], "--local_resources=memory=4300")

    def test_every_reason_is_given(self):
        for f in [["euhedral-core/src/a.rs"], ["Cargo.lock"], ["scripts/ci/miri-toolchain"], [".github/workflows/ci.yml"]]:
            self.assertTrue(all(why for _, why in self.select(*f)), f)

    def test_commands_are_newline_joined(self):
        self.assertEqual(json.loads(self.matrix("euhedral-core/src/a.rs")["miri_matrix"])["include"][0]["commands"], "c1\nc2")

    def test_all_asks_for_every_shard(self):
        self.assertEqual([s["name"] for s, _ in A.miri_everything(self.SHARDS, "on demand")], ["a", "b", "c"])

    def test_the_real_shards_name_workspace_crates_only(self):
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, "miri-shards.json")) as f:
            shards = json.load(f)
        self.assertTrue(shards)
        for s in shards:
            self.assertTrue(s["name"] and s["commands"], s)
            self.assertTrue(all(c.startswith("cargo miri test ") for c in s["commands"]), s)
            self.assertTrue(all(f"-p {s['crate']} " in c for c in s["commands"]), s)
        self.assertEqual(A.shard_problems(shards), [])
        self.assertEqual([s["name"] for s in shards if s.get("canary")], ["hardware-utils: CPU sets"])

    def test_seeds_are_split_into_jobs_that_cover_the_range_once(self):
        self.assertEqual(A.seed_ranges(1), [(0, 1)])
        self.assertEqual(A.seed_ranges(4), [(0, 4)])
        self.assertEqual(A.seed_ranges(8), [(0, 8)])
        self.assertEqual(A.seed_ranges(16), [(0, 8), (8, 16)])
        self.assertEqual(A.seed_ranges(20), [(0, 7), (7, 14), (14, 20)])
        for n in range(1, 70):
            ranges = A.seed_ranges(n)
            self.assertEqual([i for lo, hi in ranges for i in range(lo, hi)], list(range(n)), n)
            self.assertTrue(all(0 < hi - lo <= A.SEEDS_PER_JOB for lo, hi in ranges), n)

    def test_a_shard_with_many_seeds_is_several_jobs_that_ask_for_their_own_cores(self):
        include = json.loads(self.matrix("euhedral-core/src/a.rs")["miri_matrix"])["include"]
        jobs = [e for e in include if e["name"].startswith("a")]
        self.assertEqual([(e["name"], e["seeds"], e["cpu"], e["seed_range"]) for e in jobs],
                         [("a (seeds 0..8)", 8, 8, "0..8"), ("a (seeds 8..16)", 8, 8, "8..16")])
        self.assertEqual({e["commands"] for e in jobs}, {"c1\nc2"})
        self.assertIn("-Zmiri-many-seeds=8..16 ", jobs[1]["miriflags"])
        self.assertIn("-Zmiri-ignore-leaks", jobs[1]["miriflags"])
        self.assertEqual(jobs[0]["mem"], A.MIRI_MEM)

    def test_a_shard_can_name_its_memory(self):
        shards = [{**self.SHARDS[1], "mem": "3G", "commands": ["cargo miri test -p graph --lib"]}]
        [entry] = A.miri_matrix([(shards[0], "why")])["include"]
        self.assertEqual((entry["mem"], entry["cpu"], entry["seed_range"]), ("3G", 4, "0..4"))
        self.assertTrue(A.shard_problems([{**shards[0], "mem": "lots"}]))
        self.assertEqual(A.shard_problems(shards), [])

    def test_a_shard_needs_its_seeds_a_name_and_miri_commands(self):
        good = {"name": "a", "crate": "core", "seeds": 4, "commands": ["cargo miri test -p core --lib"]}
        self.assertEqual(A.shard_problems([good]), [])
        for bad in [
            {**good, "seeds": 0},
            {**good, "seeds": "4"},
            {**good, "seeds": True},
            {k: v for k, v in good.items() if k != "seeds"},
            {**good, "commands": ["cargo +nightly miri test -p core --lib"]},
            {**good, "commands": []},
            {**good, "crate": ""},
            {**good, "canary": False},
            {**good, "name": "a (base definition)"},
            {**good, "name": "a (base definition) extra"},
        ]:
            self.assertTrue(A.shard_problems([bad]), bad)
        self.assertTrue(A.shard_problems([good, good]), "a name is used once")
        self.assertTrue(A.shard_problems([{**good, "canary": True}, {**good, "name": "b", "canary": True}]), "one canary")


class Manifests(unittest.TestCase):
    """The graph read from Cargo.toml files in a scratch workspace, with no cargo."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def write(self, path, text):
        full = os.path.join(self.tmp.name, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w") as f:
            f.write(text)

    def workspace(self, members, root_extra=""):
        self.write("Cargo.toml", f"[workspace]\nmembers = {json.dumps(members)}\n{root_extra}")

    def member(self, name, path=None, body=""):
        self.write(f"{path or name}/Cargo.toml", f'[package]\nname = "{name}"\n{body}')

    def test_reads_path_dependencies_in_every_table_and_ignores_the_rest(self):
        self.workspace(["a", "b", "c", "d"])
        self.member("a")
        self.member("b", body='[dependencies]\na = { path = "../a" }\nserde = "1"\nb = { path = "." }\n')
        self.member("c", body='[dev-dependencies]\nb = { path = "../b" }\n[target.\'cfg(unix)\'.build-dependencies]\na = { path = "../a" }\n')
        self.member("d", body='[dependencies.c]\npath = "../c"\n[dependencies]\nx = { path = "../outside" }\n')
        g = A.Graph.load(self.tmp.name)
        self.assertEqual(g.deps, {"a": set(), "b": {"a"}, "c": {"a", "b"}, "d": {"c"}})
        self.assertEqual(g.dirs, {"a": "a", "b": "b", "c": "c", "d": "d"})

    def test_a_member_in_a_subdirectory_is_found_by_its_path(self):
        self.workspace(["tools/x", "y"])
        self.member("x", "tools/x", '[dependencies]\ny = { path = "../../y" }\n')
        self.member("y")
        g = A.Graph.load(self.tmp.name)
        self.assertEqual((g.dirs, g.deps), ({"x": "tools/x", "y": "y"}, {"x": {"y"}, "y": set()}))

    def test_a_workspace_it_cannot_read_is_an_error_not_a_guess(self):
        plain = '[dependencies]\na = { path = "../a" }\n'
        inherited = '[dependencies]\na = { workspace = true }\n'
        self.member("a")
        for name, members, extra, body in [
            ("a member glob", ["*"], "", plain),
            ("workspace dependencies", ["a", "b"], '[workspace.dependencies]\na = { path = "a" }\n', plain),
            ("an inherited dependency", ["a", "b"], "", inherited),
            ("no members", [], "", plain),
        ]:
            with self.subTest(name):
                self.member("b", body=body)
                self.workspace(members, extra)
                with self.assertRaises(ValueError):
                    A.Graph.load(self.tmp.name)

    def test_the_real_workspace_loads(self):
        g = A.Graph.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
        self.assertIn("euhedral-core", g.dirs)
        self.assertIn("euhedral-core", g.deps["euhedral-graph"])


if __name__ == "__main__":
    unittest.main()
