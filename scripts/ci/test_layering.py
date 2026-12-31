#!/usr/bin/python3
"""Every member file may name its own package and its direct workspace dependencies."""

import os
from pathlib import Path
import re
import subprocess
import tomllib
import unittest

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
    """Direct dependency relationships between workspace members."""

    def __init__(self, dirs, deps):
        self.dirs = dirs
        self.deps = deps  # name -> set of workspace crates it depends on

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
            if re.search(r"[*?\[\{]", member):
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
        return cls({name: path for path, name in by_dir.items()}, deps)

    def crate_of(self, path):
        """The crate whose directory holds `path`, the longest directory winning."""
        best = None
        for name, d in self.dirs.items():
            if d not in ("", ".") and path.startswith(d + "/"):
                if best is None or len(d) > len(self.dirs[best]):
                    best = name
        return best


def undeclared_names(graph, owner):
    """Match whole package names and Rust crate identifiers."""
    others = graph.dirs.keys() - graph.deps[owner] - {owner}
    names = {name.replace("-", separator) for name in others for separator in ("-", "_")}
    if not names:
        return None
    alternatives = "|".join(map(re.escape, sorted(names)))
    return re.compile(rf"(?<![\w-])(?:{alternatives})(?![\w-])", re.IGNORECASE)


class Layering(unittest.TestCase):
    def test_bazel_can_select_each_members_own_clippy_configuration(self):
        root = Path(__file__).resolve().parents[2]
        graph = Graph.load(root)
        packages = tomllib.loads((root / "bazel_gen.toml").read_text()).get("packages", {})
        # The Clippy label flag needs a source target in the declaring package.
        owners = {name for name, directory in graph.dirs.items() if (root / directory / "clippy.toml").is_file()}
        configured = {name for name, package in packages.items() if "clippy.toml" in package.get("compile_data", [])}
        self.assertEqual(owners, configured)

    def test_member_files_name_only_direct_dependencies(self):
        root = Path(__file__).resolve().parents[2]
        graph = Graph.load(root)
        checks = {name: undeclared_names(graph, name) for name in graph.dirs}
        paths = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", *graph.dirs.values()],
            cwd=root,
        )
        self.assertTrue(paths, "no workspace files found")
        findings = []
        for relative in os.fsdecode(paths).split("\0")[:-1]:
            pattern = checks[graph.crate_of(relative)]
            if pattern is None:
                continue
            path = root / relative
            text = os.readlink(path) if path.is_symlink() else path.read_bytes().decode(errors="replace")
            if match := pattern.search(relative):
                findings.append(f"{relative}: path names undeclared workspace crate {match[0]}")
            for number, line in enumerate(text.splitlines(), 1):
                for name in sorted(set(pattern.findall(line))):
                    findings.append(f"{relative}:{number}: undeclared workspace crate {name}")
        if findings:
            self.fail("\n".join(findings))

    def test_only_whole_names_of_undeclared_members_are_rejected(self):
        graph = Graph(
            {"euhedral-top": "top", "euhedral-mid": "mid", "euhedral-low": "low", "euhedral-peer": "peer"},
            {"euhedral-top": {"euhedral-mid"}, "euhedral-mid": {"euhedral-low"}, "euhedral-low": set(),
             "euhedral-peer": set()},
        )
        check = undeclared_names(graph, "euhedral-top")
        for text in ["use euhedral_low::Type;", "//euhedral-peer:target", "../euhedral-low/README.md",
                     "use euhedral-peer's API", "`euhedral_peer`"]:
            self.assertRegex(text, check)
        for text in ["euhedral-top", "euhedral_top", "euhedral-mid", "euhedral_mid", "euhedral-lowest",
                     "my_euhedral_peer", "euhedral_low_level", "euhedral-peer-tools"]:
            self.assertNotRegex(text, check)


if __name__ == "__main__":
    unittest.main()
