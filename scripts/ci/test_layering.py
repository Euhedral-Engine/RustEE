#!/usr/bin/python3
"""Every member file may name its own package and its direct workspace dependencies."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from affected import Graph  # noqa: E402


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
