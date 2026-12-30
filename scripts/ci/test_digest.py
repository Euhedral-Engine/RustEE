"""Digest behavior across analysis roots, external inputs and execution options."""

from pathlib import Path
import tempfile
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from action_graph import ActionGraph, SourceInputs
from digest import compute, metadata


class DigestTests(unittest.TestCase):
    def setUp(self):
        self.sandbox = tempfile.TemporaryDirectory()
        self.addCleanup(self.sandbox.cleanup)
        self.workspace = Path(self.sandbox.name)
        (self.workspace / "leaf.rs").write_text("leaf")
        (self.workspace / "shared.rs").write_text("shared")

    def graph(self, symlink_key="machine-specific", compile_key="compiler"):
        return ActionGraph({
            "targets": [{"id": 1, "label": "//:leaf"}, {"id": 2, "label": "//:shared"}],
            "configuration": [{"id": 1, "mnemonic": "k8-fastbuild", "checksum": "checksum"}],
            "pathFragments": [
                {"id": 1, "label": "leaf.rs"}, {"id": 2, "label": "shared.rs"},
                {"id": 3, "label": "derived"}, {"id": 4, "label": "runfiles"},
            ],
            "artifacts": [{"id": i, "pathFragmentId": i} for i in range(1, 5)],
            "depSetOfFiles": [
                {"id": 1, "directArtifactIds": [1, 3]},
                {"id": 2, "directArtifactIds": [2]},
            ],
            "actions": [
                {"targetId": 1, "configurationId": 1, "mnemonic": "SourceSymlinkManifest",
                 "actionKey": symlink_key, "inputDepSetIds": [1], "outputIds": [4]},
                {"targetId": 1, "configurationId": 1, "mnemonic": "SymlinkTree",
                 "actionKey": symlink_key, "inputDepSetIds": [1], "outputIds": []},
                {"targetId": 1, "configurationId": 1, "mnemonic": "TestRunner",
                 "actionKey": "test", "inputDepSetIds": [1], "outputIds": []},
                {"targetId": 2, "configurationId": 1, "mnemonic": "Rustc",
                 "actionKey": compile_key, "inputDepSetIds": [2], "outputIds": [3]},
            ],
        })

    def digest(self, graph, root):
        return graph.digest([root], SourceInputs(self.workspace, self.workspace), {})

    def test_symlink_action_keys_do_not_depend_on_output_base(self):
        self.assertEqual(self.digest(self.graph("base-a"), "//:leaf"),
                         self.digest(self.graph("base-b"), "//:leaf"))
        self.assertNotEqual(self.digest(self.graph(compile_key="before"), "//:leaf"),
                            self.digest(self.graph(compile_key="after"), "//:leaf"))

    def test_only_targets_reachable_from_edited_input_change(self):
        graph = self.graph()
        leaf = self.digest(graph, "//:leaf")
        shared = self.digest(graph, "//:shared")
        (self.workspace / "leaf.rs").write_text("new leaf")
        self.assertNotEqual(leaf, self.digest(graph, "//:leaf"))
        self.assertEqual(shared, self.digest(graph, "//:shared"))
        leaf = self.digest(graph, "//:leaf")
        (self.workspace / "shared.rs").write_text("new shared")
        self.assertNotEqual(leaf, self.digest(graph, "//:leaf"))
        self.assertNotEqual(shared, self.digest(graph, "//:shared"))

    def test_non_test_root_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no TestRunner action"):
            self.graph().digest(["//:shared"], SourceInputs(self.workspace, self.workspace), {}, "TestRunner")

    def test_external_repo_content_id_ignores_checkout_location(self):
        path = "external/tool/bin"
        (self.workspace / "external").mkdir()
        root = self.workspace / "external/tool"
        for location, version in (("first", "a"), ("second", "a"), ("third", "b")):
            destination = self.workspace / location / (version * 64) / "uuid"
            destination.mkdir(parents=True)
            (destination / "bin").write_bytes(b"artifact")
            if root.is_symlink():
                root.unlink()
            root.symlink_to(destination, target_is_directory=True)
            self.assertEqual(SourceInputs(self.workspace, self.workspace).digest(path),
                             f"repo:{version * 64}:bin")

    def test_manifest_identity_uses_content_hash_instead_of_mtime(self):
        name = "external/+data_manifest+archive/content"
        path = self.workspace / name
        path.parent.mkdir(parents=True)
        path.write_text(f"{'a' * 64} 123 100 first\n")
        before = SourceInputs(self.workspace, self.workspace).digest(name)
        path.write_text(f"{'a' * 64} 123 200 first\n")
        self.assertEqual(before, SourceInputs(self.workspace, self.workspace).digest(name))
        path.write_text(f"{'b' * 64} 123 200 first\n")
        self.assertNotEqual(before, SourceInputs(self.workspace, self.workspace).digest(name))
        path.unlink()
        with self.assertRaises(OSError):
            SourceInputs(self.workspace, self.workspace).digest(name)

    def test_hardware_and_data_failures_leave_targets_uncached(self):
        (self.workspace / ".bazelrc").touch()
        (self.workspace / ".bazelversion").touch()
        bazel = Mock()
        bazel.output_base.return_value = self.workspace
        bazel.query.side_effect = [
            ["//:leaf", "//:device"],
            [],
            ["//:device"],
        ]
        image = "test@sha256:" + "a" * 64
        rows = {
            "audio": {"step": "linux-audio", "kind": "test", "targets": ["//:leaf"],
                      "flags": [], "inputs": ["missing-audio-library"]},
            "device": {"step": "device", "kind": "test", "targets": ["//:device"], "flags": []},
        }
        with patch.dict("os.environ", {"CI_DIGEST_DEVICE": "1"}), patch(
            "digest.gpu_identity", side_effect=OSError("GPU is not attached")
        ), patch("sys.stderr"):
            self.assertEqual({}, compute(self.workspace, bazel, rows, image))
        bazel.graph.assert_not_called()

    def test_sizing_changes_do_not_change_execution_identity(self):
        (self.workspace / ".bazelrc").touch()
        (self.workspace / ".bazelversion").touch()
        row = {"kind": "test", "targets": ["//:leaf"], "flags": ["--config=ci"], "memory": "3G"}
        before = metadata(self.workspace, row, "image", None)
        row.update(memory="5G", note="a new note")
        self.assertEqual(before, metadata(self.workspace, row, "image", None))
        row["flags"].append("--test_arg=filter")
        self.assertNotEqual(before, metadata(self.workspace, row, "image", None))


if __name__ == "__main__":
    unittest.main()
