"""Digest behavior across analysis roots, external inputs and execution options."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import sys
from threading import Event
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from action_graph import ActionGraph, SourceInputs, file_key
from catalog import NORMAL_TESTS, inventory
from proof_digest import proof_inventory
from digest import compact_catalog, compute, gpu_identity, main, metadata, test_settings
from pick_workflow import catalog_names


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

    def test_parallel_reads_preserve_serial_digests_and_reuse_each_source_across_roots(self):
        graph = self.graph()
        expected = {root: self.digest(graph, root) for root in ("//:leaf", "//:shared")}
        leaf_started = Event()
        shared_read = Event()

        def read(path):
            if path.name == "leaf.rs":
                leaf_started.set()
                self.assertTrue(shared_read.wait(10), "shared source never read while leaf was pending")
                return file_key(path)
            self.assertTrue(leaf_started.wait(10), "leaf source never started alongside shared source")
            key = file_key(path)
            shared_read.set()
            return key

        with ThreadPoolExecutor(max_workers=2) as pool, patch("action_graph.file_key", side_effect=read) as reads:
            scheduler = Mock(wraps=pool)
            sources = SourceInputs(self.workspace, self.workspace, scheduler)
            for root in ("//:leaf", "//:shared", "//:leaf"):
                self.assertEqual(graph.digest([root], sources, {}), expected[root])
            names = ["leaf.rs", "shared.rs"]
            self.assertCountEqual([call.args[1] for call in scheduler.submit.call_args_list], names)
            self.assertCountEqual([call.args[0].name for call in reads.call_args_list], names)

    def test_a_missing_parallel_input_affects_only_dependent_roots_and_can_be_read_again(self):
        graph = self.graph()
        leaf = self.workspace / "leaf.rs"
        leaf.unlink()
        with ThreadPoolExecutor(max_workers=2) as pool:
            sources = SourceInputs(self.workspace, self.workspace, pool)
            with self.assertRaises(FileNotFoundError):
                graph.digest(["//:leaf"], sources, {})
            self.assertEqual(graph.digest(["//:shared"], sources, {}), self.digest(graph, "//:shared"))
            leaf.write_text("recovered")
            self.assertEqual(graph.digest(["//:leaf"], sources, {}), self.digest(graph, "//:leaf"))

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

    def test_only_selected_behavioral_rc_settings_change_identity(self):
        rc = self.workspace / ".bazelrc"
        rc.write_text("build --test_tag_filters=-gpu,-exclusive\nbuild:ci --test_arg=--exact\n")
        options = test_settings(self.workspace, ["--config=ci"])
        with rc.open("a") as stream:
            stream.write("# comment\nbuild:ci --local_resources=cpu=4\n"
                         "build:windows --test_env=WINDOWS_ONLY=1\n")
        self.assertEqual(options, test_settings(self.workspace, ["--config=ci"]))
        with rc.open("a") as stream:
            stream.write("build:ci --test_arg=filter\n")
        self.assertNotEqual(options, test_settings(self.workspace, ["--config=ci"]))

    def test_space_separated_rc_values_affect_settings_and_target_validation(self):
        rc = self.workspace / ".bazelrc"
        rc.write_text("test:ci --test_filter foo --test_tag_filters gpu --test_arg --exact\n")
        before = test_settings(self.workspace, ["--config", "ci"])
        self.assertEqual(("--test_filter=foo", "--test_tag_filters=gpu", "--test_arg=--exact"), before)
        rc.write_text("test:ci --test_filter bar --test_tag_filters gpu --test_arg --exact\n")
        self.assertNotEqual(before, test_settings(self.workspace, ["--config=ci"]))
        bazel = Mock()
        bazel.query.side_effect = lambda expression: ["//:ordinary"] if expression.startswith("kind(") else []
        with self.assertRaisesRegex(ValueError, "non-manual test matching"):
            compute(self.workspace, bazel, {
                "linux-tests/:ordinary": {
                    "step": "linux-tests", "kind": "test", "targets": ["//:ordinary"], "flags": ["--config=ci"],
                },
            }, "test@sha256:" + "a" * 64)

    def test_ineligible_explicit_test_fails_before_platform_or_hardware_fallback(self):
        (self.workspace / ".bazelrc").write_text(
            "build --test_tag_filters=-gpu,-exclusive\nbuild:gpu --test_tag_filters=gpu\n"
        )
        bazel = Mock()
        bazel.query.side_effect = lambda expression: (
            ["//:gpu"] if ")gpu(" in expression else ["//:gpu", "//:ordinary"]
            if expression.startswith("kind(") else []
        )
        image = "test@sha256:" + "a" * 64
        for step, target, flags in (
            ("release-core", "//:gpu", ["--config=release"]),
            ("device", "//:ordinary", ["--config=gpu"]),
            ("windows-cuda", "//:ordinary",
             ["--platforms=@euhedral_build//platforms:windows_x86_64", "--test_tag_filters=gpu"]),
            ("linux-audio", "//:missing", ["--config=audio"]),
        ):
            with self.subTest(step=step), self.assertRaisesRegex(ValueError, "non-manual test"):
                compute(self.workspace, bazel, {
                    step: {"step": step, "kind": "test", "targets": [target], "flags": flags},
                }, image)
        bazel.graph.assert_not_called()

    def test_invalid_target_exits_the_digest_step_with_failure(self):
        with patch("sys.argv", ["digest.py"]), patch("digest.inventory", return_value={}), patch(
            "digest.compute", side_effect=ValueError("release-core: missing test")
        ), patch("digest.emit") as emit, patch("sys.stderr") as stderr, self.assertRaises(SystemExit) as error:
            main()
        self.assertEqual(1, error.exception.code)
        self.assertIn("release-core: missing test", stderr.write.call_args.args[0])
        emit.assert_called_once_with("catalog", {})

    def test_gpu_identity_is_bound_to_visible_device_order(self):
        first = "GPU-12345678-1234-1234-1234-123456789abc"
        second = "GPU-12345678-1234-1234-1234-abcdefabcdef"
        with patch.dict("os.environ", {"CUDA_VISIBLE_DEVICES": f"{second},{first}"}), patch(
            "digest.subprocess.run",
            return_value=Mock(stdout=f"{first}, A, 600.1\n{second}, B, 600.1\n"),
        ):
            self.assertEqual([("B", "600.1"), ("A", "600.1")], gpu_identity())
        for row in (f"{first}, N/A, 600.1", f"{first}, A, N/A", "", f"{first}, A,"):
            with self.subTest(row=row), patch.dict("os.environ", {"CUDA_VISIBLE_DEVICES": first}), patch(
                "digest.subprocess.run", return_value=Mock(stdout=row)
            ), self.assertRaises(ValueError):
                gpu_identity()
        with patch.dict("os.environ", {"CUDA_VISIBLE_DEVICES": "0"}), self.assertRaises(ValueError):
            gpu_identity()

    def test_wrapper_changes_only_invalidate_jobs_that_run_it(self):
        for path in (".bazelversion", "scripts/ci/run_miri_shard.py", "scripts/ci/run_selected.py"):
            file = self.workspace / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.touch()
        (self.workspace / "Cargo.toml").write_text('[workspace]\nmembers = ["crate"]\n')
        (self.workspace / "crate").mkdir()
        (self.workspace / "crate/Cargo.toml").write_text(
            '[package]\nname = "crate"\n[package.metadata.verus]\nverify = true\n'
        )
        (self.workspace / "crate/verus-files.toml").write_text('proven = ["src/lib.rs"]\n')
        (self.workspace / "scripts/ci/miri-shards.json").write_text(
            '[{"name":"sample","commands":["cargo miri test -p crate"],"seeds":1}]'
        )
        rows = inventory(self.workspace, lambda expression: ["//crate:unit_test"] if expression == NORMAL_TESTS else [])
        linux, windows, miri = ("linux-tests/crate:unit_test", "windows-tests/crate:unit_test", "miri/sample_seeds_0_1")
        before = {name: metadata(self.workspace, rows[name], "image", None) for name in (linux, windows, miri)}
        (self.workspace / "scripts/ci/run_selected.py").write_text("# changed execution wrapper")
        for name in (linux, miri):
            self.assertNotEqual(before[name], metadata(self.workspace, rows[name], "image", None))
        self.assertEqual(before[windows], metadata(self.workspace, rows[windows], "image", None))

    def test_verus_roots_run_in_the_staged_workspace_and_fail_safe(self):
        bazel = Mock()
        image = "test@sha256:" + "a" * 64
        for row in proof_inventory(Path(__file__).resolve().parents[2]).values():
            for name in (*row["harness"], ".bazelversion"):
                path = self.workspace / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
        rows = proof_inventory(Path(__file__).resolve().parents[2])
        with patch("digest.proof_digests", return_value={}) as staged:
            self.assertEqual({}, compute(self.workspace, bazel, rows, image))
        sent = staged.call_args.args[2]
        self.assertEqual({name: roots for name, (roots, _) in sent.items()}, {
            "verus/euhedral-weak-memory": ["//:weak"],
            "verus/euhedral-data-structures": ["//:structures"],
            "verus/euhedral-core": ["//:core"],
        })
        self.assertIn("scripts/verus/probes.py", sent["verus/euhedral-weak-memory"][1]["harness"])
        self.assertNotIn("scripts/verus/probes.py", sent["verus/euhedral-core"][1]["harness"])
        for row in rows.values():
            row["memory_gib"] = 4
        with patch("digest.proof_digests", return_value={}) as resized:
            self.assertEqual({}, compute(self.workspace, bazel, rows, image))
        self.assertEqual(sent, resized.call_args.args[2])
        bazel.graph.assert_not_called()

    def test_probe_driver_mode_changes_weak_proof_execution_identity(self):
        from proof_digest import PROBE_DRIVER, proof_inventory

        rows = proof_inventory(Path(__file__).resolve().parents[2])
        weak = rows["verus/euhedral-weak-memory"]
        core = rows["verus/euhedral-core"]
        for name in (*weak["harness"], ".bazelversion"):
            path = self.workspace / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("unchanged input")
        driver = self.workspace / PROBE_DRIVER
        driver.chmod(0o644)
        before = metadata(self.workspace, weak, "image", None)
        core_before = metadata(self.workspace, core, "image", None)
        driver.chmod(0o755)
        self.assertNotEqual(before, metadata(self.workspace, weak, "image", None))
        self.assertEqual(core_before, metadata(self.workspace, core, "image", None))

    def test_catalog_round_trips_with_shared_check_prefixes(self):
        names = ["linux-tests/first:one", "linux-tests/first:two", "device/card:check"]
        self.assertEqual(compact_catalog(names), {
            "device": ["card:check"], "linux-tests": ["first:one", "first:two"],
        })
        self.assertEqual(catalog_names(compact_catalog(names)), sorted(names))
        self.assertEqual(catalog_names(names), names)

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
