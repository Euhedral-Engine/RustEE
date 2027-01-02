"""Workspace proof input and selection behavior."""

from pathlib import Path
import shutil
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest

SCRIPTS = Path(__file__).resolve().parent
sys.path[:0] = [str(SCRIPTS), str(SCRIPTS.parent / "ci")]
from inventory import discover, matrix, stage
from pick_workflow import remaining_work, verus_groups
from proof_digest import proof_inventory


class InventoryTests(unittest.TestCase):
    def setUp(self):
        work = SCRIPTS.parents[1] / "target"
        work.mkdir(exist_ok=True)
        temporary = TemporaryDirectory(dir=work)
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def write(self, path, value=""):
        destination = self.root / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(value, encoding="utf-8")

    def member(self, name, *, verified=False, extra=""):
        manifest = f'[package]\nname = "{name}"\n'
        if verified:
            manifest += '[package.metadata.verus]\nverify = true\n'
            self.write(f"{name}/verus-files.toml", 'proven = ["src/lib.rs"]\n')
        self.write(f"{name}/Cargo.toml", manifest + extra)
        self.write(f"{name}/src/lib.rs", f"// {name}")

    def workspace(self, members, extra=""):
        self.write("Cargo.toml", f"[workspace]\nmembers = {members!r}\n" + extra)

    def test_new_proof_root_joins_selection_and_stages_its_dependency_closure(self):
        self.workspace(["euhedral-weak-memory", "support", "new-proof", "higher"],
                       '[workspace.dependencies]\nsupport = { path = "support" }\n')
        self.member("euhedral-weak-memory", verified=True)
        self.member("support", extra='[build-dependencies]\nweak = { package = "euhedral-weak-memory", path = "../euhedral-weak-memory" }\n')
        self.member("new-proof", verified=True, extra='[dependencies]\nsupport.workspace = true\n[features]\nverus = []\n')
        self.member("higher", extra='[dependencies]\nnew-proof = { path = "../new-proof" }\n')
        for path in ("Cargo.lock", "mise.toml", "scripts/ci/verus-version",
                     "scripts/verus/check_verified.py", "scripts/verus/route_vir.py"):
            self.write(path)
        shutil.copyfile(SCRIPTS / "proofs.bazel.in", self.root / "scripts/verus/proofs.bazel.in")
        output = self.root / "staged"
        for folder in ("verus", "vendor", ".cargo"):
            (output / folder).mkdir(parents=True)

        crates = discover(self.root)
        self.assertEqual(crates["new-proof"].inputs, ("euhedral-weak-memory", "new-proof", "support"))
        self.assertEqual(proof_inventory(self.root)["verus/new-proof"]["targets"], ["//:new-proof"])
        self.assertEqual(verus_groups(proof_inventory(self.root))["verus/new-proof"]["job"], "verus (new-proof)")
        plan = remaining_work(
            {"carried": {"verus/euhedral-weak-memory": "already checked"}, "merged": {}},
            None, None, matrix(crates),
        )
        self.assertEqual(plan["verus_matrix"]["include"], [{"root": "new-proof", "crate": "new-proof", "memory_gib": 13}])

        stage(self.root, output, crates)
        build = (output / "BUILD.bazel").read_text()
        self.assertIn('cmd = "bash verify.sh $@ new-proof new_proof focus verus member-euhedral-weak-memory.tar member-new-proof.tar member-support.tar"', build)
        self.assertNotIn("member-higher.tar", build)
        self.assertFalse((output / "member-higher.tar").exists())
        with tarfile.open(output / "member-support.tar") as archive:
            self.assertIn("support/src/lib.rs", archive.getnames())
        workspace = (output / "workspace.tar").read_bytes()
        self.write("higher/src/lib.rs", "// unrelated edit")
        stage(self.root, output, crates)
        self.assertEqual(workspace, (output / "workspace.tar").read_bytes())

    def test_verify_metadata_requires_nonempty_proven_inventory(self):
        self.workspace(["new-proof"])
        self.member("new-proof", verified=True)
        inventory = self.root / "new-proof/verus-files.toml"
        inventory.unlink()
        with self.assertRaisesRegex(ValueError, "disagree"):
            discover(self.root)
        self.write("new-proof/verus-files.toml", "proven = []\n")
        with self.assertRaisesRegex(ValueError, "disagree"):
            discover(self.root)

    def test_proven_files_require_verification_metadata(self):
        self.workspace(["new-proof"])
        self.member("new-proof")
        self.write("new-proof/verus-files.toml", 'proven = ["src/lib.rs"]\n')
        with self.assertRaisesRegex(ValueError, "disagree"):
            discover(self.root)

    def test_invalid_workspace_and_unsupported_proof_dependencies_fail_closed(self):
        self.workspace(["../unsafe"])
        with self.assertRaisesRegex(ValueError, "Unsupported workspace member"):
            discover(self.root)
        self.workspace(["no-proofs"])
        self.member("no-proofs")
        with self.assertRaisesRegex(ValueError, "no verified crates"):
            discover(self.root)
        self.workspace(["new-proof"])
        self.member("new-proof", verified=True, extra='[dependencies]\noutside = { path = "../outside" }\n')
        with self.assertRaisesRegex(ValueError, "Unsupported local proof dependency"):
            discover(self.root)

    def test_symlinked_manifest_is_rejected(self):
        self.workspace(["new-proof"])
        self.member("new-proof", verified=True)
        original = self.root / "new-proof/Cargo.toml"
        original.rename(original.with_name("other.toml"))
        original.symlink_to("other.toml")
        with self.assertRaisesRegex(ValueError, "Symlinked Cargo manifest"):
            discover(self.root)

    def test_colliding_bazel_root_names_fail_closed(self):
        self.workspace(["core", "euhedral-core"])
        self.member("core", verified=True)
        self.member("euhedral-core", verified=True)
        with self.assertRaisesRegex(ValueError, "Colliding proof layer"):
            discover(self.root)


if __name__ == "__main__":
    unittest.main()
