#!/usr/bin/env python3
"""Tests of objective_audit.py's classification and impl checks."""

import pathlib
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import objective_audit  # noqa: E402


NAMES = objective_audit.crate_names(objective_audit.ROOT)


class WorkspaceDiscovery(unittest.TestCase):
    def test_new_workspace_member_is_audited_under_its_manifest_path(self):
        root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "Cargo.toml").write_text('[workspace]\nmembers = ["proof-example"]\n')
        member = root / "proof-example"
        (member / "src").mkdir(parents=True)
        (member / "Cargo.toml").write_text('[package]\nname = "named-example"\n')
        source = member / "src/lib.rs"
        source.write_text("tracked struct Permission {}\nunsafe impl Objective for Permission {}\n")
        orphan = root / "euhedral-orphan"
        orphan.mkdir()
        (orphan / "lib.rs").write_text(source.read_text())
        vstd = root / "vstd"
        vstd.mkdir()
        with patch.object(objective_audit, "ROOT", root), patch.object(
            objective_audit, "vstd_dir", return_value=vstd,
        ):
            self.assertEqual(objective_audit.scan(), {("proof-example/src/lib.rs", "Permission")})
            self.assertEqual(objective_audit.hand_impls(), ["proof-example/src/lib.rs:2"])
            names = objective_audit.crate_names(root)
            listed = {("proof-example/src/lib.rs", "Permission"): "negative"}
            self.assertEqual(list(objective_audit.exclusion_problems(
                listed, {"named_example::Permission"}, set(), names,
            )), [])
            (orphan / "Cargo.toml").write_text('[package]\nname = "named_example"\n')
            (root / "Cargo.toml").write_text('[workspace]\nmembers = ["proof-example", "euhedral-orphan"]\n')
            with self.assertRaisesRegex(ValueError, "ambiguous Objective crate identity"):
                objective_audit.crate_names(root)


class ExclusionClassifications(unittest.TestCase):
    def test_distinct_permissions_require_their_own_negative_impl(self):
        raw = ("vstd/raw_ptr.rs", "PointsTo")
        cell = ("vstd/cell/pcell.rs", "PointsTo")
        direct = objective_audit.direct_exclusions(
            "impl<T> !Objective for vstd::raw_ptr::PointsTo<T> {}"
        )
        listed = {raw: "negative", cell: "negative"}
        self.assertEqual(
            list(objective_audit.exclusion_problems(listed, direct, set(), NAMES)),
            ["vstd::cell::pcell::PointsTo is listed `negative` but has no negative impl"],
        )

    def test_inherited_exclusion_requires_its_own_type_check(self):
        raw = ("vstd/raw_ptr.rs", "PointsTo")
        wrapper = ("vstd/simple_pptr.rs", "PointsTo")
        direct = objective_audit.direct_exclusions(
            "impl<T> !Objective for vstd::raw_ptr::PointsTo<T> {}"
        )
        check = "let _ = <vstd::simple_pptr::PointsTo<()> as AmbiguousIfObjective<_>>::check;"
        inherited = objective_audit.inherited_exclusions(check)
        listed = {raw: "negative", wrapper: "contains-negative"}
        self.assertEqual(list(objective_audit.exclusion_problems(listed, direct, inherited, NAMES)), [])
        self.assertEqual(
            list(objective_audit.exclusion_problems(listed, direct, set(), NAMES)),
            ["vstd::simple_pptr::PointsTo is listed `contains-negative` but has no inherited type check"],
        )
        direct_only = {raw: "negative", wrapper: "negative"}
        self.assertEqual(
            list(objective_audit.exclusion_problems(direct_only, direct, inherited, NAMES)),
            [
                "vstd::simple_pptr::PointsTo is listed `negative` but has no negative impl",
                "vstd::simple_pptr::PointsTo is missing a `contains-negative` entry for its inherited type check",
            ],
        )


class LocalEvidence(unittest.TestCase):
    claim = ("euhedral-data-structures/src/queue.rs", "Claim")
    other = ("euhedral-data-structures/src/other.rs", "Other")
    declaration = "verus! {\n    tracked struct Claim {}\n}\n"
    check = """
#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;
    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }
    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}
    let _ = <crate::queue::Claim<u64, Slot<u64>> as AmbiguousIfObjective<_>>::check;
};
"""

    def check_is_active(self, claim_text, other_text=""):
        with tempfile.TemporaryDirectory() as directory, patch.object(
            objective_audit, "ROOT", pathlib.Path(directory)
        ):
            for location, source in ((self.claim, claim_text), (self.other, other_text)):
                file = objective_audit.ROOT / location[0]
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(source)
            inherited = objective_audit.local_inherited_exclusions({self.claim, self.other}, NAMES)
        return not list(
            objective_audit.exclusion_problems({self.claim: "contains-negative"}, set(), inherited, NAMES)
        )

    def test_accepts_the_active_ambiguity_check_in_the_claim_source(self):
        self.assertTrue(self.check_is_active(self.declaration + self.check))

    def test_frame_box_owner_requires_its_proof_module_and_witness(self):
        claim = objective_audit.FRAME_BOX_OWNER
        probe = self.check.replace(
            "crate::queue::Claim<u64, Slot<u64>>", "crate::verus::box_owner::BoxOwner<u64>"
        )
        with tempfile.TemporaryDirectory() as directory, patch.object(
            objective_audit, "ROOT", pathlib.Path(directory)
        ):
            source = objective_audit.ROOT / claim[0]
            source.parent.mkdir(parents=True)

            def review(proof, kind):
                source.write_text(self.declaration.replace("Claim", "BoxOwner") + proof)
                inherited = objective_audit.local_inherited_exclusions({claim}, NAMES)
                return list(objective_audit.exclusion_problems({claim: kind}, set(), inherited, NAMES))

            self.assertEqual(review(probe, "contains-negative"), [])
            self.assertTrue(review(probe, "objective"))
            for invalid in (
                "",
                probe.replace("crate::verus::box_owner", "crate::frames::box_owner"),
                probe.replace("BoxOwner<u64>", "BoxOwner<Other>"),
                probe.replace("BoxOwner<u64>", "BoxOwner"),
            ):
                with self.subTest(probe=invalid):
                    self.assertTrue(review(invalid, "contains-negative"))

    def test_queue_probes_must_be_active_in_the_pinned_files(self):
        for key, location in objective_audit.QUEUE_PROBE_SOURCES.items():
            with self.subTest(location=location, key=key), tempfile.TemporaryDirectory() as directory, patch.object(
                objective_audit, "ROOT", pathlib.Path(directory)
            ):
                source = objective_audit.ROOT / key[0]
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(self.declaration)
                pinned = objective_audit.ROOT / location
                pinned.parent.mkdir(parents=True, exist_ok=True)
                name = objective_audit.qualified_name(key, NAMES)
                rust_name = name.replace("euhedral_data_structures", "crate")
                check = self.check.replace("crate::queue::Claim<u64, Slot<u64>>", f"{rust_name}<u64>")
                check = check.replace("let _ = <", "let _ =\n        <")
                pinned.write_text("fn containing_item() {\n}\n" + check)
                self.assertEqual(objective_audit.local_inherited_exclusions({key}, NAMES), {name})

                for mutation in [
                    check.replace("verus_keep_ghost", "any()"),
                    "#[cfg(any())]\n" + check,
                    check.replace("fn check() {}", "fn check() { std::process::abort(); }"),
                    check.replace(rust_name, "crate::wrong::Type"),
                    check.replace("<u64>", "<ViewSeen>"),
                ]:
                    pinned.write_text("fn containing_item() {\n}\n" + mutation)
                    self.assertEqual(objective_audit.local_inherited_exclusions({key}, NAMES), set())
                pinned.write_text("fn containing_item() {\n}\n" + check)
                pinned.rename(pinned.with_name("unrelated.rs"))
                self.assertEqual(objective_audit.local_inherited_exclusions({key}, NAMES), set())

    def test_core_storage_evidence_requires_the_exact_active_mount_and_types(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(
            objective_audit, "ROOT", pathlib.Path(directory)
        ):
            root = objective_audit.ROOT
            check = root / objective_audit.CORE_STORAGE_PROBE
            check.parent.mkdir(parents=True)
            expected = objective_audit.CORE_STORAGE_TYPES
            probes = "\n".join(
                f"    let _ = <{name.replace('euhedral_data_structures', 'crate')}{witness}"
                " as AmbiguousIfObjective<_>>::check;"
                for name, witness in expected.items()
            )
            marker = next(line for line in self.check.splitlines() if "let _" in line)
            candidate = "mod existing {\n}\n" + self.check.replace(marker, probes)
            check.write_text(candidate)
            found = {
                ("euhedral-data-structures/src/queues/chunk/unified_consumer/proof_types.rs", "UnifiedBmpHeld"),
                ("euhedral-data-structures/src/queues/chunk/unified_consumer/proof_types.rs", "UnifiedMpHeld"),
                ("euhedral-data-structures/src/queues/chunk/unified_consumer/proof_types.rs", "UnifiedObserveOut"),
                ("euhedral-data-structures/src/queues/core/assembly/activation.rs", "BoundedStart"),
                ("euhedral-data-structures/src/queues/core/assembly/activation.rs", "GrowingDetached"),
                ("euhedral-data-structures/src/queues/core/assembly/activation.rs", "GrowingStart"),
                ("euhedral-data-structures/src/queues/core/assembly/activation.rs", "InitialQueueWords"),
                ("euhedral-data-structures/src/queues/core/assembly/activation/handles.rs", "BoundedActors"),
                ("euhedral-data-structures/src/queues/core/assembly/activation/handles.rs", "BoundedHandleStart"),
                ("euhedral-data-structures/src/queues/core/assembly/chunk_link.rs", "SlotRight"),
                (
                    "euhedral-data-structures/src/queues/core/assembly/growing_protocol/consumer_cursor.rs",
                    "ConsumerCursor",
                ),
                (
                    "euhedral-data-structures/src/queues/core/assembly/growing_protocol/consumer_cursor.rs",
                    "SpscActiveFront",
                ),
                (
                    "euhedral-data-structures/src/queues/core/assembly/growing_protocol/cursor.rs",
                    "ProducerCursor",
                ),
                ("euhedral-data-structures/src/queues/core/assembly/mp_protocol.rs", "MpActiveFront"),
                ("euhedral-data-structures/src/queues/core/assembly/mp_protocol.rs", "MpStartBundle"),
                ("euhedral-data-structures/src/queues/core/assembly/mp_protocol.rs", "UnifiedActiveFront"),
                ("euhedral-data-structures/src/queues/core/assembly/single_producer/state.rs", "CursorBody"),
                ("euhedral-data-structures/src/queues/core/initial_chunk.rs", "InitialChunk"),
                ("euhedral-data-structures/src/queues/consumer_claim.rs", "McIdle"),
                ("euhedral-data-structures/src/queues/queue/role_types/batch_state.rs", "McBatchState"),
                ("euhedral-data-structures/src/queues/sp_access/verus/consumer.rs", "IdleSize"),
                ("euhedral-data-structures/src/queues/sp_access/verus/consumer.rs", "MpFillWindow"),
                ("euhedral-data-structures/src/queues/verus/ownership.rs", "QueueRead"),
                ("euhedral-data-structures/src/queues/verus/ownership.rs", "QueueWrite"),
                ("euhedral-data-structures/src/queues/sp_access/verus/multi_producer/custody.rs", "ChunkGenerations"),
                (
                    "euhedral-data-structures/src/queues/sp_access/verus/multi_producer/live_consumer_transitions.rs",
                    "MpCrossLinkRetirement",
                ),
            }
            for file, _ in found:
                declared = root / file
                declared.parent.mkdir(parents=True, exist_ok=True)
                declared.touch()
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set(expected))

            check.write_text(candidate.replace("verus_keep_ghost", "any()"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())
            check.write_text('const FAKE: &str = r#"' + candidate + '"#;')
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())
            check.write_text(candidate.replace("InitialQueueWords", "AnotherType"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())
            check.write_text(candidate.replace("BoundedActors<u64,", "BoundedActors<u128,"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())
            check.write_text(candidate.replace("GrowingStart<u64,", "GrowingStart<u128,"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())

            check.write_text(candidate.replace("SlotRight<u64,", "SlotRight<u128,"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())

            check.write_text(candidate.replace("ChunkGenerations<u64,", "ChunkGenerations<u128,"))
            self.assertEqual(objective_audit.local_inherited_exclusions(found, NAMES), set())

    def test_rejects_disabled_ambiguity_checks(self):
        checks = {
            "replaced guard": self.check.replace("verus_keep_ghost", "any()"),
            "additional guard": "#[cfg(any())]\n" + self.check,
            "disabled module": "#[cfg(any())]\nmod ignored {\n" + self.check + "}\n",
        }
        self.assertFalse(self.check_is_active("#![cfg(any())]\n" + self.declaration + self.check))
        for name, check in checks.items():
            with self.subTest(name=name):
                self.assertFalse(self.check_is_active(self.declaration + check))

    def test_rejects_evidence_without_the_actual_ambiguity_check(self):
        cases = {
            "wrong file": (self.declaration, self.check),
            "string literal": (self.declaration + 'const TEXT: &str = r#"' + self.check + '"#;', ""),
            "disabled type probe": (
                self.declaration + self.check.replace("    let _", "    #[cfg(any())]\n    let _"),
                "",
            ),
            "missing conditional impl": (
                self.declaration + self.check.replace("impl<T: Objective> AmbiguousIfObjective<u8> for T {}", ""),
                "",
            ),
        }
        for name, (claim_text, other_text) in cases.items():
            with self.subTest(name=name):
                self.assertFalse(self.check_is_active(claim_text, other_text))


class HandWrittenImpls(unittest.TestCase):
    def test_a_renamed_import_is_found(self):
        text = "use euhedral_weak_memory::thread_view::Objective as Obj;\n\nunsafe impl<T> Obj for PlantBox<T> {}\n"
        self.assertEqual(objective_audit.hand_written_impls(text), [3])

    def test_the_plain_and_the_path_spellings_are_found(self):
        text = "unsafe impl Objective for A {}\nunsafe impl<T> euhedral_weak_memory::thread_view::Objective for B<T> {}\n"
        self.assertEqual(objective_audit.hand_written_impls(text), [1, 2])

    def test_other_impls_and_comments_are_not(self):
        text = "// unsafe impl Objective for A {}\nimpl Clone for A {}\nimpl<T: Objective> Holder<T> {}\n"
        self.assertEqual(objective_audit.hand_written_impls(text), [])


if __name__ == "__main__":
    unittest.main()
