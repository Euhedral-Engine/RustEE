#!/usr/bin/env python3
"""Tests of objective_audit.py's classification and impl checks."""

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import objective_audit  # noqa: E402


class ExclusionClassifications(unittest.TestCase):
    def test_distinct_permissions_require_their_own_negative_impl(self):
        raw = ("vstd/raw_ptr.rs", "PointsTo")
        cell = ("vstd/cell/pcell.rs", "PointsTo")
        direct = objective_audit.direct_exclusions(
            "impl<T> !Objective for vstd::raw_ptr::PointsTo<T> {}"
        )
        listed = {raw: "negative", cell: "negative"}
        self.assertEqual(
            list(objective_audit.exclusion_problems(listed, direct, set())),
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
        self.assertEqual(list(objective_audit.exclusion_problems(listed, direct, inherited)), [])
        self.assertEqual(
            list(objective_audit.exclusion_problems(listed, direct, set())),
            ["vstd::simple_pptr::PointsTo is listed `contains-negative` but has no inherited type check"],
        )
        direct_only = {raw: "negative", wrapper: "negative"}
        self.assertEqual(
            list(objective_audit.exclusion_problems(direct_only, direct, inherited)),
            [
                "vstd::simple_pptr::PointsTo is listed `negative` but has no negative impl",
                "vstd::simple_pptr::PointsTo is missing a `contains-negative` entry for its inherited type check",
            ],
        )


    def test_local_inherited_exclusion_uses_its_workspace_crate(self):
        check = "let _ = <crate::queue::Claim<u64, Slot<u64>> as AmbiguousIfObjective<_>>::check;"
        inherited = objective_audit.inherited_exclusions(check, "euhedral_data_structures")
        listed = {("euhedral-data-structures/src/queue.rs", "Claim"): "contains-negative"}
        self.assertEqual(list(objective_audit.exclusion_problems(listed, set(), inherited)), [])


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
