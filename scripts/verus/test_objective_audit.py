#!/usr/bin/env python3
"""Tests of objective_audit.py's search for hand-written `Objective` impls."""

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import objective_audit  # noqa: E402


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
