#!/usr/bin/env python3
"""Tests of vir_trust.py on the VIR Verus wrote for testdata/vir_planted.rs.txt, where each item spells a trusted
construct the way the text scan once missed: `()..admit()`, an `Objective` impl under a renamed import, `<ViewSeen>::new()`
and `Ordering::Relaxed` in attribute-style code, with an external body nothing calls, and an `assume_specification` of
another crate's function, which keeps that crate's name."""

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import vir_trust  # noqa: E402

CRATE = "euhedral_data_structures"
MODULE = "euhedral_data_structures::atomics::plant"
PLANTED = (pathlib.Path(__file__).resolve().parent / "testdata" / "vir_planted.vir").read_text()


class VirTrust(unittest.TestCase):
    def test_every_planted_spelling_is_counted(self):
        found, functions = vir_trust.crate_uses(vir_trust.parse(PLANTED), CRATE)
        self.assertGreater(functions, 0)
        self.assertEqual(
            found,
            {
                (MODULE, "assume"): 1,
                (MODULE, "external_body"): 1,
                (MODULE, "fn_specification"): 1,
                (MODULE, "objective_impl"): 1,
                (MODULE, "relaxed"): 2,
                (MODULE, "view_new"): 1,
            },
        )

    def test_a_specification_of_a_foreign_function_belongs_to_the_crate_that_wrote_it(self):
        listed = {(CRATE, module, pattern): count for (module, pattern), count in vir_trust.crate_uses(
            vir_trust.parse(PLANTED), CRATE)[0].items()}
        del listed[(CRATE, MODULE, "fn_specification")]
        problems = vir_trust.check({CRATE: PLANTED}, listed)
        self.assertEqual(problems, [f"{MODULE}: 1 use(s) of `fn_specification` are not in verus-vir-trusted.toml"])

    def test_unlisted_uses_fail(self):
        problems = vir_trust.check({CRATE: PLANTED}, {(CRATE, MODULE, "assume"): 1})
        self.assertEqual(len(problems), 5, problems)
        self.assertTrue(all("are not in" in problem for problem in problems), problems)

    def test_listed_counts_must_match_both_ways(self):
        listed = {
            (CRATE, MODULE, "assume"): 2,
            (CRATE, MODULE, "external_body"): 1,
            (CRATE, MODULE, "objective_impl"): 1,
            (CRATE, MODULE, "relaxed"): 2,
            (CRATE, MODULE, "view_new"): 1,
            (CRATE, MODULE, "fn_specification"): 1,
            (CRATE, MODULE, "type_specification"): 1,
        }
        problems = vir_trust.check({CRATE: PLANTED}, listed)
        self.assertEqual(len(problems), 2, problems)
        self.assertIn("but verus-vir-trusted.toml lists 2", problems[0])
        self.assertIn("but there are none", problems[1])

    def test_a_missing_or_empty_log_fails(self):
        listed = {(CRATE, MODULE, "assume"): 1}
        self.assertIn("no VIR log", vir_trust.check({}, listed)[0])
        self.assertIn("no VIR log", vir_trust.check({CRATE: ""}, listed)[0])

    def test_a_log_of_another_crate_fails(self):
        problems = vir_trust.check({"euhedral_hashing": PLANTED}, {("euhedral_hashing", "m", "assume"): 1})
        self.assertIn("none of the crate's functions", problems[0])

    def test_a_crate_with_a_log_or_a_verified_manifest_but_no_row_fails(self):
        listed = {(CRATE, module, pattern): count for (module, pattern), count in vir_trust.crate_uses(
            vir_trust.parse(PLANTED), CRATE)[0].items()}
        self.assertEqual(vir_trust.check({CRATE: PLANTED}, listed), [])
        logged = vir_trust.check({CRATE: PLANTED, "euhedral_new": PLANTED}, listed)
        self.assertEqual(logged, ["euhedral_new: Verus checks it, but verus-vir-trusted.toml has no row for it"])
        unlogged = vir_trust.check({CRATE: PLANTED}, listed, {"euhedral_new"})
        self.assertEqual(unlogged, logged)

    def test_the_workspace_s_verified_crates_are_found_from_their_manifests(self):
        found = vir_trust.verified_members(vir_trust.ROOT)
        self.assertTrue({"euhedral_weak_memory", "euhedral_data_structures"} <= found, found)
        self.assertNotIn("euhedral_core", found)

    def test_the_inventory_rejects_unknown_keys_and_patterns(self):
        entry = '[[trusted]]\ncrate = "c"\nmodule = "m"\npattern = "{}"\ncount = 1\nreason = "r"\n'
        items = {}
        self.assertEqual(
            vir_trust.read_inventory(entry.format("assume") + "items = { f = 1 }\n", items), {("c", "m", "assume"): 1}
        )
        self.assertEqual(items, {("c", "m", "assume"): {"f": 1}})
        self.assertEqual(vir_trust.read_inventory(entry.format("objective_impl")), {("c", "m", "objective_impl"): 1})
        for bad in (
            entry.format("bogus") + "items = { f = 1 }\n",
            entry.format("assume"),
            entry.format("assume") + 'items = "x"\n',
            entry.format("assume") + "items = { f = 2 }\n",
            entry.format("objective_impl") + "items = { f = 1 }\n",
        ):
            with self.assertRaises(ValueError, msg=bad):
                vir_trust.read_inventory(bad)

    def test_methods_of_one_name_in_two_impls_are_two_items(self):
        module = "c::t%m"
        self.assertEqual(vir_trust.within("c::t%m::impl&%2::enter", module), "impl&%2::enter")
        self.assertEqual(vir_trust.within("c::t%m::impl&%5::enter", module), "impl&%5::enter")
        self.assertEqual(vir_trust.within("c::t%m::free", module), "free")

    def test_a_use_moved_to_another_item_of_its_module_fails(self):
        by_item = {}
        found, _ = vir_trust.crate_uses(vir_trust.parse(PLANTED), CRATE, by_item)
        listed = {(CRATE, module, pattern): count for (module, pattern), count in found.items()}
        items = {(CRATE, module, pattern): dict(names) for (module, pattern), names in by_item.items()}
        self.assertEqual(vir_trust.check({CRATE: PLANTED}, listed, items=items), [])
        key = (CRATE, MODULE, "external_body")
        (name, count), = items[key].items()
        items[key] = {"some_other_item": count}
        problems = vir_trust.check({CRATE: PLANTED}, listed, items=items)
        self.assertEqual(len(problems), 2, problems)
        self.assertTrue(all("external_body" in p for p in problems), problems)


    def test_an_unverified_function_in_or_below_a_module_with_verified_code_is_counted_by_item(self):
        log = (
            '(@ "s" (Function :name (Fun :path c::t%m::f) :owning_module c::t%m))\n'
            "(external_fn (Fun :path c::t%m::impl&%1::drop))\n"
            "(external_fn (Fun :path c::t%m::t%inner::sneak))\n"
            "(external_fn (Fun :path c::t%other::helper))\n"
            "(external_fn (Fun :path std::t%mem::drop))\n"
        )
        by_item = {}
        found, _ = vir_trust.crate_uses(vir_trust.parse(log), "c", by_item)
        self.assertEqual(found, {("c::m", "external_fn"): 1, ("c::m::inner", "external_fn"): 1})
        self.assertEqual(by_item[("c::m", "external_fn")], {"impl&%1::drop": 1})
        self.assertEqual(by_item[("c::m::inner", "external_fn")], {"sneak": 1})

if __name__ == "__main__":
    unittest.main()
