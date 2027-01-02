#!/usr/bin/env python3
"""Tests of vir_trust.py on the VIR Verus wrote for testdata/vir_planted.rs.txt, where each item spells a trusted
construct the way a text scan once missed: `()..admit()`, an `Objective` impl under a renamed import, `<ViewSeen>::new()`
and `Ordering::Relaxed` in attribute-style code, with an external body nothing calls, and an `assume_specification` of
another crate's function, which keeps that crate's name; and on small logs written by hand."""

import os
import pathlib
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import vir_trust  # noqa: E402

CRATE = "euhedral_data_structures"
MODULE = "euhedral_data_structures::atomics::plant"
PLANTED = (pathlib.Path(__file__).resolve().parent / "testdata" / "vir_planted.vir").read_text()
PLANT_FILE = "euhedral-data-structures/src/atomics/plant.rs"


def block(span, source="c/src/m.rs"):
    return f'(@@ "{source}:{span}" (> Block () None) (Typ Datatype (Dt Tuple 0) () ()))'


BODY = block("1:8: 1:10 (#0)")


def proven(path=PLANT_FILE, module=MODULE, text="fn f() {}"):
    return {CRATE: [vir_trust.ProvenFile(path, module, text)]}


def function(path, module, external_body=False, *, mode="Exec", span="1:1: 1:20 (#0)", body=BODY):
    attrs = "(FunctionAttrs :is_external_body true)" if external_body else "(FunctionAttrs)"
    if external_body:
        body = "None"
    return (
        f'(@ "c/src/m.rs:{span}" (Function :name (Fun :path {path}) :owning_module {module} '
        f':mode {mode} :body {body} :attrs {attrs}))\n'
    )


def generated_method(source, call, module):
    start = source.index(call)
    line = source.count("\n", 0, start) + 1
    col = start - source.rfind("\n", 0, start)
    return function(module + "::known", module, external_body=True, span=f"{line}:{col}: {line}:{col + len(call)} (#9)")


def root_function(crate, mode, body, source=None):
    source = source or f"{crate}/src/m.rs"
    if body == BODY:
        body = block("1:14: 1:16 (#0)" if mode == "Proof" else "1:8: 1:10 (#0)", source)
    return (
        f'(@ "{source}:1:1: 1:19 (#0)" '
        f'(Function :name (Fun :path {crate}::t%m::f) :owning_module {crate}::t%m :mode {mode} :body {body}))\n'
    )


ROOT_FILES = {
    crate: [vir_trust.ProvenFile(f"{crate}/src/m.rs", f"{crate}::m", "fn f() {}" if crate == "a" else "proof fn f() {}")]
    for crate in ("a", "b")
}


class SourceCoverage(unittest.TestCase):
    MODULE = "c::t%m"

    def check(self, source, log):
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        return vir_trust.check({"c": log}, files, {"c"})

    def test_a_trait_default_before_an_item_macro_keeps_its_own_body(self):
        source = """fn anchor() {}
macro_rules! required { () => { fn required(&self); }; }
trait Slot { fn ready(&self) -> bool { true } required!(); }"""
        anchor = function("c::t%m::anchor", self.MODULE, body=block("1:13: 1:15 (#0)"))
        body = block("3:38: 3:46 (#0)")
        ready = function("c::t%m::t%Slot::ready", self.MODULE, span="3:14: 3:37 (#0)", body=body)
        for missing in ("", ready.replace(body, "None")):
            with self.subTest(missing=missing):
                self.assertTrue(self.check(source, anchor + missing))
        self.assertEqual(self.check(source, anchor + ready), [])

    def test_a_function_in_an_argument_block_needs_its_own_record(self):
        for argument in ("{ fn local() {} local() }", "[{ fn local() {} local() }]"):
            with self.subTest(argument=argument):
                source = f"fn anchor() {{ drop({argument}); }}"
                anchor = function("c::t%m::anchor", self.MODULE, body=block(f"1:13: 1:{len(source) + 1} (#0)"))
                start = source.index("fn local") + 1
                opening = source.index("{}") + 1
                local = function(
                    "c::t%m::local", self.MODULE, span=f"1:{start}: 1:{opening - 1} (#0)",
                    body=block(f"1:{opening}: 1:{opening + 2} (#0)"),
                )
                self.assertTrue(self.check(source, anchor))
                self.assertEqual(self.check(source, anchor + local), [])

    def check_nested(self, source, outer, name, inner, context=0):
        def record(name, body, context):
            start = source.index(f"fn {name}") + 1
            opening = source.index(body, start) + 1
            return function(
                f"c::t%m::{name}", self.MODULE,
                span=f"1:{start}: 1:{opening - 1} (#{context})",
                body=block(f"1:{opening}: 1:{opening + len(body)} (#{context})"),
            )

        anchor = record("anchor", outer, 0)
        local = record(name, inner, context)
        with self.subTest(records="complete"):
            self.assertEqual(self.check(source, anchor + local), [])
        with self.subTest(records="missing"):
            self.assertTrue(self.check(source, anchor))

    def test_an_active_element_after_a_disabled_neighbor_keeps_its_nested_function(self):
        active = "{ fn local() {} local(); 1 }"
        for statement in (
            "let _ = [#[cfg(test)] 0, @];",
            "let _ = (#[cfg(test)] 0, @);",
            "let _ = Some(#[cfg_attr(verus_keep_ghost, cfg(test))] 0, @);",
            "let _ = [#[cfg(debug_assertions)] { fn hidden() {} 0 }, @, #[cfg(test)] 0];",
            "let _ = |#[cfg(test)] old: usize| @;",
            "let _ = match 0 { #[cfg(test)] 1 => 0, _ => @ };",
            "#[cfg(test)] fn hidden() -> usize { fn unused() {} 0 } let _ = @;",
        ):
            with self.subTest(statement=statement):
                body = "{ " + statement.replace("@", active) + " }"
                self.check_nested("fn anchor() " + body, body, "local", "{}")

    def test_const_functions_in_signatures_need_their_own_release_records(self):
        width = "{ const fn width() -> usize { 1 } width() }"
        for signature, body in (
            ("(_: [u8; @])", "{}"),
            ("(#[cfg(test)] _: usize, _: [u8; @])", "{}"),
            ("<#[cfg(test)] const N: usize>(_: [u8; @])", "{}"),
            ("(_: impl Fn([u8; @]))", "{}"),
            ("(_: fn([u8; @]))", "{}"),
            ("() -> [u8; @]", "{ [0] }"),
            ("() -> Wrapper<@>", "{ Wrapper }"),
            ("() -> Wrapper<@, 2>", "{ Wrapper }"),
            ("() where [u8; @]: Copy", "{}"),
        ):
            with self.subTest(signature=signature):
                source = "fn anchor" + signature.replace("@", width) + " " + body
                self.check_nested(source, body, "width", "{ 1 }")

    def test_nested_template_calls_are_accounted_for_in_expressions_and_signatures(self):
        template = "macro_rules! sizes { () => { const fn width() -> usize { 1 } } } "
        active = "{ sizes!(); width() }"
        for signature, body in (
            ("(_: [u8; @])", "{}"),
            ("()", "{ let _ = [#[cfg(test)] 0, @]; }"),
        ):
            with self.subTest(signature=signature):
                source = template + "fn anchor" + signature.replace("@", active) + " " + body.replace("@", active)
                self.check_nested(source, body.replace("@", active), "width", "{ 1 }", 7)

    def test_unresolved_function_tokens_and_indirect_template_uses_stop_the_audit(self):
        template = "macro_rules! sizes { () => { const fn width() -> usize { 1 } } } "
        anchor = function("c::t%m::anchor", self.MODULE, body=block("1:13: 1:15 (#0)"))
        source = "fn anchor() {} " + template
        self.assertEqual(self.check(source, anchor), [])
        for tail in (
            "use sizes as alias; alias!();",
            "macro_rules! forward { () => { sizes!(); } } forward!();",
            "macro_rules! emit { ($m:ident) => { $m!(); } } emit!(sizes);",
            "macro_rules! item { ($t:item) => { $t fn other() {} } } item!(fn local() {});",
        ):
            with self.subTest(tail=tail), self.assertRaisesRegex(ValueError, "unresolved function or template"):
                self.check(source + tail, anchor)

    def test_repeated_template_methods_keep_distinct_expansions_and_pair_within_each(self):
        source = """macro_rules! methods {
    ($ty:ty) => {
        impl $ty {
            #[verus_spec()]
            fn drain(&self) {}
            fn drain_all(&self) {}
        }
    };
}
methods!(Single);
methods!(Multi);"""
        prefix = "c::t%m::impl&%4::"
        stub = function(prefix + "drain", self.MODULE, True, span="5:13: 5:28 (#7)")
        twin = function(
            prefix + "_VERUS_VERIFIED_drain", self.MODULE, span="5:13: 5:28 (#7)", body=block("5:29: 5:31 (#7)")
        )
        direct = function(prefix + "drain_all", self.MODULE, span="6:13: 6:32 (#7)", body=block("6:33: 6:35 (#7)"))
        first = stub + twin + direct
        second = first.replace("impl&%4", "impl&%5").replace("#7", "#8")
        self.assertEqual(self.check(source, first + second), [])
        for changed in (
            first.replace("#7", "#8"),
            stub + twin.replace("#7", "#8") + direct,
            stub.replace("#7", "#8") + twin + direct,
            (stub + twin).replace("#7", "#9") + direct,
            first.replace("#7", "#0"),
            first.replace("5:29: 5:31 (#7)", "5:29: 5:31 (#8)"),
            first.replace("5:29: 5:31", "6:33: 6:35"),
        ):
            with self.subTest(changed=changed):
                self.assertTrue(self.check(source, changed + second))

    def test_optional_ghost_arguments_preserve_both_method_bodies(self):
        source = """macro_rules! methods {
    ($ty:ty $(, $arg:ident : $right:ty, $next:ident)?) => {
        impl $ty {
            #[verus_spec(with Tracked(view): Tracked<View> $(, Tracked($arg): Tracked<$right>)?)]
            fn drain(&self) { use_view(view $(, $next)?); }
        }
    };
}
methods!(Single);
methods!(Multi, held: Option<Map<int, Idle>>, after);"""
        stub = function("c::t%m::impl&%4::drain", self.MODULE, True, span="5:13: 5:28 (#7)")
        twin = function(
            "c::t%m::impl&%4::_VERUS_VERIFIED_drain", self.MODULE,
            span="5:13: 5:28 (#7)", body=block("5:29: 5:60 (#7)")
        )
        first = stub + twin
        second = first.replace("impl&%4", "impl&%5").replace("#7", "#8")
        self.assertEqual(self.check(source, first + second), [])
        for changed in (first, second, stub + second, twin + second, first + second.replace("#8", "#7")):
            with self.subTest(changed=changed):
                self.assertTrue(self.check(source, changed))

    def test_optional_item_generation_stops_the_audit(self):
        source = """fn anchor() {}
macro_rules! methods {
    ($ty:ty $(, $arg:ident)?) => { impl $ty { $(fn $arg(&self) {})? } };
}
methods!(Single);
methods!(Multi, drain);"""
        anchor = function("c::t%m::anchor", self.MODULE, body=block("1:13: 1:15 (#0)"))
        with self.assertRaisesRegex(ValueError, "optional item"):
            self.check(source, anchor)
        for change in (source.replace("$arg:ident", "$arg:item"), source.replace(")?", ")*")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check(change, anchor)

    def test_a_split_signature_keeps_the_implementation_block_at_its_original_span(self):
        source = "fn anchor() {}\n#[verus_spec()]\nfn work() {}"
        anchor = function("c::t%m::anchor", self.MODULE, body=block("1:13: 1:15 (#0)"))
        stub = function("c::t%m::work", self.MODULE, True, span="3:1: 3:10 (#0)")
        origin = block("3:11: 3:13 (#0)")
        twin = function("c::t%m::_VERUS_VERIFIED_work", self.MODULE, span="2:1: 2:16 (#85)", body=origin)
        self.assertEqual(self.check(source, anchor + stub + twin), [])
        for body in (
            block("3:11: 3:13 (#0)", "c/src/other.rs"),
            block("1:13: 1:15 (#0)"),
            block("3:11: 3:12 (#0)"),
            block("3:10: 3:13 (#0)"),
            block("3:11: 3:13 (#85)"),
            block("span"),
            origin.replace("> Block", "> NoBody"),
        ):
            with self.subTest(body=body):
                self.assertTrue(self.check(source, anchor + stub + twin.replace(origin, body)))

    def test_a_diverging_block_retains_its_source_span_inside_the_conversion(self):
        source = "fn halt() -> ! { loop {} }"
        span = f"1:16: 1:{len(source) + 1} (#0)"
        inner = block(span)
        body = f'(@@ "c/src/m.rs:{span}" (> NeverToAny {inner}) (Typ Decorate Never))'
        record = function("c::t%m::halt", self.MODULE, span="1:1: 1:15 (#0)", body=body)
        self.assertEqual(self.check(source, record), [])
        for changed in (
            record.replace(inner, block(span, "c/src/other.rs")),
            record.replace("1:16:", "1:17:", 1),
            record.replace("NeverToAny", "NoBody"),
            record.replace("> Block", "> NoBody"),
        ):
            with self.subTest(changed=changed):
                self.assertTrue(self.check(source, changed))

    def test_a_verified_twin_has_its_stubs_body_mode_implementation_and_origin(self):
        source = "fn anchor() {}\nimpl A {\n#[verus_spec(with -> proof: Ghost<bool>)]\nfn enter() {}\n}"
        anchor = function("c::t%m::anchor", self.MODULE, body=block("1:13: 1:15 (#0)"))
        name = "c::t%m::impl&%4::"
        stub = function(name + "enter", self.MODULE, external_body=True, span="4:1: 4:11 (#0)")
        body = block("4:12: 4:14 (#0)")
        twin = function(name + "_VERUS_VERIFIED_enter", self.MODULE, span="3:1: 3:42 (#85)", body=body)
        self.assertEqual(self.check(source, anchor + stub + twin), [])
        for suspect in (
            stub + twin.replace(f":mode Exec :body {body}", ""),
            stub + twin.replace(body, "None"),
            stub + twin.replace(body, "()"),
            stub + twin.replace(body, "(Block)"),
            stub + twin.replace(":mode Exec", ":mode Proof"),
            (stub + twin).replace(":mode Exec", ":mode Proof"),
            stub + twin.replace(":owning_module c::t%m", ":owning_module c::t%other"),
            stub + twin.replace("c/src/m.rs", "c/src/other.rs"),
            stub + twin.replace("3:1: 3:42", "1:1: 1:12"),
            stub + twin.replace("impl&%4", "impl&%3"),
            stub + twin + twin,
            stub + stub + twin,
            twin,
            "",
        ):
            with self.subTest(suspect=suspect):
                self.assertTrue(self.check(source, anchor + suspect))

    def test_impl_methods_require_their_own_active_source_spans(self):
        source = """use vstd::prelude::*;
verus! {
    impl A { pub fn get(&self) {} }
    impl B {
        #[cfg(verus_keep_ghost)]
        proof fn /* split */
            get(&self) {}
        #[cfg(any(test, debug_assertions))]
        fn excluded() {}
    }
}
const DOC: &str = r#"fn ignored() {}"#;
"""
        a = function("c::t%m::impl&%2::get", self.MODULE, span="3:14: 3:31 (#0)", body=block("3:32: 3:34 (#0)"))
        b = function("c::t%m::impl&%4::get", self.MODULE, mode="Proof", span="6:15: 7:23 (#0)", body=block("7:24: 7:26 (#0)"))
        self.assertEqual(self.check(source, a + b), [])
        for log in (a, b, a + b.replace("6:15: 7:23", "3:14: 3:31"), a + b.replace(block("7:24: 7:26 (#0)"), "None")):
            with self.subTest(log=log):
                self.assertTrue(self.check(source, log))

    def test_a_mounted_definition_requires_a_record_even_beside_a_verified_neighbor(self):
        source = "proof fn first() {}\nproof fn second() {}"
        path = "c/tests/unit/m.rs"
        first = function("c::t%m::first", self.MODULE, mode="Proof", body=block("1:18: 1:20 (#0)"))
        first = first.replace("c/src/m.rs", path)
        second = first.replace("first", "second").replace(":1:1: 1:20", ":2:1: 2:20")
        second = second.replace("1:18: 1:20", "2:19: 2:21")
        files = {"c": [vir_trust.ProvenFile(path, "c::m", source, requires_body=True)]}
        self.assertEqual(vir_trust.check({"c": first + second}, files, {"c"}), [])
        self.assertTrue(vir_trust.check({"c": first}, files, {"c"}))

    def test_a_trait_declaration_needs_no_body_but_the_default_does(self):
        source = """trait Slot {
    fn required(&self) -> [u8; 2];
    proof fn settle(&self)
        ensures match true { true => true, false => false },
    ;
    fn ready(&self) -> bool { true }
}
fn anchor() {}"""
        anchor = function("c::t%m::anchor", self.MODULE, span="8:1: 8:12 (#0)", body=block("8:13: 8:15 (#0)"))
        declaration = function("c::t%m::t%Slot::settle", self.MODULE, mode="Proof", body="None", span="3:11: 5:6 (#0)")
        default = function("c::t%m::t%Slot::ready", self.MODULE, span="6:5: 6:29 (#0)", body=block("6:29: 6:37 (#0)"))
        inherited = default.replace("t%Slot::ready", "default%impl&%2%%%ready").replace(block("6:29: 6:37 (#0)"), "None")
        inherited = inherited.replace(
            ":mode Exec",
            ":kind (FunctionKind TraitMethodImpl :method (Fun :path c::t%m::t%Slot::ready) "
            ":impl_path c::t%m::impl&%2 :trait_path c::t%m::t%Slot "
            ":inherit_body_from (Fun :path c::t%m::t%Slot::ready)) :mode Exec",
        )
        self.assertEqual(self.check(source, anchor + declaration + default + inherited), [])
        for log in (
            declaration + inherited,
            default.replace(block("6:29: 6:37 (#0)"), "None"),
            default + inherited.replace("ready", "other"),
            default + inherited.replace(":impl_path c::t%m::impl&%2", ":impl_path c::t%m::impl&%1"),
        ):
            with self.subTest(log=log):
                self.assertTrue(self.check(source, anchor + log))

    def test_each_active_template_invocation_supplies_its_method(self):
        source = """macro_rules! methods {
    ($ty:ty, $name:ident) => { impl $ty { fn $name(&self) {} } }
}
methods!(A, get);
#[cfg_attr(verus_keep_ghost, cfg(not(test)))]
methods!(B, get);
#[cfg(test)]
methods!(C, take);"""
        a = function("c::t%m::impl&%0::get", self.MODULE, span="2:42: 2:57 (#7)", body=block("2:59: 2:61 (#7)"))
        b = function("c::t%m::impl&%1::get", self.MODULE, span="2:42: 2:57 (#8)", body=block("2:59: 2:61 (#8)"))
        self.assertEqual(self.check(source, a + b), [])
        self.assertTrue(self.check(source, a))

    def test_a_handwritten_inductive_lemma_requires_its_own_body(self):
        call = "tokenized_state_machine! { M { #[inductive(start)] fn start_inductive() {} } }"
        source = "use verus_state_machines_macros::tokenized_state_machine;\n" + call
        module = "c::t%m::t%M"
        generated = generated_method(source, call, module)
        proof = function(module + "::impl&%1::start_inductive", module, mode="Proof", span="2:52: 2:72 (#0)", body=block("2:73: 2:75 (#0)"))
        self.assertEqual(self.check(source, generated + proof), [])
        self.assertTrue(self.check(source, generated + proof.replace(block("2:73: 2:75 (#0)"), "None")))
        self.assertTrue(self.check(source, generated.replace("(#9)", "(#0)") + proof))

    def test_unspanned_machine_projections_need_generated_variants_of_the_same_field(self):
        call = "tokenized_state_machine! { M { fields {} } }"
        source = "use verus_state_machines_macros::tokenized_state_machine;\n" + call
        module = "c::t%m::t%M"
        span = f"2:1: 2:{len(call) + 1} (#9)"
        first = function(module + "::impl&%0::arrow_add_1", module, mode="Spec", span=span)
        second = first.replace("arrow_add_1", "arrow_remove_1")
        projection = f"(external_fn (Fun :path {module}::impl&%0::arrow_1))"
        anchor = generated_method(source, call, module).replace("known", "impl&%1::new")
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        self.assertEqual(vir_trust.check({"c": anchor + first + second + projection}, files), [])
        for invalid in (
            projection,
            second.replace("#9", "#10") + projection,
            second.replace("arrow_remove_1", "arrow_remove_2") + projection,
            second + projection + projection,
            second + projection.replace("impl&%0", "impl&%1"),
            second + projection.replace("arrow_1", "unchecked"),
        ):
            with self.subTest(invalid=invalid):
                self.assertTrue(vir_trust.check({"c": anchor + first + invalid}, files))

    def test_an_implementation_cannot_be_replaced_by_an_unrelated_generated_body(self):
        source = "#[derive(Debug)]\nstruct Slot;\nimpl Slot { fn ready(&self) {} }"
        derived = function("c::t%m::impl&%0::fmt", self.MODULE, span="1:10: 1:15 (#17)", body=block("1:10: 1:15 (#17)"))
        method = function("c::t%m::impl&%1::ready", self.MODULE, span="3:13: 3:28 (#0)", body=block("3:29: 3:31 (#0)"))
        self.assertEqual(self.check(source, derived + method), [])
        self.assertTrue(self.check(source, derived))
        self.assertTrue(self.check(source, derived.replace("fmt", "unknown") + method))


class RootAudit(unittest.TestCase):
    def setUp(self):
        self.directory = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.inventory = {
            layer: SimpleNamespace(crate=crate, package=crate.replace("_", "-"), verify_vstd=layer == "weak")
            for layer, crate in {"weak": "euhedral_weak_memory", "structures": "euhedral_data_structures",
                                 "core": "euhedral_core"}.items()
        }
        self.crates = {entry.crate for entry in self.inventory.values()}
        self.files = {name: [vir_trust.ProvenFile(f"{name}/src/m.rs", f"{name}::m", "fn f() {}")]
                      for name in self.crates}
        self.enterContext(patch.object(vir_trust, "discover", return_value=self.inventory))
        self.enterContext(patch.object(vir_trust, "proof_lists", side_effect=lambda root: [
            (crate, crate, ["proven.rs"]) for crate in sorted(self.crates)
        ]))
        self.read_proven = self.enterContext(patch.object(
            vir_trust, "read_proven", side_effect=lambda root, only=None: (
                {crate: files for crate, files in self.files.items() if only is None or crate in only}, {},
            ),
        ))
        self.crate = "euhedral_data_structures"
        self.log = self.directory / self.crate / "crate.vir"
        self.log.parent.mkdir()
        self.log.write_text(root_function(self.crate, "Exec", BODY))
        self.counts = self.directory / "verify.log"
        self.counts.write_text("Checking euhedral-data-structures v0.1.0\nverification results:: 1 verified, 0 errors\n")

    def audit(self, root="structures"):
        return vir_trust.main([str(self.directory), root])

    def test_missing_global_proof_list_fails_before_parsing_the_selected_crate(self):
        with patch.object(vir_trust, "proof_lists", return_value=[
            ("structures", self.crate, ["proven.rs"]),
        ]):
            self.assertNotEqual(0, self.audit())
        self.read_proven.assert_not_called()

    def test_only_the_selected_root_can_supply_the_cached_body(self):
        self.assertEqual(self.audit(), 0)
        self.read_proven.assert_called_once_with(vir_trust.ROOT, only={self.crate})
        self.assertNotEqual(self.audit("core"), 0)
        self.assertNotEqual(self.audit("unknown"), 0)
        foreign = root_function("euhedral_weak_memory", "Exec", BODY)
        self.log.write_text(self.log.read_text() + foreign)
        self.assertNotEqual(self.audit(), 0)
        self.log.write_text(foreign)
        self.assertNotEqual(self.audit(), 0)

    def test_each_cached_proof_requires_its_count_and_body(self):
        self.counts.write_text("Checking euhedral-data-structures v0.1.0\n")
        self.assertNotEqual(self.audit(), 0)
        self.counts.write_text("Checking euhedral-data-structures v0.1.0\nverification results:: 1 verified, 0 errors\n")
        self.log.unlink()
        self.assertNotEqual(self.audit(), 0)

    def test_an_unassigned_root_blocks_every_audit(self):
        self.crates.add("unassigned")
        self.assertNotEqual(self.audit(), 0)


class WorkspaceDiscovery(unittest.TestCase):
    def test_new_verified_workspace_member_supplies_its_own_log(self):
        directory = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        root = directory / "workspace"
        package = root / "verification-example"
        src = package / "src"
        src.mkdir(parents=True)
        (root / "Cargo.toml").write_text('[workspace]\nmembers = ["verification-example"]\n')
        (package / "Cargo.toml").write_text(
            '[package]\nname = "verification-example"\n[package.metadata.verus]\nverify = true\n'
        )
        (package / "verus-files.toml").write_text('proven = ["src/lib.rs"]\n')
        (src / "lib.rs").write_text("fn f() {}")
        audit = directory / "new-audit"
        crate = "verification_example"
        (audit / crate).mkdir(parents=True)
        (audit / "verify.log").write_text(
            "Checking verification-example v0.1.0\nverification results:: 1 verified, 0 errors\n"
        )
        (audit / crate / "crate.vir").write_text(
            function(f"{crate}::f", crate, span="1:1: 1:10 (#0)").replace(
                "c/src/m.rs", "verification-example/src/lib.rs"
            )
        )
        with patch.object(vir_trust, "ROOT", root):
            self.assertEqual(vir_trust.main([str(audit), "verification-example"]), 0)


class ProductionCore(unittest.TestCase):
    def setUp(self):
        self.root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.core = self.root / "euhedral-core"
        self.source = self.core / "src/ingest/slot.rs"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("fn f() {}")
        (self.core / "verus-files.toml").write_text('proven = ["src/ingest/slot.rs"]')
        (self.core / "Cargo.toml").write_text('[package]\nname = "euhedral-core"\n[package.metadata.verus]\nverify = true')
        self.mounted = "euhedral-core/src/verus/../ingest/slot.rs"
        self.native = ('#[cfg(not(verus_keep_ghost))] #[path = "ingest/slot.rs"] mod native_slot;'
                       '#[cfg(not(verus_keep_ghost))] #[path = "frames/base/batch.rs"] mod batch;'
                       '#[cfg(not(verus_keep_ghost))] #[path = "generics/base/execution.rs"] mod execution;')
        (self.core / "src/lib.rs").write_text(self.native + '#[cfg(verus_keep_ghost)] mod verus;')
        self.lib = self.core / "src/verus/mod.rs"
        self.lib.parent.mkdir()
        self.lib.write_text('#[path = "../ingest/slot.rs"] mod slot;')
        (self.root / "Cargo.toml").write_text('[workspace]\nmembers = ["euhedral-core"]')

        self.mounts = {}
        self.declarations = {}
        mounts = {
            "src/frames/base/batch.rs": "verus::frame_batch",
            "src/generics/base/execution.rs": "verus::generic_execution",
            "src/flow_control/mod.rs": "flow_control",
        }
        (self.core / vir_trust.MOUNT_LIST).write_text(
            'required = ["src/flow_control/mod.rs"]\nspec_only = []\n'
            '[mounts]\n"src/ingest/slot.rs" = ["native_slot", "verus::slot"]\n'
            '"src/frames/base/batch.rs" = ["batch", "verus::frame_batch"]\n'
            '"src/generics/base/execution.rs" = ["execution", "verus::generic_execution"]\n'
        )
        paths = {name: path for path, name in mounts.items()}
        paths["verus"] = "src/verus/mod.rs"
        for relative, module in mounts.items():
            source = self.core / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text("fn f() {}")
            parent, _, name = module.rpartition("::")
            host = self.core / paths[parent] if parent else self.core / "src/lib.rs"
            mount = pathlib.Path(os.path.relpath(source, host.parent)).as_posix()
            declaration = f'#[path = "{mount}"] mod {name};'
            self.declarations[relative] = host, declaration
            alias = module
            self.mounts[relative] = relative, alias.replace("::", "::t%")
        self.root_declarations = ""
        for host, declaration in self.declarations.values():
            if host == self.lib:
                self.root_declarations += declaration
            host.write_text(host.read_text() + declaration)
        self.list_sources("src/ingest/slot.rs")

    def list_sources(self, *ingest):
        (self.core / "verus-files.toml").write_text("proven = " + repr([*ingest, *self.mounts]))

    def core_records(self):
        crate = "euhedral_core"
        for path, alias in self.mounts.values():
            module = f"{crate}::t%{alias}"
            yield function(module + "::f", module, span="1:1: 1:10 (#0)").replace(
                "c/src/m.rs", "euhedral-core/" + path
            )

    def test_each_frame_and_generics_root_and_body_is_required(self):
        files, sourced = vir_trust.read_proven(self.root)
        crate = "euhedral_core"
        module = crate + "::t%verus::t%slot"
        ingest = function(module + "::f", module, span="1:1: 1:10 (#0)").replace("c/src/m.rs", self.mounted)
        records = list(self.core_records())
        self.assertEqual(vir_trust.check({crate: ingest + "".join(records)}, files, {crate}, sourced), [])
        for index, path in enumerate(self.mounts):
            with self.subTest(path=path):
                incomplete = ingest + "".join(records[:index] + records[index + 1:])
                self.assertTrue(any(path in problem for problem in vir_trust.check(
                    {crate: incomplete}, files, {crate}, sourced,
                )))
                host, declaration = self.declarations[path]
                original = host.read_text()
                for replacement in ("", declaration.replace("mod ", "mod redirected_")):
                    host.write_text(original.replace(declaration, replacement))
                    if path == "src/flow_control/mod.rs" and replacement:
                        vir_trust.read_proven(self.root)
                    else:
                        with self.assertRaises(ValueError):
                            vir_trust.read_proven(self.root)
                host.write_text(original)
                manifest = self.core / "verus-files.toml"
                listed = manifest.read_text()
                remaining = [other for other in self.mounts if other != path]
                manifest.write_text("proven = " + repr(["src/ingest/slot.rs", *remaining]))
                with self.assertRaisesRegex(ValueError, "missing pinned proof sources"):
                    vir_trust.read_proven(self.root)
                manifest.write_text(listed)
        self.list_sources()
        with self.assertRaisesRegex(ValueError, "missing pinned proof sources"):
            vir_trust.read_proven(self.root)

    def test_frame_and_ingest_coverage_cannot_replace_generics(self):
        listed = ["src/ingest/slot.rs", vir_trust.FRAME_BATCH]
        (self.core / "verus-files.toml").write_text("proven = " + repr(listed))
        with self.assertRaisesRegex(ValueError, "src/generics/base/execution.rs"):
            vir_trust.read_proven(self.root)

    def test_only_the_batch_cursor_can_supply_a_nested_production_body(self):
        batch = vir_trust.FRAME_BATCH
        (self.core / batch).write_text("mod cursor { fn f() {} }")
        files, sourced = vir_trust.read_proven(self.root)
        crate = "euhedral_core"
        root = crate + "::t%verus"
        ingest = function(root + "::t%slot::f", root + "::t%slot", span="1:1: 1:10 (#0)").replace(
            "c/src/m.rs", self.mounted
        )
        mount, alias = self.mounts[batch]
        owner = crate + f"::t%{alias}::t%cursor"
        cursor = function(owner + "::f", owner, span="1:14: 1:23 (#0)",
                          body=block("1:21: 1:23 (#0)")).replace("c/src/m.rs", "euhedral-core/" + mount)
        other = "".join(record for path, record in zip(self.mounts, self.core_records()) if path != batch)
        self.assertEqual(vir_trust.check({crate: ingest + other + cursor}, files, {crate}, sourced), [])
        wrong = cursor.replace("::t%cursor", "::t%alternate")
        self.assertTrue(vir_trust.check({crate: ingest + other + wrong}, files, {crate}, sourced))

    def test_scoped_production_loading_does_not_parse_other_crates(self):
        weak = self.root / "euhedral-weak-memory"
        (weak / "src").mkdir(parents=True)
        (weak / "Cargo.toml").write_text('[package]\nname = "euhedral-weak-memory"')
        (weak / "src/lib.rs").write_text("proof fn weak() {}")
        (weak / "verus-files.toml").write_text('proven = ["src/lib.rs"]')
        (self.root / "Cargo.toml").write_text('[workspace]\nmembers = ["euhedral-core", "euhedral-weak-memory"]')
        self.source.unlink()
        files, sources = vir_trust.read_proven(self.root, only={"euhedral_weak_memory"})
        self.assertEqual(set(files), {"euhedral_weak_memory"})
        self.assertEqual(set(sources), {"euhedral_weak_memory"})
        self.assertEqual(files["euhedral_weak_memory"][0].path, "euhedral-weak-memory/src/lib.rs")

    def test_only_the_production_body_satisfies_the_mount(self):
        files, sourced = vir_trust.read_proven(self.root)
        crate = "euhedral_core"
        module = crate + "::t%verus::t%slot"
        log = function(module + "::f", module, span="1:1: 1:10 (#0)").replace("c/src/m.rs", self.mounted)
        self.assertEqual(vir_trust.check({crate: log + "".join(self.core_records())}, files, {crate}, sourced), [])
        for altered in ("", log.replace(self.mounted, "euhedral-core/src/verus/slot.rs"),
                        log.replace("::t%slot", "::t%other"), log.replace("1:8: 1:10", "1:7: 1:10")):
            with self.subTest(log=altered):
                self.assertTrue(vir_trust.check({crate: altered + "".join(self.core_records())}, files, {crate}, sourced))

    def test_a_local_copy_cannot_replace_a_declared_production_file(self):
        self.lib.write_text("mod slot;" + self.root_declarations)
        (self.lib.parent / "slot.rs").write_text(self.source.read_text())
        with self.assertRaisesRegex(ValueError, "no module in the proof build"):
            vir_trust.read_proven(self.root)

    def test_only_the_core_proof_module_can_own_the_production_operations(self):
        self.lib.write_text('#[path = "../ingest/slot.rs"] mod alternate;' + self.root_declarations)
        with self.assertRaisesRegex(ValueError, "expected production module"):
            vir_trust.read_proven(self.root)

    def test_the_proof_build_must_mount_the_ingest_operations(self):
        (self.core / "src/lib.rs").write_text(self.native)
        with self.assertRaisesRegex(ValueError, "no module in the proof build"):
            vir_trust.read_proven(self.root)

    def test_baseline_ghost_client_requires_its_own_body(self):
        relative = "src/verus/header.rs"
        path = self.core / relative
        path.write_text("// verus: proven\n")
        self.lib.write_text(self.lib.read_text() + "mod header;")
        manifest = self.core / vir_trust.MOUNT_LIST
        manifest.write_text(manifest.read_text().replace(
            'required = ["src/flow_control/mod.rs"]',
            f'required = ["src/flow_control/mod.rs", "{relative}"]',
        ))
        self.list_sources("src/ingest/slot.rs", relative)
        files, sourced = vir_trust.read_proven(self.root)
        crate = "euhedral_core"
        module = crate + "::t%verus::t%slot"
        log = function(module + "::f", module, span="1:1: 1:10 (#0)").replace("c/src/m.rs", self.mounted)
        problems = vir_trust.check({crate: log + "".join(self.core_records())}, files, {crate}, sourced)
        self.assertEqual(len(problems), 1, problems)
        self.assertIn(f"{relative}: no Exec or Proof function body", problems[0])
        path.write_text("// verus: trusted\n")
        self.list_sources("src/ingest/slot.rs")
        with self.assertRaisesRegex(ValueError, "missing pinned proof sources.*header.rs"):
            vir_trust.read_proven(self.root)

    def test_raw_attributes_select_the_same_module_in_each_build(self):
        texts = {
            "src/lib.rs": (
                '#[r#cfg(r#not(r#verus_keep_ghost))] #[r#path = "native.rs"] mod shared;'
                '#[r#cfg(r#verus_keep_ghost)] #[r#path = "checked.rs"] mod shared;'
                '#[r#cfg(r#any())] mod disabled;'
            ),
            "src/native.rs": "",
            "src/checked.rs": "",
            "src/disabled.rs": "",
        }
        self.assertEqual(
            vir_trust.modules_of("c", texts), {"src/lib.rs": "c", "src/checked.rs": "c::shared"},
        )
        self.assertEqual(
            vir_trust.modules_of("c", texts, ghost=False), {"src/lib.rs": "c", "src/native.rs": "c::shared"},
        )

    def test_new_proof_module_is_discovered_without_an_alias(self):
        module = "src/verus/ordinary.rs"
        (self.core / module).write_text("// verus: proven\nproof fn verify() {}")
        self.lib.write_text(self.lib.read_text() + "mod ordinary;")
        self.list_sources("src/ingest/slot.rs", module)
        files, _ = vir_trust.read_proven(self.root)
        discovered = {file.path: file.module for file in files["euhedral_core"]}
        self.assertEqual(discovered[f"euhedral-core/{module}"], "euhedral_core::verus::ordinary")

    def test_a_new_labeled_proof_cannot_be_omitted_from_the_inventory(self):
        (self.lib.parent / "ordinary.rs").write_text("// verus: proven\nproof fn verify() {}")
        self.lib.write_text(self.lib.read_text() + "mod ordinary;")
        with self.assertRaisesRegex(ValueError, "proven source missing from verus-files.toml"):
            vir_trust.read_proven(self.root)

    def test_a_proven_file_cannot_replace_another_native_module_owner(self):
        source = "src/verified.rs"
        (self.core / source).write_text("proof fn checked() {}")
        (self.core / "src/shadow.rs").write_text("fn runtime() {}")
        lib = self.core / "src/lib.rs"
        original = lib.read_text()
        self.list_sources("src/ingest/slot.rs", source)
        for declaration in ('#[path = "shadow.rs"] mod runtime;', 'mod runtime { fn native() {} }'):
            with self.subTest(declaration=declaration):
                lib.write_text(original + "#[cfg(not(verus_keep_ghost))]" + declaration
                               + '#[cfg(verus_keep_ghost)] #[path = "verified.rs"] mod runtime;')
                with self.assertRaisesRegex(ValueError, "proof module euhedral_core::runtime replaces native owner"):
                    vir_trust.read_proven(self.root)

    def test_an_unresolved_native_declaration_cannot_hide_a_competing_owner(self):
        source = "src/verus/checked.rs"
        (self.core / source).write_text("proof fn checked() {}")
        (self.core / "native.rs").write_text("fn runtime() {}")
        lib = self.core / "src/lib.rs"
        lib.write_text(lib.read_text() +
                       '#[cfg(not(verus_keep_ghost))] #[path = "../native.rs"] mod runtime;'
                       '#[cfg(verus_keep_ghost)] #[path = "verus/checked.rs"] mod runtime;')
        self.list_sources("src/ingest/slot.rs", source)
        with self.assertRaisesRegex(ValueError, "unresolved active native module euhedral_core::runtime"):
            vir_trust.read_proven(self.root)

    def test_an_executable_production_proof_requires_a_native_source(self):
        source = "src/verus/ordinary.rs"
        (self.core / source).write_text("fn runtime() {}")
        self.lib.write_text(self.lib.read_text() + "mod ordinary;")
        self.list_sources("src/ingest/slot.rs", source)
        with self.assertRaisesRegex(ValueError, "executable proof source has no native module"):
            vir_trust.read_proven(self.root)

    def test_a_native_module_must_keep_its_identity_in_verification(self):
        source = "src/new_runtime.rs"
        (self.core / source).write_text("fn f() {}")
        lib = self.core / "src/lib.rs"
        lib.write_text(lib.read_text() + '#[cfg(not(verus_keep_ghost))] mod new_runtime;'
                       '#[cfg(verus_keep_ghost)] #[path = "new_runtime.rs"] mod other;')
        self.list_sources("src/ingest/slot.rs", source)
        with self.assertRaisesRegex(ValueError, "expected production module euhedral_core::new_runtime"):
            vir_trust.read_proven(self.root)

    def test_a_mounted_admission_client_must_supply_its_own_verified_body(self):
        self.check_client("tests/unit/ingest/queue/admission.rs")

    def test_a_mounted_submission_client_must_supply_its_own_verified_body(self):
        self.check_client("tests/unit/ingest/pipeline_runner/submission.rs")

    def check_client(self, client):
        path = self.core / client
        path.parent.mkdir(parents=True)
        path.write_text("proof fn client() {}")
        self.list_sources("src/ingest/slot.rs", client)
        self.source.write_text(f'fn f() {{}} #[cfg(verus_keep_ghost)] #[path = "../../{client}"] mod admission;')
        files, sourced = vir_trust.read_proven(self.root)
        crate = "euhedral_core"
        module = crate + "::t%verus::t%slot"
        log = function(module + "::f", module, span="1:1: 1:10 (#0)").replace("c/src/m.rs", self.mounted)
        self.assertTrue(any(client in problem for problem in vir_trust.check({crate: log + "".join(self.core_records())}, files, {crate}, sourced)))
        owner = module + "::t%admission"
        record = function(owner + "::client", owner, mode="Proof", span="1:1: 1:21 (#0)",
                          body=block("1:19: 1:21 (#0)")).replace("c/src/m.rs", "euhedral-core/" + client)
        self.assertEqual(vir_trust.check({crate: log + record + "".join(self.core_records())}, files, {crate}, sourced), [])
        path.rename(path.with_name("copy.rs"))
        with self.assertRaises(ValueError):
            vir_trust.read_proven(self.root)

    def test_an_empty_or_escaping_mount_list_is_rejected(self):
        for entries in ('[]', '["src/ingest/../ingest/slot.rs"]', '["tests/unit/ingest/queue/copy.rs"]'):
            (self.core / "verus-files.toml").write_text("proven = " + entries)
            with self.assertRaises(ValueError):
                vir_trust.read_proven(self.root)


class MountedProofClients(unittest.TestCase):
    CLIENT = "tests/unit/queues/core/actual_arc_role_control.rs"
    MOUNT = '#[cfg(verus_keep_ghost)] #[path = "../../' + CLIENT + '"] mod actual_arc_role_control;'
    MODULE = "c::queues::actual_arc_role_control"

    def setUp(self):
        self.root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "Cargo.toml").write_text('[workspace]\nmembers = ["c"]\n')
        self.write("Cargo.toml", '[package]\nname = "c"\n')
        self.write("verus-files.toml", f'proven = ["{self.CLIENT}"]\n')
        self.write("src/lib.rs", "mod queues;")
        self.write("src/queues/mod.rs", self.MOUNT)
        self.write(self.CLIENT, "proof fn client() {}")

    def write(self, relative, text):
        path = self.root / "c" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def client_record(self, source, module):
        body = block("1:19: 1:21 (#0)", "c/" + source)
        return (
            f'(@ "c/src/queues/../../{source}:1:1: 1:21 (#0)" (Function :name (Fun :path {module}::client) '
            f':owning_module {module} :mode Proof :body {body}))\n'
        )

    def nested_clients(self):
        child = "tests/unit/queues/core/scan.rs"
        grandchild = "tests/unit/queues/core/scan/packet.rs"
        self.write("verus-files.toml", f'proven = ["{self.CLIENT}", "{child}", "{grandchild}"]\n')
        self.write(self.CLIENT, "proof fn client() {} mod scan;")
        self.write(child, "proof fn client() {} mod packet;")
        self.write(grandchild, "proof fn client() {}")
        proven, sourced = vir_trust.read_proven(self.root)
        records = [
            self.client_record(self.CLIENT, self.MODULE),
            self.client_record(child, self.MODULE + "::scan"),
            self.client_record(grandchild, self.MODULE + "::scan::packet"),
        ]
        return proven, sourced, records

    def test_each_nested_client_supplies_only_its_own_body(self):
        proven, sourced, records = self.nested_clients()
        self.assertEqual(vir_trust.check({"c": "".join(records)}, proven, {"c"}, sourced), [])
        for index, client in enumerate(proven["c"]):
            for missing in ("", records[index].replace(block("1:19: 1:21 (#0)", client.path), "None")):
                with self.subTest(client=client.path, missing=missing):
                    incomplete = records.copy()
                    incomplete[index] = missing
                    self.assertEqual(
                        vir_trust.check({"c": "".join(incomplete)}, proven, {"c"}, sourced),
                        [f"{client.path}: no Exec or Proof function body in its module `{client.module}`"],
                    )

    def test_nested_clients_reject_unlisted_and_inconsistent_records_even_beside_valid_bodies(self):
        proven, sourced, records = self.nested_clients()
        packet = records[-1]
        for wrong in (
            packet.replace("scan/packet.rs", "scan.rs"),
            packet.replace("::packet::client", "::client"),
            packet.replace("::packet::client", "::packet::"),
            packet.replace("::packet :mode", " :mode"),
            packet.replace("packet", "unknown"),
        ):
            with self.subTest(wrong=wrong):
                problems = vir_trust.check({"c": "".join(records) + wrong}, proven, {"c"}, sourced)
                self.assertTrue(any(": VIR function" in problem for problem in problems), problems)
        unlisted = {"c": proven["c"][:-1]}
        problems = vir_trust.check({"c": "".join(records)}, unlisted, {"c"}, sourced)
        self.assertTrue(any(": VIR function" in problem for problem in problems), problems)

    def test_a_mounted_stub_needs_its_own_verified_twin_body(self):
        flat = (*vir_trust.read_proven(self.root), [self.client_record(self.CLIENT, self.MODULE)])
        for proven, sourced, records in (flat, self.nested_clients()):
            file = proven["c"][-1]
            for mode in ("Exec", "Proof"):
                record = records[-1].replace(":mode Proof", f":mode {mode}")
                client_body = block("1:19: 1:21 (#0)", file.path)
                extra_body = block("2:18: 2:20 (#0)" if mode == "Proof" else "2:12: 2:14 (#0)", file.path)
                stub = record.replace("::client)", "::extra)").replace(
                    f":body {client_body}", ":attrs (FunctionAttrs :is_external_body true) :body None"
                )
                twin = record.replace("::client)", "::_VERUS_VERIFIED_extra)")
                extra = "fn extra() {}" if mode == "Exec" else "proof fn extra() {}"
                updated = vir_trust.ProvenFile(
                    file.path, file.module, "proof fn client() {}\n" + extra, requires_body=True,
                )
                proven = {"c": [*proven["c"][:-1], updated]}
                stub = stub.replace(":1:1: 1:21", ":2:1: 2:21")
                twin = twin.replace(":1:1: 1:21", ":2:1: 2:21").replace(client_body, extra_body)
                opposite = "Proof" if mode == "Exec" else "Exec"
                mixed_twin = twin.replace(f":mode {mode}", f":mode {opposite}")
                mixed_stub = stub.replace(f":mode {mode}", f":mode {opposite}")
                spec_twin = twin.replace(f":mode {mode}", ":mode Spec")
                log = "".join(records) + stub
                with self.subTest(client=file.path, mode=mode):
                    self.assertEqual(vir_trust.check({"c": log + twin}, proven, {"c"}, sourced), [])
                for invalid in (
                    "",
                    mixed_twin,
                    twin + mixed_twin,
                    mixed_twin + twin,
                    mixed_stub + twin,
                    mixed_stub + mixed_twin,
                    twin + spec_twin,
                    twin + twin.replace(f":body {extra_body}", ":body None"),
                    twin.replace(f":body {extra_body}", ":body None"),
                    twin.replace(f":body {extra_body}", ":body ()"),
                    spec_twin,
                    spec_twin.replace("queues/core/", "unknown/").replace(
                        f":owning_module {file.module}", ":owning_module c::other"
                    ),
                    twin.replace("queues/core/", "unknown/"),
                    twin.replace(f":owning_module {file.module}", ":owning_module c::other"),
                    twin.replace("_VERUS_VERIFIED_extra", "_VERUS_VERIFIED_other"),
                ):
                    with self.subTest(client=file.path, mode=mode, invalid=invalid):
                        problems = vir_trust.check({"c": log + invalid}, proven, {"c"}, sourced)
                        self.assertTrue(any(problem.startswith(file.path + ":") for problem in problems), problems)

    def test_the_active_mount_supplies_the_client_source_and_vir_module(self):
        proven, sourced = vir_trust.read_proven(self.root)
        client, = proven["c"]
        self.assertEqual((client.path, client.module), ("c/" + self.CLIENT, self.MODULE))
        self.assertIn(self.MODULE, sourced["c"])
        path = "c/" + self.CLIENT
        span = f"c/src/queues/../../{self.CLIENT}"
        body = self.client_record(self.CLIENT, self.MODULE)
        self.assertEqual(vir_trust.check({"c": body}, proven, {"c"}, sourced), [])
        for wrong in (
            "",
            body.replace(block("1:19: 1:21 (#0)", path), "None"),
            body.replace(self.MODULE + "::client", "c::queues::other::client"),
            body.replace(span, "c/src/queues/mod.rs"),
        ):
            with self.subTest(wrong=wrong):
                unrelated = root_function("c", "Exec", BODY)
                problems = vir_trust.check({"c": unrelated + wrong}, proven, {"c"}, sourced)
                self.assertIn(f"{path}: no Exec or Proof function body in its module `{self.MODULE}`", problems)

    def test_the_clients_function_name_and_owner_must_agree(self):
        proven, sourced = vir_trust.read_proven(self.root)
        path = "c/" + self.CLIENT
        module = "c::t%queues::t%actual_arc_role_control"
        for mode in ("Exec", "Proof"):
            prefix = "proof " if mode == "Proof" else ""
            self.write(self.CLIENT, prefix + "fn client() {}")
            proven, sourced = vir_trust.read_proven(self.root)
            client_body = block("1:19: 1:21 (#0)" if mode == "Proof" else "1:13: 1:15 (#0)", path)
            honest = (
                f'(@ "{path}:1:1: 1:21 (#0)" (Function :name (Fun :path {module}::client) '
                f':owning_module {module} :mode {mode} :body {client_body}))\n'
            )
            self.assertEqual(vir_trust.check({"c": honest}, proven, {"c"}, sourced), [])
            impl_method = (
                f'(@ "{path}:1:1: 1:21 (#0)" (Function :name (Fun :path {module}::impl&%0::method) '
                f':owning_module {module} :mode {mode} :body {client_body}))\n'
            )
            impl_stub = impl_method.replace("::method)", "::extra)").replace(
                f":body {client_body}", ":attrs (FunctionAttrs :is_external_body true) :body None"
            )
            impl_twin = impl_method.replace("::method)", "::_VERUS_VERIFIED_extra)")
            self.write(self.CLIENT, "impl C {\n" + prefix + "fn method() {}\n" + prefix + "fn extra() {}\n}")
            methods, _ = vir_trust.read_proven(self.root)
            method_body = block("2:19: 2:21 (#0)" if mode == "Proof" else "2:13: 2:15 (#0)", path)
            extra_body = block("3:18: 3:20 (#0)" if mode == "Proof" else "3:12: 3:14 (#0)", path)
            log = impl_method.replace(":1:1: 1:21", ":2:1: 2:21").replace(client_body, method_body)
            log += (impl_stub + impl_twin).replace(":1:1: 1:21", ":3:1: 3:21").replace(client_body, extra_body)
            self.assertEqual(vir_trust.check({"c": log}, methods, {"c"}, sourced), [])
            bad_sub = impl_method.replace("::impl&%0::method)", "::sub::method)")
            self.assertTrue(vir_trust.check({"c": honest + bad_sub}, proven, {"c"}, sourced))
            bad_src = impl_method.replace(path, "c/src/other.rs")
            self.assertTrue(vir_trust.check({"c": honest + bad_src}, proven, {"c"}, sourced))
            assume = "(Block (> AssertAssume :is_assume true :expr (False) :msg None))"
            for source, name, owner in (
                (path, module + "::client", ""),
                (path, module + "::client", ":owning_module c::t%queues::t%different"),
                (path, module + "::t%nested::client", f":owning_module {module}"),
                ("c/src/queues/mod.rs", module + "::client", f":owning_module {module}"),
                ("c/src/queues/mod.rs", module + "::client", ":owning_module c::t%queues"),
                ("c/src/queues/mod.rs", "c::t%queues::other", f":owning_module {module}"),
            ):
                with self.subTest(mode=mode, source=source, name=name, owner=owner):
                    log = (
                        f'(@ "{source}:1:1: 1:21 (#0)" (Function :name (Fun :path {name}) '
                        f'{owner} :mode {mode} :body {assume}))'
                    )
                    problems = vir_trust.check({"c": honest + log}, proven, {"c"}, sourced)
                    self.assertTrue(any(problem.startswith(f"{path}: VIR function") for problem in problems), problems)

    def test_unmounted_inactive_mismatched_and_ambiguous_clients_are_rejected(self):
        for declaration, problem in (
            ("", "no module"),
            (self.MOUNT.replace("verus_keep_ghost", "test"), "no module"),
            (self.MOUNT.replace(self.CLIENT, "tests/unit/queues/other.rs"), "unresolved active proof module"),
            (self.MOUNT + self.MOUNT.replace("mod actual_arc_role_control", "mod again"), "ambiguous module"),
        ):
            with self.subTest(declaration=declaration):
                self.write("src/queues/mod.rs", declaration)
                with self.assertRaisesRegex(ValueError, problem):
                    vir_trust.read_proven(self.root)

    def test_a_missing_or_aliased_client_is_rejected(self):
        client = self.root / "c" / self.CLIENT
        client.unlink()
        with self.assertRaisesRegex(ValueError, "expected a regular proof client"):
            vir_trust.read_proven(self.root)
        client.symlink_to(self.root / "Cargo.toml")
        with self.assertRaisesRegex(ValueError, "expected a regular proof client"):
            vir_trust.read_proven(self.root)


class GenericMachine(unittest.TestCase):
    """The one-parameter form needs an authentic call, its exact compiler span and its declaring module."""

    IMPORT = "use verus_state_machines_macros::tokenized_state_machine;\n"
    CALL = "tokenized_state_machine! { Rights<T> { fields {} } }"
    OWNER = "c::t%m::t%Rights"

    def check(self, source, log):
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        return vir_trust.check({"c": log}, files)

    def output(self, span, name="issue_asserts", owner=OWNER, *, external=False):
        path = f"{owner}::impl&%2::{name}"
        body = "(Block (> AssertAssume :is_assume true :expr (False) :msg None))"
        return function(path, owner, external_body=external, mode="Proof", body=body).replace(
            "c/src/m.rs:1:1: 1:20 (#0)", span
        )

    def test_the_generic_machine_owns_its_generated_checks_and_token_methods(self):
        span = f"c/src/m.rs:2:1: 2:{len(self.CALL) + 1} (#77)"
        log = self.output(span) + self.output(span, "issue", external=True)
        self.assertEqual(self.check(self.IMPORT + self.CALL, log), [])
        call = "machine! { Rights<A> {\n    fields {}\n} }"
        source = (
            "use ::verus_state_machines_macros::{tokenized_state_machine as machine};\n"
            "use vstd::prelude::*;\nverus! {\n    " + call + "\n}"
        )
        self.assertEqual(self.check(source, self.output("c/src/m.rs:4:5: 6:4 (#91)")), [])

    def test_generic_machine_checks_and_external_bodies_stay_in_their_generated_modules(self):
        span = f"c/src/m.rs:2:1: 2:{len(self.CALL) + 1} (#77)"
        source = self.IMPORT + self.CALL
        for child in ("show", "take_step"):
            owner = self.OWNER + "::t%" + child
            body = self.output(span, "issue", owner, external=True).replace("impl&%2::", "")
            self.assertEqual(self.check(source, body), [])
            self.assertTrue(self.check(source, self.output(span, owner=owner)))
        for child in ("wrong", "wrong::t%show", "show::t%wrong", "take_step::t%show", "nested::t%take_step"):
            owner = self.OWNER + "::t%" + child
            for external in (False, True):
                with self.subTest(child=child, external=external):
                    suspect = self.output(span, owner=owner, external=external)
                    self.assertTrue(self.check(source, suspect))
                    # A forged parent owner cannot hide the descendant in the function path.
                    forged = suspect.replace(f":owning_module {owner}", f":owning_module {self.OWNER}")
                    self.assertTrue(self.check(source, forged))

    def test_handwritten_methods_and_other_expansions_are_checked_even_with_generated_names(self):
        call = "tokenized_state_machine! { Rights<T> { fn issue_asserts() { other!(); } } }"
        source = self.IMPORT + call
        span = f"c/src/m.rs:2:1: 2:{len(call) + 1} (#77)"
        honest = self.output(span, "issue", external=True)
        honest += function(self.OWNER + "::impl&%1::issue_asserts", self.OWNER, span="2:39: 2:59 (#0)", body=block("2:59: 2:72 (#0)"))
        self.assertEqual(self.check(source, honest), [])
        for suspect in (
            self.output(span.replace("#77", "#0")),
            self.output(span.replace("#77", "#other")),
            self.output(span.replace("#77", "#9")),
            self.output(span.replace("#77", "#07")),
            self.output(span.replace(" (#77)", "")),
            self.output(span.replace("m.rs", "neighbor.rs")),
            self.output("c/src/m.rs:2:40: 2:70 (#0)"),
            self.output("c/src/m.rs:2:61: 2:69 (#81)"),
            self.output(span, owner="c::t%m"),
            self.output(span).replace(":owning_module c::t%m::t%Rights", ":owning_module c::t%m"),
            self.output(span, owner="c::t%m::t%elsewhere::t%Rights"),
            self.output(span) + self.output(span),
        ):
            with self.subTest(suspect=suspect):
                failures = self.check(source, honest + suspect)
                self.assertTrue(any("::issue_asserts` is `assume`" in entry for entry in failures), failures)

    def test_only_the_simple_generic_header_is_recognized(self):
        for header in (
            "<>", "<_>", "<'a>", "<A,>", "<A,B>", "<A: Copy>", "<A = B>", "<const N: usize>",
            "<A> where A: Copy", "<A> {} extra", "<A> { } Rights",
        ):
            with self.subTest(header=header):
                call = self.CALL.replace("<T>", header)
                span = f"c/src/m.rs:2:1: 2:{len(call) + 1} (#77)"
                self.assertTrue(self.check(self.IMPORT + call, self.output(span)))

    def test_inactive_or_shadowed_machine_calls_cannot_own_a_matching_expansion(self):
        for prefix, suffix in (
            ("", ""), ("use crate::other as tokenized_state_machine;\n", ""),
            (self.IMPORT + "macro_rules! tokenized_state_machine { () => {} }\n", ""),
            (self.IMPORT + "#[cfg(any())]\n", ""), (self.IMPORT + "#[cfg(test)]\n", ""),
            (self.IMPORT + "other! {\n", "\n}"), (self.IMPORT + "/*\n", "\n*/"),
            (self.IMPORT + "mod sibling {\nuse verus_state_machines_macros::tokenized_state_machine;\n", "\n}"),
        ):
            with self.subTest(prefix=prefix):
                line = prefix.count("\n") + 1
                span = f"c/src/m.rs:{line}:1: {line}:{len(self.CALL) + 1} (#77)"
                self.assertTrue(self.check(prefix + self.CALL + suffix, self.output(span)))


class VirTrust(unittest.TestCase):
    def test_rejects_unterminated_quoted_atoms(self):
        for log in ('(a "bad)', '(a "bad)\\', r'(a "bad\")', '(a "bad)") "'):
            with self.subTest(log=log):
                with self.assertRaisesRegex(ValueError, "unterminated quoted atom"):
                    vir_trust.parse(log)

    def test_preserves_quoted_atoms(self):
        quoted = r'"escaped \"quote\" and backslash \\"' "\n" '"\u03bb\n\n(a b)"'
        self.assertEqual(
            vir_trust.parse(f"(a {quoted})"),
            [["a", r'"escaped \"quote\" and backslash \\"', '"\u03bb\n\n(a b)"']],
        )

    def test_reports_the_crate_with_a_malformed_quoted_atom(self):
        self.assertEqual(
            vir_trust.check({"c": '(a "bad)'}, {}),
            ["c: unterminated quoted atom at character 4 in the VIR log"],
        )

    def test_only_the_compilers_enum_temporary_resolution_is_accepted(self):
        datatype = "(Dt Path core::t%option::t%Option)"
        mutable_type = "(Typ MutRef (Typ Int (IntRange USize)))"
        enum_type = f"(Typ Datatype {datatype} ({mutable_type}) ())"
        scrutinee = f'(@@ "tmp" (Place Local (VarIdent "tmp" (VarIdentDisambiguate ResInfTemp 3))) {enum_type})'
        spec_read = "(UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)"
        read_scrutinee = f'(@@ "guard" (> ReadPlace {scrutinee} {spec_read}) {enum_type})'
        field = f'(FieldOpr :datatype {datatype} :variant "Some" :field "0" :get_variant false :check (VariantCheck None))'
        read_field = (f'(@@ "field" (> ReadPlace (@@ "field" (Place Field {field} {scrutinee}) '
                      f'{mutable_type}) {spec_read}) {mutable_type})')
        guard = (f'(@@ "guard" (> UnaryOpr (UnaryOpr IsVariant :datatype {datatype} :variant "Some") '
                 f'{read_scrutinee}) (Typ Bool))')
        resolution = f'(@@ "field" (> UnaryOpr (UnaryOpr HasResolved {mutable_type}) {read_field}) (Typ Bool))'
        value = f'(> AssertAssume :is_assume true :expr (@@ "s" (> Logical (LogicalOp Implies) {guard} {resolution}) (Typ Bool)) :msg None)'

        self.assertTrue(vir_trust.is_has_resolved(vir_trust.parse(value)[0]))
        control_flow = value.replace("core::t%option::t%Option", "core::t%ops::t%control_flow::t%ControlFlow")
        control_flow = control_flow.replace(f"({mutable_type}) ())", f"((Typ Int (IntRange USize)) {mutable_type}) ())")
        self.assertTrue(vir_trust.is_has_resolved(vir_trust.parse(control_flow.replace('"Some"', '"Continue"'))[0]))
        for forged in (
            value.replace("ResInfTemp", "RustcId"),
            value.replace('"tmp"', '"source"'),
            value.replace(scrutinee, scrutinee.replace("ResInfTemp 3", "ResInfTemp source")),
            value.replace(read_field, read_field.replace("ResInfTemp 3", "ResInfTemp 4")),
            value.replace(read_field, read_field.replace('"tmp"', '"other"')),
            value.replace(field, field.replace('"Some"', '"None"')),
            value.replace('"Some"', '"None"'),
            value.replace(field, field.replace('"0"', '"1"')),
            value.replace(field, field.replace(":get_variant false", ":get_variant true")),
            value.replace(field, field.replace(":check (VariantCheck None)", "")),
            value.replace("(LogicalOp Implies)", "(LogicalOp And)"),
            value.replace(resolution, resolution + " (Typ Bool)"),
            value.replace(resolution, guard),
            value.replace(":msg None", ':msg "written by the caller"'),
            value.replace(spec_read, "(ReadKind Move)"),
            value.replace(enum_type, enum_type.replace(f"({mutable_type})", f"({mutable_type} {mutable_type})")),
        ):
            with self.subTest(forged=forged):
                self.assertFalse(vir_trust.is_has_resolved(vir_trust.parse(forged)[0]))

    def test_scoped_moves_accept_only_the_inferred_enum_read_of_the_same_payload(self):
        entry = "(Dt Path euhedral_data_structures::t%sync::t%completion_hook::t%progress::t%Entry)"
        offered = f'(Typ Datatype {entry} ((Typ TypParam "T")) ())'
        registration = "euhedral_data_structures::t%sync::t%completion_hook::t%registration::t%Registration"
        claim = ('(Typ Datatype (Dt Path euhedral_data_structures::t%sync::t%claim_cell::t%ClaimGuard) '
                 f'((Typ Datatype (Dt Path core::t%option::t%Option) ({offered}) ())) ())')
        cases = (
            ("option::t%Option", "Some", '"claim"', claim,
             "euhedral_data_structures::sync::completion_hook::registration", "begin"),
            (registration, "Held", '"decision"', claim,
             "euhedral_data_structures::sync::completion_hook::registration", "impl&%2::register_call"),
            ("result::t%Result", "Err", '"outcome"', offered,
             "euhedral_data_structures::sync::completion_hook::registration", "finish_registration"),
            ("option::t%Option", "Some", '"item"', '(Typ TypParam "T")',
             "euhedral_data_structures::pool::object", "impl&%7::_VERUS_VERIFIED_get_or_create"),
            ("result::t%Result", "Err", '"result"', '(Typ TypParam "T")',
             "euhedral_data_structures::pool::return_drop", "finish_return"),
        )
        read = "(UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)"
        for kind, variant, local, payload, module, method in cases:
            if variant == "Held":
                datatype = f"(Dt Path {kind})"
                args = '(Typ TypParam "T")'
            else:
                datatype = f"(Dt Path core::t%{kind})"
                args = payload if variant == "Some" else f"(Typ Datatype (Dt Tuple 0) () ()) {payload}"
            enum_type = f"(Typ Datatype {datatype} ({args}) ())"
            place = f'(@@ "span" (Place Local (VarIdent {local} (VarIdentDisambiguate RustcId 12))) {enum_type})'
            field = f'(FieldOpr :datatype {datatype} :variant "{variant}" :field "0" :get_variant false :check (VariantCheck None))'
            tested = f'(@@ "span" (> ReadPlace {place} {read}) {enum_type})'
            projected = f'(@@ "span" (> ReadPlace (@@ "span" (Place Field {field} {place}) {payload}) {read}) {payload})'
            guard = (f'(@@ "span" (> UnaryOpr (UnaryOpr IsVariant :datatype {datatype} :variant "{variant}") '
                     f'{tested}) (Typ Bool))')
            resolution = f'(@@ "span" (> UnaryOpr (UnaryOpr HasResolved {payload}) {projected}) (Typ Bool))'
            assumption = (f'(> AssertAssume :is_assume true :expr (@@ "span" (> Logical (LogicalOp Implies) '
                          f'{guard} {resolution}) (Typ Bool)) :msg None)')

            def uses(body, owner=module, name=method):
                raw = (f"(Function :name (Fun :path {owner}::{name}) :owning_module {owner}"
                       f" :body {body})")
                return vir_trust.uses_in_body(vir_trust.parse(raw)[0], set())

            self.assertEqual(uses(assumption), {})
            self.assertEqual(uses(assumption, owner=MODULE), {"assume": 1})
            self.assertEqual(uses(assumption, name="unreviewed"), {"assume": 1})
            if variant == "Err":
                wrong_ok = assumption.replace("(Typ Datatype (Dt Tuple 0) () ())", "(Typ Int (IntRange USize))")
                self.assertEqual(uses(wrong_ok), {"assume": 1})
            elif local == '"item"':
                self.assertEqual(uses(assumption, name="impl&%9::_VERUS_VERIFIED_take_with_reset"), {"assume": 1})
            elif local == '"claim"':
                self.assertEqual(uses(assumption, name="finish"), {})
                self.assertEqual(uses(assumption, name="prepare_fire"), {})
                self.assertEqual(uses(assumption.replace(local, '"item"')), {"assume": 1})
            for forged in (
                assumption.replace("RustcId 12", "RustcId untrusted"),
                assumption.replace(projected, projected.replace("RustcId 12", "RustcId 13")),
                assumption.replace(projected, projected.replace(read, read.replace("18446744073709551615", "4"))),
                assumption.replace(read, "(ReadKind Spec)"),
                assumption.replace(payload, "(Typ MutRef T)"),
                assumption.replace(payload, "(Typ Int (IntRange USize))"),
                assumption.replace(field, field.replace('"0"', '"1"')),
                assumption.replace(f'"{variant}"', '"Other"'),
                assumption.replace("(LogicalOp Implies)", "(LogicalOp And)"),
                assumption.replace(":msg None", ':msg "written by the caller"'),
            ):
                with self.subTest(forged=forged):
                    self.assertEqual(uses(forged), {"assume": 1})

    def test_tagged_chain_move_resolves_only_its_actual_payload(self):
        module = "euhedral_data_structures::pool::banked_lifo::trusted::chain"
        datatype = f"(Dt Path {vir_trust.CHAIN_EDIT})"
        edit_type = f"(Typ Datatype {datatype} () ())"
        place = f'(@@ "edit" (Place Local (VarIdent "edit" (VarIdentDisambiguate RustcId 4))) {edit_type})'
        read = "(UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)"
        read_edit = f'(@@ "edit" (> ReadPlace {place} {read}) {edit_type})'
        for variant, payload_name in (("Push", "LinkOwner"), ("Pop", "SeenLink")):
            payload = f"(Typ Datatype (Dt Path {vir_trust.LINK_MODEL}::t%{payload_name}) () ())"
            tested = (f'(@@ "span" (> UnaryOpr (UnaryOpr IsVariant :datatype {datatype} '
                      f':variant "{variant}") {read_edit}) (Typ Bool))')
            projection = (f'(@@ "span" (> ReadPlace (@@ "span" (Place Field (FieldOpr :datatype {datatype} '
                          f':variant "{variant}" :field "0" :get_variant false :check (VariantCheck None)) '
                          f'{place}) {payload}) {read}) {payload})')
            resolved = f'(@@ "span" (> UnaryOpr (UnaryOpr HasResolved {payload}) {projection}) (Typ Bool))'
            body = (f'(> AssertAssume :is_assume true :expr (@@ "span" (> Logical (LogicalOp Implies) '
                    f'{tested} {resolved}) (Typ Bool)) :msg None)')

            def uses(expression, name="impl&%5::apply", owner=module):
                raw = f"(Function :name (Fun :path {owner}::{name}) :owning_module {owner} :body {expression})"
                return vir_trust.uses_in_body(vir_trust.parse(raw)[0], set())

            self.assertEqual(uses(body), {})
            self.assertEqual(uses(body, name="impl&%4::lost"), {})
            self.assertEqual(uses(body, name="impl&%5::lost"), {"assume": 1})
            self.assertEqual(uses(body, owner=MODULE), {"assume": 1})
            for forged in (
                body.replace('"edit"', '"other"'),
                body.replace(payload_name, "Other"),
                body.replace(':field "0"', ':field "1"'),
                body.replace(projection, projection.replace("RustcId 4", "RustcId 5")),
                body.replace(read, "(ReadKind Move)"),
                body.replace(":msg None", ':msg "user assumption"'),
            ):
                self.assertEqual(uses(forged), {"assume": 1})
                self.assertEqual(uses(forged, name="impl&%4::lost"), {"assume": 1})

    def test_pool_moves_accept_only_the_inferred_enum_read_of_the_same_payload(self):
        cases = (
            ("result::t%Result", "Ok", '"attempt"',
             '(Typ Datatype (Dt Path euhedral_data_structures::t%pool::t%banked_lifo::t%gate::t%BankReader) () ())',
             "euhedral_data_structures::pool::banked_lifo::banks", "impl&%1::_VERUS_VERIFIED_guard_current"),
            ("result::t%Result", "Ok", '"current"',
             '(Typ Datatype (Dt Tuple 2) ((Typ Int (IntRange U 64)) '
             '(Typ Datatype (Dt Path euhedral_data_structures::t%pool::t%banked_lifo::t%gate::t%BankReader) () ())) ())',
             "euhedral_data_structures::pool::banked_lifo::banks", "impl&%1::_VERUS_VERIFIED_pop_tagged"),
            ("option::t%Option", "Some", '"item"', '(Typ TypParam "T")',
             "euhedral_data_structures::pool::object", "impl&%7::_VERUS_VERIFIED_get_or_create"),
            ("option::t%Option", "Some", '"tmp"',
             '(Typ Datatype (Dt Path euhedral_data_structures::t%pool::t%recycler::t%LiveReturnOwner) ((Typ TypParam "T")) ())',
             "euhedral_data_structures::pool::recycler", "impl&%0::_VERUS_VERIFIED_close"),
            ("option::t%Option", "Some", '"tmp"',
             '(Typ Datatype (Dt Path euhedral_data_structures::t%pool::t%pooled::t%CheckedBox) ((Typ TypParam "T")) ())',
             "euhedral_data_structures::pool::pooled", "impl&%3::_VERUS_VERIFIED_return_on_drop"),
            ("result::t%Result", "Err", '"result"', '(Typ TypParam "T")',
             "euhedral_data_structures::pool::return_drop", "finish_return"),
            ("result::t%Result", "Err", '"result"',
             "(Typ Datatype (Dt Path euhedral_data_structures::t%cleanup::t%native::t%PanicPayload) () ())",
             "euhedral_data_structures::cleanup", "clear_remaining"),
            ("result::t%Result", "Err", '"tmp"',
             "(Typ Datatype (Dt Path euhedral_data_structures::t%cleanup::t%native::t%PanicPayload) () ())",
             "euhedral_data_structures::queues::plain_queue", "impl&%1::clear_items"),
            ("option::t%Option", "Some", '"tmp"', '(Typ TypParam "T")',
             "euhedral_data_structures::pool::object", "impl&%7::_VERUS_VERIFIED_take"),
            ("result::t%Result", "Err", '"result"',
             "(Typ Datatype (Dt Path euhedral_data_structures::t%cleanup::t%native::t%PanicPayload) () ())",
             "euhedral_data_structures::cleanup", "drop_and_record"),
        )
        read = "(UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)"
        for kind, variant, local, payload, module, method in cases:
            datatype = f"(Dt Path core::t%{kind})"
            if variant == "Some":
                args = payload
            elif variant == "Ok":
                args = f"{payload} (Typ Int (IntRange U 64))"
            else:
                args = f"(Typ Datatype (Dt Tuple 0) () ()) {payload}"
            enum_type = f"(Typ Datatype {datatype} ({args}) ())"
            origin = "ResInfTemp" if local == '"tmp"' else "RustcId"
            place = f'(@@ "span" (Place Local (VarIdent {local} (VarIdentDisambiguate {origin} 12))) {enum_type})'
            field = f'(FieldOpr :datatype {datatype} :variant "{variant}" :field "0" :get_variant false :check (VariantCheck None))'
            tested = f'(@@ "span" (> ReadPlace {place} {read}) {enum_type})'
            projected = f'(@@ "span" (> ReadPlace (@@ "span" (Place Field {field} {place}) {payload}) {read}) {payload})'
            guard = (f'(@@ "span" (> UnaryOpr (UnaryOpr IsVariant :datatype {datatype} :variant "{variant}") '
                     f'{tested}) (Typ Bool))')
            resolution = f'(@@ "span" (> UnaryOpr (UnaryOpr HasResolved {payload}) {projected}) (Typ Bool))'
            assumption = (f'(> AssertAssume :is_assume true :expr (@@ "span" (> Logical (LogicalOp Implies) '
                          f'{guard} {resolution}) (Typ Bool)) :msg None)')

            def uses(body, owner=module, name=method):
                raw = (f"(Function :name (Fun :path {owner}::{name}) :owning_module {owner}"
                       f" :body {body})")
                return vir_trust.uses_in_body(vir_trust.parse(raw)[0], set())

            self.assertEqual(uses(assumption), {})
            self.assertEqual(uses(assumption, owner=MODULE), {"assume": 1})
            self.assertEqual(uses(assumption, name="unreviewed"), {"assume": 1})
            self.assertEqual(uses(assumption, name=f"impl&%99::{method.rsplit('::', 1)[-1]}"), {"assume": 1})
            other_local, other_origin = (
                ('"item"' if variant == "Some" else '"result"', "RustcId")
                if origin == "ResInfTemp" else ('"tmp"', "ResInfTemp")
            )
            swapped = assumption.replace(f"{local} (VarIdentDisambiguate {origin}",
                                         f"{other_local} (VarIdentDisambiguate {other_origin}")
            self.assertEqual(uses(swapped), {"assume": 1})
            if variant == "Err":
                wrong_ok = assumption.replace("(Typ Datatype (Dt Tuple 0) () ())", "(Typ Int (IntRange USize))")
                self.assertEqual(uses(wrong_ok), {"assume": 1})
            elif variant == "Ok":
                wrong_err = assumption.replace("(Typ Int (IntRange U 64))", "(Typ Int (IntRange U 32))")
                self.assertEqual(uses(wrong_err), {"assume": 1})
                self.assertEqual(uses(assumption.replace(local, '"other"')), {"assume": 1})
            else:
                self.assertEqual(uses(assumption, name="_VERUS_VERIFIED_take_with_reset"), {"assume": 1})
            for forged in (
                assumption.replace(f"{origin} 12", f"{origin} untrusted"),
                assumption.replace(projected, projected.replace(f"{origin} 12", f"{origin} 13")),
                assumption.replace(projected, projected.replace(read, read.replace("18446744073709551615", "4"))),
                assumption.replace(read, "(ReadKind Spec)"),
                assumption.replace(payload, "(Typ MutRef T)"),
                assumption.replace(payload, "(Typ Int (IntRange USize))"),
                assumption.replace(field, field.replace('"0"', '"1"')),
                assumption.replace(f'"{variant}"', '"Other"'),
                assumption.replace("(LogicalOp Implies)", "(LogicalOp And)"),
                assumption.replace(":msg None", ':msg "written by the caller"'),
            ):
                with self.subTest(forged=forged):
                    self.assertEqual(uses(forged), {"assume": 1})

    def test_only_inferred_spec_reads_are_accepted_as_direct_resolution(self):
        before = '(> AssertAssume :is_assume true :expr (@@ "s" (> UnaryOpr (UnaryOpr HasResolved (Typ MutRef T)) '
        read = '(@@ "r" (> ReadPlace (@@ "p" (Place Local (VarIdent "source" (VarIdentDisambiguate RustcId 2))) (Typ MutRef T)) '
        kind = '(UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)'
        after = ') (Typ MutRef T))) (Typ Bool)) :msg None)'
        valid = before + read + kind + after
        self.assertTrue(vir_trust.is_has_resolved(vir_trust.parse(valid)[0]))
        for forged in (
            valid.replace("18446744073709551615", "6057"),
            valid.replace("(ReadKind Spec)", "(ReadKind Copy)"),
            valid.replace("(Typ MutRef T))) (Typ Bool)", "(Typ MutRef U))) (Typ Bool)"),
            valid.replace(":msg None", ':msg "caller"'),
        ):
            with self.subTest(forged=forged):
                self.assertFalse(vir_trust.is_has_resolved(vir_trust.parse(forged)[0]))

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

    def test_every_unchecked_use_in_a_proven_file_fails_and_the_rest_pass(self):
        problems = vir_trust.check({CRATE: PLANTED}, proven())
        self.assertEqual(
            sorted(problem.split("`")[1] for problem in problems),
            ["core::num::impl&%3::swap_bytes", "plant_admit", "plant_unreferenced"],
        )
        self.assertEqual(vir_trust.check({CRATE: PLANTED}, {}), [])

    def test_a_proven_file_verus_did_not_see_fails(self):
        problems = vir_trust.check({CRATE: PLANTED}, proven(path="c/src/elsewhere.rs", module="c::elsewhere"))
        self.assertEqual(problems, ["c/src/elsewhere.rs: proven, but Verus checked none of its functions"])
        self.assertEqual(vir_trust.check({CRATE: PLANTED}, proven(path="c/src/e.rs", module="c::e", text="")), [])

    def test_a_proven_file_whose_module_holds_none_of_the_logged_functions_fails(self):
        log = function("c::t%m::f", "c::t%m")
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::other", "fn f() {}")]}
        self.assertEqual(
            vir_trust.check({"c": log}, files),
            ["c/src/m.rs: inconsistent source or owner for VIR function `c::m::f`"],
        )

    def test_a_verus_spec_stub_passes_only_beside_its_verified_twin(self):
        stub = function("c::t%m::impl&%4::enter", "c::t%m", external_body=True)
        twin = function("c::t%m::impl&%4::_VERUS_VERIFIED_enter", "c::t%m", body=block("1:21: 1:23 (#0)"))
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", "impl C { fn enter() {} }")]}
        self.assertEqual(vir_trust.check({"c": stub + twin}, files), [])
        self.assertEqual(
            vir_trust.check({"c": stub + function("c::t%m::other", "c::t%m")}, files),
            ["c/src/m.rs: `impl&%4::enter` is `external_body`, which a proven file may not hold"],
        )

    def test_what_a_state_machine_writes_belongs_to_the_machine(self):
        log = function("c::t%m::lemma", "c::t%m", mode="Proof", span="3:7: 3:17 (#0)", body=block("3:18: 3:20 (#0)"))
        machine = (
            "use verus_state_machines_macros::tokenized_state_machine;\n"
            "tokenized_state_machine!(Machine { fields {} })\nproof fn lemma() {}"
        )
        log += generated_method(machine, "tokenized_state_machine!(Machine { fields {} })", "c::t%m::t%Machine")
        self.assertEqual(vir_trust.check({"c": log}, {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", machine)]}), [])
        other = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", "proof fn lemma() {}")]}
        self.assertEqual(
            vir_trust.check({"c": log}, other),
            ["c/src/m.rs: `known` is `external_body`, which a proven file may not hold"],
        )

    def test_inactive_machine_spellings_do_not_exempt_unchecked_output(self):
        log = function("c::t%m::lemma", "c::t%m")
        log += function("c::t%m::t%alt::unchecked_body", "c::t%m::t%alt", external_body=True)
        log += "(external_fn (Fun :path c::t%m::t%alt::unchecked_fn))"
        for inert in (
            "/* tokenized_state_machine! { alt {} } */",
            'const DOC: &str = r#"tokenized_state_machine! { alt {} }"#;',
            "macro_rules! never_called { () => { tokenized_state_machine! { alt {} } }; }",
            "other_macro! { tokenized_state_machine! { alt {} } }",
            "macro_rules! tokenized_state_machine { ($t:tt) => {} } tokenized_state_machine! { alt {} }",
            "macro_rules! verus { ($t:tt) => {} } verus! { tokenized_state_machine! { alt {} } }",
            "const PAIR: ((), ()) = ({}, tokenized_state_machine! { alt {} });",
            "#[cfg(any())] tokenized_state_machine! { alt {} }",
            "#[cfg(test)] verus_state_machines_macros::tokenized_state_machine! { alt {} }",
            "#[cfg(test)] verus! { tokenized_state_machine! { alt {} } }",
            "#[cfg(not(verus_keep_ghost))] mod another { tokenized_state_machine! { alt {} } }",
            "mod other { tokenized_state_machine! { alt {} } }",
            "unknown::tokenized_state_machine! { alt {} }",
        ):
            with self.subTest(inert=inert):
                source = (
                    "use verus_state_machines_macros::tokenized_state_machine;\n"
                    "use vstd::prelude::*;\nproof fn lemma() {}\n" + inert
                )
                files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
                self.assertEqual(
                    vir_trust.check({"c": log}, files),
                    [
                        "c/src/m.rs: `unchecked_body` is `external_body`, which a proven file may not hold",
                        "c/src/m.rs: `unchecked_fn` is `external_fn`, which a proven file may not hold",
                    ],
                )

    def test_machine_exemption_requires_a_canonical_binding(self):
        log = function("c::t%m::f", "c::t%m")
        log += function("c::t%m::t%alt::unverified", "c::t%m::t%alt", external_body=True)
        log += "(external_fn (Fun :path c::t%m::t%alt::glue))"
        for declarations in (
            "tokenized_state_machine! { alt {} }",
            "use crate::other as tokenized_state_machine; tokenized_state_machine! { alt {} }",
            "use crate::{other as tokenized_state_machine}; tokenized_state_machine! { alt {} }",
            "use crate::helpers::*; tokenized_state_machine! { alt {} }",
            (
                "mod verus_state_machines_macros { pub use crate::discard as tokenized_state_machine; } "
                "use verus_state_machines_macros::tokenized_state_machine; tokenized_state_machine! { alt {} }"
            ),
            (
                "use crate::{discard as verus_state_machines_macros}; "
                "verus_state_machines_macros::tokenized_state_machine! { alt {} }"
            ),
            (
                "use crate::discard as verus; "
                "verus! { verus_state_machines_macros::tokenized_state_machine! { alt {} } }"
            ),
            (
                "use crate::{discard as vstd}; use vstd::prelude::*; "
                "verus! { verus_state_machines_macros::tokenized_state_machine! { alt {} } }"
            ),
            (
                "use crate::helpers::*; "
                "verus! { verus_state_machines_macros::tokenized_state_machine! { alt {} } }"
            ),
        ):
            with self.subTest(declarations=declarations):
                source = "fn f() {} " + declarations + " emit_alt!();"
                files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
                self.assertEqual(
                    vir_trust.check({"c": log}, files),
                    [
                        "c/src/m.rs: `unverified` is `external_body`, which a proven file may not hold",
                        "c/src/m.rs: `glue` is `external_fn`, which a proven file may not hold",
                    ],
                )

    def test_canonical_grouped_imports_remain_active_in_verus_wrappers(self):
        source = """
            use ::verus_state_machines_macros::{tokenized_state_machine as machine};
            use vstd::prelude::{verus as verify};
            #[cfg(test)] use crate::other as vstd;
            fn f() {}
            verify! { machine! { Example {} } }
        """
        log = function("c::t%m::f", "c::t%m", span="5:13: 5:19 (#0)", body=block("5:20: 5:22 (#0)"))
        log += generated_method(source, "machine! { Example {} }", "c::t%m::t%Example")
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        self.assertEqual(vir_trust.check({"c": log}, files), [])

    def test_objective_exemption_requires_a_canonical_binding(self):
        log = function("c::t%m::f", "c::t%m") + "(external_fn (Fun :path c::t%m::_))"
        for declaration in (
            "macro_rules! discard { ($($t:tt)*) => {} } use discard as objective_tokens; objective_tokens!(M { t });",
            "use crate::{other as euhedral_weak_memory}; euhedral_weak_memory::objective_tokens!(M { t });",
            "use crate::{other as objective_tokens}; objective_tokens!(M { t });",
        ):
            with self.subTest(declaration=declaration):
                files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", "fn f() {} " + declaration)]}
                self.assertEqual(
                    vir_trust.check({"c": log}, files),
                    ["c/src/m.rs: `_` is `external_fn`, which a proven file may not hold"],
                )

    def test_file_backed_child_cannot_use_shadowed_canonical_macro_bindings(self):
        log = function("c::t%m::f", "c::t%m")
        log += function("c::t%m::t%alt::unverified", "c::t%m::t%alt", external_body=True)
        for parent, invocation in (
            (
                "macro_rules! tokenized_state_machine { ($($t:tt)*) => {} }",
                "use verus_state_machines_macros::tokenized_state_machine; tokenized_state_machine! { alt {} }",
            ),
            (
                "extern crate other as verus_state_machines_macros;",
                "::verus_state_machines_macros::tokenized_state_machine! { alt {} }",
            ),
        ):
            with self.subTest(parent=parent):
                texts = {"src/lib.rs": parent + " mod m;", "src/m.rs": "fn f() {} " + invocation}
                inherited = {}
                modules = vir_trust.modules_of("c", texts, inherited_rules=inherited)
                files = {"c": [vir_trust.ProvenFile(
                    "c/src/m.rs", modules["src/m.rs"], texts["src/m.rs"], inherited["src/m.rs"],
                    vir_trust.crate_externs(texts["src/lib.rs"]),
                )]}
                self.assertEqual(
                    vir_trust.check({"c": log}, files),
                    ["c/src/m.rs: `unverified` is `external_body`, which a proven file may not hold"],
                )

    def test_active_machine_exemption_follows_its_inline_or_verus_scope(self):
        source = """
            proof fn lemma() {}
            mod inner {
                use vstd::prelude::*;
                #[cfg_attr(verus_keep_ghost, cfg(not(test)))]
                verus! {
                    verus_state_machines_macros::tokenized_state_machine! { Example {} }
                }
            }
        """
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        log = function("c::t%m::lemma", "c::t%m")
        log += generated_method(
            source, "verus_state_machines_macros::tokenized_state_machine! { Example {} }", "c::t%m::t%inner::t%Example"
        )
        log += function("c::t%m::t%Example::unrelated", "c::t%m::t%Example", external_body=True)
        self.assertEqual(
            vir_trust.check({"c": log}, files),
            ["c/src/m.rs: `unrelated` is `external_body`, which a proven file may not hold"],
        )

    def test_objective_exemption_requires_an_active_invocation_in_the_owners_scope(self):
        source = """
            proof fn lemma() {}
            /* objective_tokens! { Machine { Instance } } */
            #[cfg(test)] objective_tokens! { Machine { Instance } }
            mod inner { euhedral_weak_memory::objective_tokens! { Machine { Instance } } }
        """
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", source)]}
        log = function("c::t%m::lemma", "c::t%m")
        log += "(external_fn (Fun :path c::t%m::t%inner::_))\n"
        log += "(external_fn (Fun :path c::t%m::_))"
        self.assertEqual(
            vir_trust.check({"c": log}, files),
            ["c/src/m.rs: `_` is `external_fn`, which a proven file may not hold"],
        )

    def test_a_file_mounted_by_a_path_attribute_has_the_module_that_mounts_it(self):
        texts = {
            "src/lib.rs": "mod t;\n",
            "src/t.rs": '#[cfg(verus_keep_ghost)]\n#[path = "t/verus/proofs.rs"]\nmod proofs;\n',
            "src/t/verus/proofs.rs": "proof fn p() {}\n",
        }
        modules = vir_trust.modules_of("c", texts)
        self.assertEqual(modules["src/t/verus/proofs.rs"], "c::t::proofs")
        self.assertEqual(modules["src/t.rs"], "c::t")

    def test_mounted_modules_keep_their_declared_paths_through_descendants_and_remounts(self):
        texts = {
            "src/lib.rs": "mod t;",
            "src/t.rs": '#[path = "nested/alias/mod.rs"] mod alias;',
            "src/nested/alias/mod.rs": "mod child;",
            "src/nested/alias/child.rs": 'mod grand; #[path = "../next/branch.rs"] mod remounted;',
            "src/nested/alias/child/grand/mod.rs": "mod deep;",
            "src/nested/alias/child/grand/deep.rs": "",
            "src/nested/next/branch.rs": "mod leaf;",
            "src/nested/next/leaf.rs": "",
        }
        expected = {
            "src/lib.rs": "c",
            "src/t.rs": "c::t",
            "src/nested/alias/mod.rs": "c::t::alias",
            "src/nested/alias/child.rs": "c::t::alias::child",
            "src/nested/alias/child/grand/mod.rs": "c::t::alias::child::grand",
            "src/nested/alias/child/grand/deep.rs": "c::t::alias::child::grand::deep",
            "src/nested/next/branch.rs": "c::t::alias::child::remounted",
            "src/nested/next/leaf.rs": "c::t::alias::child::remounted::leaf",
        }
        self.assertEqual(vir_trust.modules_of("c", texts), expected)
        self.assertEqual(vir_trust.modules_of("c", dict(reversed(tuple(texts.items())))), expected)

    def test_only_module_declarations_map_source_files(self):
        texts = {
            "src/lib.rs": """
                /* /* nested */ mod comment; */
                const TEXT: &str = r##"#[path = "string.rs"] mod string;"##;
                macro_rules! dormant { () => { mod macro_body; }; }
                pub(crate) mod inner {
                    #[allow(dead_code)]
                    #[path = r#"elsewhere.rs"#]
                    pub(super) mod child;
                    mod ordinary;
                }
            """,
            "src/comment.rs": "",
            "src/string.rs": "",
            "src/macro_body.rs": "",
            "src/inner/elsewhere.rs": "",
            "src/inner/ordinary.rs": "",
        }
        self.assertEqual(vir_trust.modules_of("c", texts), {
            "src/lib.rs": "c",
            "src/inner/elsewhere.rs": "c::inner::child",
            "src/inner/ordinary.rs": "c::inner::ordinary",
        })

    def test_ambiguous_source_ownership_fails_closed(self):
        for declaration, files in (
            ("mod x;", ("src/x.rs", "src/x/mod.rs")),
            ('mod x; #[path = "other.rs"] mod x;', ("src/x.rs", "src/other.rs")),
            ('mod x; #[path = "x.rs"] mod y;', ("src/x.rs",)),
            ('mod x {} #[path = "other.rs"] mod x;', ("src/other.rs",)),
        ):
            with self.subTest(declaration=declaration, files=files):
                texts = {"src/lib.rs": declaration} | dict.fromkeys(files, "")
                with self.assertRaisesRegex(ValueError, "ambiguous module"):
                    vir_trust.modules_of("c", texts)

    def test_inactive_modules_cannot_own_generated_proof_code(self):
        log = function("c::t%m::f", "c::t%m")
        log += function("c::t%m::t%alt::unchecked_body", "c::t%m::t%alt", external_body=True)
        log += "(external_fn (Fun :path c::t%m::t%alt::unchecked_fn))"
        for declaration, child in (
            ("#[cfg(test)] mod alt;", ""),
            ("#[r#cfg(test)] mod alt;", ""),
            ("#[cfg(any())] mod alt;", ""),
            ("#[cfg(debug_assertions)] mod alt;", ""),
            ("#[cfg(not(verus_keep_ghost))] mod alt;", ""),
            ("#[cfg_attr(verus_keep_ghost, cfg(test))] mod alt;", ""),
            ("mod alt;", "#![cfg(test)]"),
            ("mod alt;", "\ufeff#![cfg(test)]"),
        ):
            with self.subTest(declaration=declaration, child=child):
                source = "fn f() {}\n" + declaration
                texts = {"src/lib.rs": "mod m;", "src/m.rs": source, "src/m/alt.rs": child}
                modules = vir_trust.modules_of("c", texts)
                self.assertEqual(set(modules.values()), {"c", "c::m"})
                files = {"c": [vir_trust.ProvenFile("c/src/m.rs", modules["src/m.rs"], source)]}
                self.assertEqual(
                    vir_trust.check({"c": log}, files, sourced={"c": set(modules.values())}),
                    [
                        "c/src/m.rs: `unchecked_body` is `external_body`, which a proven file may not hold",
                        "c/src/m.rs: `unchecked_fn` is `external_fn`, which a proven file may not hold",
                    ],
                )

    def test_active_proof_modules_keep_their_own_source_boundary(self):
        source = """
            fn f() {}
            #[cfg(all(verus_keep_ghost, not(any(test, debug_assertions)),))]
            #[cfg_attr(verus_keep_ghost, r#path = "active.rs")]
            mod alt;
            #[cfg(not(verus_keep_ghost))]
            mod alt;
            #[r#path = "declared.rs"]
            mod raw_path;
        """
        texts = {
            "src/lib.rs": "mod m;",
            "src/m.rs": source,
            "src/m/alt.rs": "",
            "src/active.rs": "",
            "src/declared.rs": "",
            "src/m/raw_path.rs": "",
        }
        modules = vir_trust.modules_of("c", texts)
        self.assertEqual(modules, {
            "src/lib.rs": "c", "src/m.rs": "c::m",
            "src/active.rs": "c::m::alt", "src/declared.rs": "c::m::raw_path",
        })
        log = function("c::t%m::f", "c::t%m", span="2:13: 2:19 (#0)", body=block("2:20: 2:22 (#0)"))
        log += function("c::t%m::t%alt::trusted_body", "c::t%m::t%alt", external_body=True).replace(
            "c/src/m.rs", "c/src/active.rs"
        )
        log += "(external_fn (Fun :path c::t%m::t%alt::trusted_fn))"
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", modules["src/m.rs"], source)]}
        self.assertEqual(vir_trust.check({"c": log}, files, sourced={"c": set(modules.values())}), [])

    def test_unknown_configuration_and_ambiguous_active_path_fail_closed(self):
        for declaration, problem in (
            ("#[cfg(custom_configuration)] mod x;", "unsupported proof configuration"),
            ('#[cfg_attr(custom_configuration, path = "other.rs")] mod x;', "unsupported proof configuration"),
            ('#[cfg_attr(verus_keep_ghost, path = "other.rs")] #[r#path = "x.rs"] mod x;', "ambiguous module"),
        ):
            with self.subTest(declaration=declaration):
                texts = {"src/lib.rs": declaration, "src/x.rs": "", "src/other.rs": ""}
                with self.assertRaisesRegex(ValueError, problem):
                    vir_trust.modules_of("c", texts)

    def test_unchecked_macro_output_belongs_to_its_mounted_child(self):
        path = "src/nested/alias/child.rs"
        texts = {
            "src/lib.rs": "mod t;",
            "src/t.rs": '#[path = "nested/alias/mod.rs"] mod alias;',
            "src/nested/alias/mod.rs": "mod child;",
            path: "unchecked_macro!();",
        }
        modules = vir_trust.modules_of("c", texts)
        files = {"c": [vir_trust.ProvenFile("c/" + path, modules[path], texts[path])]}
        log = function("c::t%t::other", "c::t%t")
        generated = "c::t%t::t%alias::t%child"
        log += function(generated + "::generated_body", generated, external_body=True).replace("src/m.rs", path)
        log += "(external_fn (Fun :path " + generated + "::generated_unverified))"
        self.assertEqual(
            vir_trust.check({"c": log}, files, sourced={"c": set(modules.values())}),
            [
                "c/src/nested/alias/child.rs: `generated_body` is `external_body`, which a proven file may not hold",
                "c/src/nested/alias/child.rs: `generated_unverified` is `external_fn`, which a proven file may not hold",
            ],
        )
        log = function("c::t%unrelated::other", "c::t%unrelated")
        log += "(external_fn (Fun :path " + generated + "::generated_unverified))"
        self.assertEqual(
            vir_trust.check({"c": log}, files, sourced={"c": set(modules.values())}),
            ["c/src/nested/alias/child.rs: `generated_unverified` is `external_fn`, which a proven file may not hold"],
        )

    def test_an_unverified_function_in_a_proven_file_fails_but_the_objective_check_passes(self):
        log = function("c::t%m::f", "c::t%m") + "(external_fn (Fun :path c::t%m::impl&%1::drop))\n"
        log += "(external_fn (Fun :path c::t%m::_))\n"
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", "fn f() {}\neuhedral_weak_memory::objective_tokens!(M { t });")]}
        self.assertEqual(
            vir_trust.check({"c": log}, files),
            ["c/src/m.rs: `impl&%1::drop` is `external_fn`, which a proven file may not hold"],
        )

    def test_an_inline_module_is_its_file_s_and_a_module_with_its_own_file_is_not(self):
        log = function("c::t%m::f", "c::t%m") + "(external_fn (Fun :path c::t%m::t%inner::sneak))\n"
        log += "(external_fn (Fun :path c::t%m::t%trusted::glue))\n"
        files = {"c": [vir_trust.ProvenFile("c/src/m.rs", "c::m", "fn f() {}")]}
        self.assertEqual(
            vir_trust.check({"c": log}, files, sourced={"c": {"c", "c::m", "c::m::trusted"}}),
            ["c/src/m.rs: `sneak` is `external_fn`, which a proven file may not hold"],
        )

    def test_a_missing_or_empty_log_fails(self):
        self.assertIn("no VIR log", vir_trust.check({}, proven())[0])
        self.assertIn("no VIR log", vir_trust.check({CRATE: ""}, proven())[0])
        self.assertIn("no VIR log", vir_trust.check({}, {}, {"euhedral_new"})[0])

    def test_a_log_of_another_crate_fails(self):
        problems = vir_trust.check({"euhedral_hashing": PLANTED}, {})
        self.assertIn("none of the crate's functions", problems[0])

    def test_roots_with_separate_exec_and_proof_bodies_pass(self):
        logs = {"a": root_function("a", "Exec", BODY), "b": root_function("b", "Proof", BODY)}
        self.assertEqual(vir_trust.check(logs, ROOT_FILES, ROOT_FILES), [])

    def test_roots_cannot_share_identical_vir(self):
        shared = root_function("a", "Exec", BODY) + root_function("b", "Proof", BODY)
        self.assertEqual(
            vir_trust.check({"a": shared, "b": shared}, ROOT_FILES, ROOT_FILES),
            ["a: foreign verified body in VIR: b::t%m::f",
             "b: VIR log has the same contents as a",
             "b: foreign verified body in VIR: a::t%m::f"],
        )

    def test_swapped_root_logs_do_not_prove_either_crate(self):
        logs = {"a": root_function("b", "Exec", BODY), "b": root_function("a", "Proof", BODY)}
        problems = vir_trust.check(logs, ROOT_FILES, ROOT_FILES)
        for crate in ROOT_FILES:
            self.assertIn(f"{crate}: no Exec or Proof function body from a proven file in its VIR log", problems)

    def test_imported_functions_do_not_establish_the_logging_crate(self):
        owner = root_function("b", "Exec", BODY)
        for imported in (
            root_function("a", "Exec", "None"),
            root_function("a", "Proof", "()"),
            root_function("a", "Spec", BODY),
            root_function("a", "Exec", BODY, source="b/src/m.rs"),
            root_function("b", "Exec", BODY, source="a/src/m.rs"),
        ):
            with self.subTest(imported=imported):
                problems = vir_trust.check({"a": imported + owner, "b": owner}, ROOT_FILES, ROOT_FILES)
                self.assertIn("a: no Exec or Proof function body from a proven file in its VIR log", problems)

    def test_the_workspace_s_verified_crates_are_found_from_their_manifests(self):
        found = {entry.crate for entry in vir_trust.discover(vir_trust.ROOT).values()}
        self.assertTrue({"euhedral_weak_memory", "euhedral_data_structures"} <= found, found)
        self.assertIn("euhedral_core", found)

    def test_methods_of_one_name_in_two_impls_are_two_items(self):
        module = "c::t%m"
        self.assertEqual(vir_trust.within("c::t%m::impl&%2::enter", module), "impl&%2::enter")
        self.assertEqual(vir_trust.within("c::t%m::impl&%5::enter", module), "impl&%5::enter")
        self.assertEqual(vir_trust.within("c::t%m::free", module), "free")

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


class FrameResolutionReceipts(unittest.TestCase):
    def test_only_the_exact_inferred_move_is_accepted_once_at_its_owner(self):
        receipt = r"""
(> AssertAssume :is_assume true :expr (@@ _ (> Logical (LogicalOp Implies) (@@ _ (> UnaryOpr (UnaryOpr
IsVariant :datatype (Dt Path core::t%option::t%Option) :variant "Some") (@@ _ (> ReadPlace (@@ _ (Place
Local (VarIdent "tmp" (VarIdentDisambiguate ResInfTemp 0))) (Typ Datatype (Dt Path
core::t%option::t%Option) ((Typ TypParam "F")) ())) (UnfinalizedReadKind :preliminary_kind (ReadKind
Spec) :id 18446744073709551615)) (Typ Datatype (Dt Path core::t%option::t%Option) ((Typ TypParam "F"))
()))) (Typ Bool)) (@@ _ (> UnaryOpr (UnaryOpr HasResolved (Typ TypParam "F")) (@@ _ (> ReadPlace (@@ _
(Place Field (FieldOpr :datatype (Dt Path core::t%option::t%Option) :variant "Some" :field "0"
:get_variant false :check (VariantCheck None)) (@@ _ (Place Local (VarIdent "tmp" (VarIdentDisambiguate
ResInfTemp 0))) (Typ Datatype (Dt Path core::t%option::t%Option) ((Typ TypParam "F")) ()))) (Typ
TypParam "F")) (UnfinalizedReadKind :preliminary_kind (ReadKind Spec) :id 18446744073709551615)) (Typ
TypParam "F"))) (Typ Bool))) (Typ Bool)) :msg None)
"""
        owner = "euhedral_core::t%verus::t%once_continuation"

        earlier = """
(Param :name (VarIdent "slot" (VarIdentDisambiguate RustcId 2)))
(Param :name (VarIdent "ran" (VarIdentDisambiguate RustcId 4)))
(Param :name (VarIdent "invoke" (VarIdentDisambiguate RustcId 6)))
(PatternBinding :name (VarIdent "called" (VarIdentDisambiguate RustcId 49)))
(PatternBinding :name (VarIdent "f" (VarIdentDisambiguate RustcId 19)))
(PatternBinding :name (VarIdent "f" (VarIdentDisambiguate RustcId 99)))
"""
        binding = '(PatternBinding :name (VarIdent "tmp" (VarIdentDisambiguate ResInfTemp 0)))'
        read = '(Place Local (VarIdent "tmp" (VarIdentDisambiguate ResInfTemp 0)))'

        def uses(body, path=owner + "::complete", local_forms=binding + read):
            vir = function(path, owner, body=f"(Block {earlier} {local_forms} {body})")
            item, = vir_trust.parse(vir)
            return vir_trust.uses_in_body(vir_trust.spanned(item, "Function"), set())

        self.assertEqual(uses(receipt), {})
        relocated = receipt.replace('@@ _', '@@ "elsewhere"').replace("ResInfTemp 0", "ResInfTemp 19")
        renamed_read = read.replace("ResInfTemp 0", "ResInfTemp 19")
        renamed_binding = binding.replace("ResInfTemp 0", "ResInfTemp 19")
        self.assertEqual(uses(relocated, local_forms=renamed_binding + renamed_read), {})
        self.assertIn("assume", uses(relocated))
        self.assertIn("assume", uses(relocated, local_forms=binding + renamed_read))
        self.assertIn("assume", uses(receipt, local_forms=read))
        self.assertIn("assume", uses(relocated, local_forms=binding + renamed_binding + read))
        for changed in (
            "",
            receipt + receipt,
            receipt.replace("Spec) :id 18446744073709551615", "Spec) :id 0"),
            receipt.replace("ResInfTemp 0", "RustcId 0"),
            receipt.replace("ResInfTemp 0", "ResInfTemp bogus"),
            receipt.replace("ResInfTemp 0", "ResInfTemp 1", 1),
            receipt.replace(':variant "Some"', ':variant "None"'),
            receipt + "(> AssertAssume :is_assume true :expr (False) :msg None)",
        ):
            self.assertIn("assume", uses(changed))
        self.assertIn("assume", uses(receipt, owner + "::other"))

        # The batch iterator's temporary follows seven bindings, not six.
        batch = "euhedral_core::t%verus::t%generic_batch"
        param = '(Param :name (VarIdent "active" (VarIdentDisambiguate RustcId 8)))'

        def batch_uses(body):
            log = function(batch + "::drain", batch, body=f"(Block {earlier} {param} {binding} {read} {body})")
            item, = vir_trust.parse(log)
            return vir_trust.uses_in_body(vir_trust.spanned(item, "Function"), set())

        self.assertEqual(batch_uses(receipt), {})
        for changed in ("", receipt + receipt, receipt.replace(':field "0"', ':field "1"')):
            self.assertIn("assume", batch_uses(changed))


if __name__ == "__main__":
    unittest.main()
