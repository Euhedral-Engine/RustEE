//! A3 Names: each macro, attribute and derive of a proven file is on the lists, and no `macro_rules!` outside the
//! proven files takes a listed name.

use std::collections::BTreeSet;

use super::paths::{attribute_names, macro_call_path};
use super::tokens::{Lines, Token, is};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, axioms_of};

/// A3: the macros a proven file may call, beside the `macro_rules!` of proven files: Verus's (with the clauses of
/// `tokenized_state_machine!`) and core's assertions.
pub(super) const A3_MACROS: &[&str] = &[
    "verus",
    "proof",
    "proof_decl",
    "proof_with",
    "verus_exec_expr",
    "open_atomic_invariant",
    "open_atomic_invariant_in_proof",
    "open_local_invariant",
    "tokenized_state_machine",
    "verus_impl",
    "init",
    "transition",
    "property",
    "debug_assert",
    "unimplemented",
];

/// Verus's clause words, which `!` may follow in a clause (`ensures !x`) without calling a macro.
pub(super) const CLAUSE_WORDS: &[&str] = &[
    "requires",
    "ensures",
    "recommends",
    "invariant",
    "invariant_except_break",
    "decreases",
    "returns",
    "via",
];

/// A3: the attributes a proven file may name by one segment: Rust's built-in ones that change no code, and Verus's.
pub(super) const A3_ATTRIBUTES: &[&str] = &[
    "allow",
    "cfg",
    "cfg_attr",
    "derive",
    "doc",
    "inline",
    "macro_export",
    "feature",
    "verus_verify",
    "verus_spec",
    "trigger",
    "inductive",
    "invariant",
    "sharding",
];

/// A3: the `verifier::` attributes a proven file may name.
pub(super) const A3_VERIFIER: &[&str] = &[
    "accept_recursive_types",
    "atomic",
    "ext_equal",
    "external",
    "external_body",
    "external_fn_specification",
    "external_trait_specification",
    "external_type_specification",
    "type_invariant",
];

/// A3: the derives a proven file may name.
pub(super) const A3_DERIVES: &[&str] = &["Clone", "Copy"];

/// A3: the macros, attributes and derives of a proven file that are not on the lists, with `macro_rules!` names of the
/// proven files (`proven_macros`) allowed as macros.
pub(super) fn name_problems(tokens: &[Token], proven_macros: &BTreeSet<String>) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if let Some(call) = macro_call_path(tokens, at).filter(|c| !CLAUSE_WORDS.contains(&c[0])) {
            let name = call.last().copied().unwrap_or("");
            if !A3_MACROS.contains(&name) && !proven_macros.contains(name) {
                found.push((
                    format!("A3: the macro `{}!` is not on the list", call.join("::")),
                    line,
                ));
            }
        }
        let (mut names, mut derives) = (Vec::new(), Vec::new());
        attribute_names(tokens, at, &mut names, &mut derives);
        for name in names {
            let fine = match name.as_slice() {
                [one] => A3_ATTRIBUTES.contains(one),
                ["verifier", one] => A3_VERIFIER.contains(one),
                _ => false,
            };
            if !fine {
                found.push((
                    format!("A3: the attribute `{}` is not on the list", name.join("::")),
                    line,
                ));
            }
        }
        for name in derives {
            if !matches!(name.as_slice(), [one] if A3_DERIVES.contains(one)) {
                found.push((
                    format!("A3: the derive `{}` is not on the list", name.join("::")),
                    line,
                ));
            }
        }
        if is(tokens, at, "verus_verify")
            && is(tokens, at + 1, "(")
            && is(tokens, at.wrapping_sub(1), "[")
        {
            found.push(("A3: `verus_verify` with arguments".to_owned(), line));
        }
    }
    found
}

/// A3 for every file of a crate with proven code: no `#[macro_use]`, and no `macro_rules!` outside the proven files
/// under a listed name or a proven file's macro name, so no macro in textual scope stands in for one.
pub(super) fn textual_macro_problems(
    tokens: &[Token],
    proven: bool,
    proven_macros: &BTreeSet<String>,
) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        if is(tokens, at, "macro_use") {
            found.push(("A3: `#[macro_use]`".to_owned(), tokens[at].line));
        }
        if !proven && is(tokens, at, "macro_rules") && is(tokens, at + 1, "!") {
            let name = tokens.get(at + 2).map_or("", |t| t.text.as_str());
            if A3_MACROS.contains(&name)
                || A3_ATTRIBUTES.contains(&name)
                || proven_macros.contains(name)
            {
                found.push((
                    format!(
                        "A3: `macro_rules! {name}` outside the proven files takes a listed name"
                    ),
                    tokens[at].line,
                ));
            }
        }
    }
    found
}

#[test]
fn a_proven_file_names_only_listed_macros_attributes_and_derives() {
    let file = "euhedral-data-structures/src/a.rs";
    let plain = "euhedral-data-structures/src/b.rs";
    let check =
        |text: &str, other: &str| axioms_of("partly", &[file], &[(file, text), (plain, other)]).0;
    let fine = "#[derive(Clone, Copy)]\nstruct S;\nmacro_rules! m { () => {}; }\nverus! {\n\
                #[verifier::external_body]\n#[inline]\nfn f() requires true { debug_assert!(true); m!(); }\n}\n";
    assert_eq!(check(fine, ""), Vec::<String>::new());
    for bad in [
        "#[derive(Debug)]\nstruct S;\n",
        "#[derive(serde::Serialize)]\nstruct S;\n",
        "#[serde::x]\nstruct S;\n",
        "#[verifier::foo]\nfn f() {}\n",
        "#[cfg_attr(verus_keep_ghost, foreign)]\nfn f() {}\n",
        "fn f() { println!(); }\n",
        "fn f() { other::m!(); }\n",
        "#[verus_verify(x)]\nfn f() {}\n",
        "#[derive(Clone, Serialize)]\nstruct S;\n",
        "#[cfg_attr(not(doc), twist)]\nfn f() {}\n",
        "#![cfg_attr(not(doc), derive(Twist))]\n",
        "#[macro_use]\nmod x {}\n",
    ] {
        let problems = check(bad, "");
        assert_eq!(
            axioms_named(&problems).first(),
            Some(&"A3"),
            "{bad}: {problems:?}"
        );
    }
    // Every file of the crate: no `#[macro_use]`, and no listed name defined outside the proven files.
    for other in [
        "#[macro_use]\nmod x;\n",
        "macro_rules! verus { () => {}; }\n",
        "macro_rules! m { () => {}; }\n",
    ] {
        let problems = check(fine, other);
        assert_eq!(axioms_named(&problems), ["A3"], "{other}: {problems:?}");
    }
}
