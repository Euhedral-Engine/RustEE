//! A4 Build conditions: a proven file tests only the listed `cfg` predicates and gates to Verus only a few kinds of item.

use super::items::{after_attributes, comma_parts, group};
use super::tokens::{Lines, Token, is};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, axioms_of};

/// A4: the build conditions a proven file may test, as their tokens (a string's text is dropped): Verus's, a target's
/// atomics (the same for Verus and the release build) and `not(doc)` (set by neither).
pub(super) const A4_PREDICATES: &[&str] = &[
    "verus_keep_ghost",
    "not ( verus_keep_ghost )",
    "not ( doc )",
    "target_has_atomic =",
    "target_has_atomic_primitive_alignment =",
];

/// A4: the build conditions of a proven file that are not on the list (`A4_PREDICATES`), a `cfg!`, a `cfg_attr` that
/// sets a `path` or a `cfg`, and an item only Verus compiles that is not a `use`, a `mod x;`, a trait, a function, a
/// `const _` or an impl of `Objective` (a statement, a field or another item under Verus's cfg would let Verus prove
/// code the release build does not run).
pub(super) fn condition_problems(tokens: &[Token]) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if is(tokens, at, "cfg") && is(tokens, at + 1, "!") {
            found.push(("A4: `cfg!`".to_owned(), line));
        }
        if !is(tokens, at, "#") {
            continue;
        }
        let inner = is(tokens, at + 1, "!");
        let bracket = at + 1 + usize::from(inner);
        let attribute = group(tokens, bracket);
        let name = attribute.get(1).map_or("", |t| t.text.as_str());
        if !is(tokens, bracket, "[")
            || !matches!(name, "cfg" | "cfg_attr")
            || !is(attribute, 2, "(")
        {
            continue;
        }
        let parts = comma_parts(attribute, 2);
        let Some(&(from, to)) = parts.first() else {
            continue;
        };
        let predicate = attribute[from..to]
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        if !A4_PREDICATES.contains(&predicate.as_str()) {
            found.push((
                format!("A4: the build condition `{predicate}` is not on the list"),
                line,
            ));
            continue;
        }
        if name == "cfg_attr" {
            let sets = parts[1..]
                .iter()
                .any(|&(f, _)| matches!(attribute[f].text.as_str(), "path" | "cfg" | "cfg_attr"));
            if sets {
                found.push((
                    "A4: a `cfg_attr` that sets a `path` or a `cfg`".to_owned(),
                    line,
                ));
            }
            continue;
        }
        if inner {
            found.push(("A4: a `#![cfg]` on a whole file".to_owned(), line));
            continue;
        }
        if predicate != "verus_keep_ghost" {
            continue;
        }
        let word = after_attributes(tokens, bracket + attribute.len());
        let kinds = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
        let header_end = (word..tokens.len())
            .find(|e| matches!(tokens[*e].text.as_str(), "{" | ";"))
            .unwrap_or(tokens.len());
        let objective_impl = tokens[word..header_end]
            .iter()
            .any(|t| t.text == "Objective")
            && tokens[word..header_end].iter().any(|t| t.text == "for");
        let fine = match (kinds(word), kinds(word + 1)) {
            ("use" | "trait" | "fn", _) => true,
            ("unsafe", "trait") => true,
            ("mod", _) => is(tokens, word + 2, ";"),
            ("const", "_") => true,
            ("impl" | "unsafe", _) => objective_impl,
            _ => false,
        };
        if !fine {
            found.push((
                format!("A4: `{} {}` only Verus compiles, and it is not a use, a module file, a trait, a function, a `const _` or an `Objective` impl", kinds(word), kinds(word + 1)),
                line,
            ));
        }
    }
    found
}

#[test]
fn a_proven_file_tests_only_the_listed_build_conditions() {
    let file = "euhedral-data-structures/src/a.rs";
    let check = |text: &str| axioms_of("partly", &[file], &[(file, text)]).0;
    let fine = "mod m {}\n#[cfg(verus_keep_ghost)]\nuse m::*;\n#[cfg(verus_keep_ghost)]\npub trait T {}\n\
                #[cfg(verus_keep_ghost)]\nconst _: () = ();\n#[cfg(verus_keep_ghost)]\nunsafe impl Objective for S {}\n\
                #[cfg(not(verus_keep_ghost))]\nmod erased {}\n#[cfg_attr(not(doc), allow(unused))]\nfn f() {}\n\
                #[cfg(target_has_atomic = \"64\")]\nconst A: u8 = 1;\n";
    assert_eq!(check(fine), Vec::<String>::new());
    for bad in [
        "#[cfg(debug_assertions)]\nfn f() {}\n",
        "#[cfg(test)]\nmod tests {}\n",
        "#[cfg(any(verus_keep_ghost, unix))]\nfn f() {}\n",
        "fn f() -> bool { cfg!(verus_keep_ghost) }\n",
        "#[cfg_attr(verus_keep_ghost, path = \"b.rs\")]\nmod b;\n",
        "#[cfg_attr(not(doc), cfg(verus_keep_ghost))]\nfn f() {}\n",
        "#![cfg(verus_keep_ghost)]\n",
        "fn f() {\n    #[cfg(verus_keep_ghost)]\n    let x = 1;\n}\n",
        "#[cfg(verus_keep_ghost)]\nimpl S {\n    fn extra(&self) {}\n}\n",
        "#[cfg(verus_keep_ghost)]\nstruct S;\n",
        "struct S {\n    #[cfg(verus_keep_ghost)]\n    x: u8,\n}\n",
    ] {
        let problems = check(bad);
        assert!(
            axioms_named(&problems).contains(&"A4"),
            "{bad}: {problems:?}"
        );
    }
}
