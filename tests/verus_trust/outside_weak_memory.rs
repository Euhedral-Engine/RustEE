//! A8 outside `euhedral-weak-memory/src`: no `Objective` impl is written by hand (the `objective_tokens!` macro checks
//! one before it writes it); the only `vstd` paths named are on `ALLOWED_VSTD`, so vstd's sequentially consistent
//! atomics and its invariants are out of reach, and no `inner` function could open one by another route; no struct,
//! enum or type alias holds a thread's view, which moves through function arguments only.

use super::items::item_body;
use super::paths::path_tree;
use super::tokens::{Token, is};

// The tests below run the whole scan.
use super::fixtures::one;
use super::scan;

/// The names that only `euhedral-weak-memory` may use or write. (`vstd::atomic` has the sequentially consistent atomics.)
pub(super) const BANNED_NAMES: &[&str] = &[
    "AtomicInvariant",
    "atomic_ghost",
    "atomic_with_ghost",
    "struct_with_invariants",
    "LocalInvariant",
    "open_local_invariant",
];

/// The `vstd` paths that code outside the layer may name; any other path (also by a brace group, a glob, an `as` or a
/// bare `vstd`) is a problem, so a new vstd name stays out until the list gains it.
pub(super) const ALLOWED_VSTD: &[&str] = &[
    "vstd::cell::CellId",
    "vstd::invariant::InvariantPredicate",
    "vstd::invariant::OpenInvariantCredit",
    "vstd::multiset::Multiset",
    "vstd::multiset::group_multiset_axioms",
    "vstd::open_atomic_invariant",
    "vstd::open_atomic_invariant_in_proof",
    "vstd::predicate::Predicate",
    "vstd::prelude::*",
    "vstd::resource::Loc",
    "vstd::resource::ghost_var::GhostVar",
    "vstd::tokens::InstanceId",
    "vstd::wrapping::i64_specs::wrapping_add",
    "vstd::wrapping::i64_specs::wrapping_sub",
];

/// The `vstd` paths named at `at` (empty when the token is not `vstd`).
pub(super) fn vstd_paths(tokens: &[Token], at: usize) -> Vec<String> {
    let mut out = Vec::new();
    if is(tokens, at, "vstd") && !(at > 0 && is(tokens, at - 1, ".")) {
        if is(tokens, at + 1, "::") {
            path_tree(tokens, at + 2, "vstd", &mut out);
        } else {
            out.push("vstd".to_owned());
        }
    }
    out
}

/// vstd's macros that open an invariant. Outside the weak-memory crate they may open only an objective one, whose
/// invariant is reached through `inner()`.
pub(super) const OPENERS: &[&str] = &["open_atomic_invariant", "open_atomic_invariant_in_proof"];

/// Whether the invariant opened by the macro call at `at` is written `<expr>.inner() => ..` (after the credit's
/// `credit =>` in `open_atomic_invariant_in_proof!`).
pub(super) fn opens_through_inner(tokens: &[Token], at: usize) -> bool {
    if !(is(tokens, at + 1, "!") && is(tokens, at + 2, "(")) {
        return false;
    }
    let mut arrows =
        (at + 3..tokens.len()).filter(|i| is(tokens, *i, "=") && is(tokens, i + 1, ">"));
    if is(tokens, at, "open_atomic_invariant_in_proof") {
        arrows.next();
    }
    let Some(arrow) = arrows.next() else {
        return false;
    };
    arrow >= 4
        && is(tokens, arrow - 1, ")")
        && is(tokens, arrow - 2, "(")
        && is(tokens, arrow - 3, "inner")
        && is(tokens, arrow - 4, ".")
}

/// A problem found outside the weak-memory crate: (what, line).
pub(super) fn outside_problems(tokens: &[Token]) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let word = token.text.as_str();
        let line = token.line;
        if BANNED_NAMES.contains(&word) {
            found.push((format!("uses the banned name `{word}`"), line));
        }
        for path in vstd_paths(tokens, i) {
            if !ALLOWED_VSTD.contains(&path.as_str()) {
                found.push((
                    format!("names the vstd path `{path}`, which is not allowed"),
                    line,
                ));
            }
        }
        if word == "inner" && i > 0 && is(tokens, i - 1, "fn") {
            found.push((
                "writes an `inner` function, which only the layer may".to_owned(),
                line,
            ));
        }
        if word.starts_with("PAtomicU") || word.starts_with("PAtomicI") || word == "PAtomicBool" {
            found.push((
                format!("uses vstd's sequentially consistent atomic `{word}`"),
                line,
            ));
        }
        if OPENERS.contains(&word) && is(tokens, i + 1, "!") && !opens_through_inner(tokens, i) {
            found.push((
                format!("opens an invariant other than through `inner()`: `{word}`"),
                line,
            ));
        }
        if word == "Objective" && is(tokens, i + 1, "for") {
            found.push(("writes an `Objective` impl by hand".to_owned(), line));
        }
        if matches!(word, "struct" | "enum" | "type") {
            let Some(body) = item_body(tokens, i) else {
                continue;
            };
            if let Some(view) = body.iter().find(|t| {
                matches!(
                    t.text.as_str(),
                    "ViewSeen" | "ReleaseViewSeen" | "AcquireViewSeen"
                )
            }) {
                found.push((format!("holds a `{}` in a {word}", view.text), line));
            }
        }
    }
    found
}

pub(super) const LAYER: &str = "euhedral-weak-memory/src/";

#[test]
fn each_banned_name_is_found_outside_the_layer_and_allowed_inside_it() {
    for text in [
        "use vstd::invariant::AtomicInvariant;",
        "atomic_with_ghost!(x => load());",
        "use vstd::atomic_ghost::*;",
        "use vstd::atomic::PermissionU64;",
        "use vstd::{rwlock::RwLock, atomic::PermissionPtr};",
        "use vstd::invariant as inv;",
        "let n = vstd::open_local_invariant!(i => g => {});",
        "use vstd;",
        "use vstd::prelude::*; use vstd::cell::invcell::*;",
        "pub struct Mine; impl Mine { pub proof fn inner(&self) {} }",
        "struct_with_invariants!{ struct S {} }",
        "open_atomic_invariant!(&i => g => {});",
        "open_atomic_invariant_in_proof!(c => &i => g => {});",
        "open_atomic_invariant_in_proof!(c.inner() => &i => g => {});",
        "let a: PAtomicU64;",
        "let a: PAtomicI32;",
        "let a: PAtomicBool;",
        "use vstd::rwlock::RwLock;",
        "unsafe impl Objective for T {}",
    ] {
        let (outside, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert!(!outside.is_empty(), "{text}: {outside:?}");
        let (inside, _) = scan(&one("euhedral-weak-memory/src/x.rs", text));
        assert!(inside.is_empty(), "{text}: {inside:?}");
    }
    let (fine, _) = scan(&one(
        "euhedral-data-structures/src/x.rs",
        "let a: PAtomicWeakU64; open_atomic_invariant!(self.inv.borrow().inner() => g => {});\n\
         open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => g => {});",
    ));
    assert!(fine.is_empty(), "{fine:?}");
}

#[test]
fn a_view_in_a_struct_enum_or_alias_is_found_and_a_view_argument_is_not() {
    for text in [
        "struct S { v: ViewSeen }",
        "struct S(Tracked<ReleaseViewSeen>);",
        "pub tracked struct S<T> where T: Copy { pub x: T, pub v: AcquireViewSeen }",
        "enum E { A(ViewSeen), B }",
        "type T = (u8, ViewSeen);",
    ] {
        let (problems, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert_eq!(problems.len(), 1, "{text}: {problems:?}");
    }
    for text in [
        "fn f(vs: Tracked<&mut ViewSeen>) {}",
        "struct S { n: u64 }\nfn f(v: ViewSeen) {}",
        "struct S;\nfn f(v: ViewSeen) {}",
    ] {
        let (problems, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert!(problems.is_empty(), "{text}: {problems:?}");
    }
}
