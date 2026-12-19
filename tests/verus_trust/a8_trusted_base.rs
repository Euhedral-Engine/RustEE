//! A8 Trusted base: each use of a trust-adding construct (an `external` attribute, an assumption, an axiom, a made-up
//! view or token, an `Ordering::Relaxed` in a file the verifier reads) is counted per file, and each `Objective` impl's
//! type is found.

use std::collections::BTreeSet;

use super::items::group;
use super::manifest::parse_manifest;
use super::tokens::{Token, is};

// The tests below run the whole scan.
use super::fixtures::one;
use super::manifest_counts::manifest_problems;
use super::scan;

/// Constructs that add trust, which the manifest lists by file with their count.
pub(super) const TRUST_PATTERNS: &[&str] = &[
    "external",
    "external_body",
    "external_type_specification",
    "external_fn_specification",
    "external_trait_specification",
    "exec_allows_no_decreases_clause",
    "assume",
    "assume_new",
    "admit",
    "axiom",
    "view_new",
    "objective_impl",
    "assume_specification",
    "relaxed_ordering",
    "verifier_attribute",
    "conjure_entries",
    "verus_cfg",
];

/// The `verifier` attribute names that add no trust; every other name is counted as `verifier_attribute`, so an
/// attribute the scan has not met shows in the manifest diff.
pub(super) const HARMLESS_NAMES: &[&str] = &[
    "accept_recursive_types",
    "atomic",
    "bit_vector",
    "ext_equal",
    "inline",
    "integer_ring",
    "loop_isolation",
    "nonlinear",
    "opaque",
    "rlimit",
    "spinoff_prover",
    "truncate",
    "type_invariant",
    "when_used_as_spec",
];

/// The `verifier` attribute names that are counted as `external*` uses.
pub(super) const EXTERNAL_NAMES: &[&str] = &[
    "external",
    "external_body",
    "external_type_specification",
    "external_fn_specification",
    "external_trait_specification",
    "exec_allows_no_decreases_clause",
];

/// Every use of a trust-adding construct in the tokens: (pattern, line).
/// `verus_names` are the names that reach `verus!` (see `verus_names`).
pub(super) fn trust_uses(
    tokens: &[Token],
    verus_names: &BTreeSet<String>,
) -> Vec<(&'static str, usize)> {
    let mut found = Vec::new();
    // Attribute-style verified code (`#[verus_verify]`, `#[verus_spec]`) reaches the verifier without `verus!`.
    let reads_verus = tokens.iter().any(|t| {
        verus_names.contains(&t.text) || t.text == "verus_verify" || t.text == "verus_spec"
    });
    let objective = objective_names(tokens);
    for (i, token) in tokens.iter().enumerate() {
        let line = token.line;
        let word = token.text.as_str();
        // `verifier::name` and `verifier(name)`, whichever attribute wraps them.
        if word == "verifier" && (is(tokens, i + 1, "::") || is(tokens, i + 1, "(")) {
            let name = tokens.get(i + 2).map_or("", |t| t.text.as_str());
            if let Some(pattern) = EXTERNAL_NAMES.iter().find(|p| **p == name) {
                found.push((*pattern, line));
            } else if !HARMLESS_NAMES.contains(&name) {
                found.push(("verifier_attribute", line));
            }
        }
        // `#[verus_verify(external_body)]`: the same attributes, spelled for code that Rust also compiles. It reads
        // to the matching parenthesis, so a name after an argument list is found too.
        if word == "verus_verify" && is(tokens, i + 1, "(") {
            let mut depth = 0_usize;
            for token in &tokens[i + 1..] {
                match token.text.as_str() {
                    "(" => depth += 1,
                    ")" => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    name => {
                        if let Some(pattern) = EXTERNAL_NAMES.iter().find(|p| **p == name) {
                            found.push((*pattern, line));
                        }
                    }
                }
            }
        }
        if word == "assume_specification" {
            found.push(("assume_specification", line));
        }
        // A relaxed ordering in a file the verifier reads leans on the model's ban of load buffering.
        if word == "Relaxed" && reads_verus {
            found.push(("relaxed_ordering", line));
        }
        // vstd's `assume`, `admit` and `Tracked::assume_new`, however they are written or called (`assume_(..)` is
        // the prelude's export of `assume`, and `()..admit()` a range that calls it), but not a definition of the same
        // name. They count in every file: one that names neither vstd nor `verus!` still reaches the verifier through
        // another file's macro. A method of the same name (`x.admit()`) counts where the verifier reads the file.
        let definition = i > 0 && is(tokens, i - 1, "fn");
        let range = i > 1 && is(tokens, i - 1, ".") && is(tokens, i - 2, ".");
        let method = i > 0 && is(tokens, i - 1, ".") && !range && !reads_verus;
        let pattern = match word {
            "assume" | "assume_" => Some("assume"),
            "admit" => Some("admit"),
            _ if word.starts_with("assume_new") => Some("assume_new"),
            _ => None,
        };
        if let Some(pattern) = pattern.filter(|_| !definition && !method) {
            found.push((pattern, line));
        }
        // A function that makes entry tokens from nothing, called or taken as a value (`(conjure_entries)(..)`): each
        // use hands a proof entries it never counted in.
        if word == "conjure_entries" && !definition {
            found.push(("conjure_entries", line));
        }
        // Code that only Verus or only a plain build compiles: each `verus_keep_ghost` and `feature = "verus"`, in a
        // `cfg`, `cfg_attr` or `cfg!`. What only the plain build compiles is checked by `cfg_problems`
        // and listed by its header; the count keeps a new gate from slipping in unseen.
        if matches!(
            word,
            "verus_keep_ghost" | "verus_keep_ghost_body" | "@verus"
        ) {
            found.push(("verus_cfg", line));
        }
        if word == "axiom" && is(tokens, i + 1, "fn") {
            found.push(("axiom", line));
        }
        // `ViewSeen::new()` and the qualified form `<ViewSeen>::new()`.
        let path = if is(tokens, i + 1, ">") { i + 2 } else { i + 1 };
        if matches!(word, "ViewSeen" | "ReleaseViewSeen" | "AcquireViewSeen")
            && is(tokens, path, "::")
            && is(tokens, path + 1, "new")
        {
            found.push(("view_new", line));
        }
        if is_objective_impl(tokens, i, &objective) {
            found.push(("objective_impl", line));
        }
    }
    found
}

/// `Objective` and the names a `use ... as` gives it, so a renamed impl is still counted.
pub(super) fn objective_names(tokens: &[Token]) -> BTreeSet<&str> {
    let mut names = BTreeSet::from(["Objective"]);
    for i in 0..tokens.len() {
        if is(tokens, i, "Objective")
            && is(tokens, i + 1, "as")
            && let Some(alias) = tokens.get(i + 2)
        {
            names.insert(alias.text.as_str());
        }
    }
    names
}

/// Whether token `i` is the trait of a positive `Objective` impl (`Objective for`, not `!Objective for`).
pub(super) fn is_objective_impl(tokens: &[Token], i: usize, names: &BTreeSet<&str>) -> bool {
    names.contains(tokens[i].text.as_str())
        && is(tokens, i + 1, "for")
        && !(i > 0 && is(tokens, i - 1, "!"))
}

/// The type of each `Objective` impl in a file: its tokens joined by spaces, from after `for` to `{` or `where`.
pub(super) fn objective_types(tokens: &[Token]) -> Vec<String> {
    let names = objective_names(tokens);
    (0..tokens.len())
        .filter(|&i| is_objective_impl(tokens, i, &names))
        .map(|i| {
            tokens[i + 2..]
                .iter()
                .take_while(|t| t.text != "{" && t.text != "where")
                .map(|t| t.text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect()
}

/// The names that reach `verus!` in any of the files: `verus` itself, every `macro_rules!` whose body names one of
/// them, and every `as` alias of one. A file that names one is read by the verifier, also when the macro that
/// expands to `verus!` is defined in another file.
pub(super) fn verus_names(files: &[Vec<Token>]) -> BTreeSet<String> {
    let mut names = BTreeSet::from(["verus".to_owned()]);
    loop {
        let before = names.len();
        for tokens in files {
            for i in 0..tokens.len() {
                if is(tokens, i, "macro_rules") && is(tokens, i + 1, "!") {
                    let body = group(tokens, i + 3);
                    if body.iter().any(|t| names.contains(&t.text)) {
                        names.insert(tokens[i + 2].text.clone());
                    }
                }
                if names.contains(&tokens[i].text)
                    && is(tokens, i + 1, "as")
                    && let Some(alias) = tokens.get(i + 2)
                {
                    names.insert(alias.text.clone());
                }
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

#[test]
fn each_trusted_construct_is_counted_however_the_attribute_is_spelled() {
    let text = "#[verifier::external_body]\nfn a() {}\n#[verifier(external_body)]\nfn b() {}\n#[verifier::external]\nfn c() {}\n\
                #[verifier::external_type_specification]\nstruct D;\n#[verifier::external_fn_specification]\nfn e() {}\n\
                #[verifier::external_trait_specification]\ntrait F {}\n#[verifier::exec_allows_no_decreases_clause]\nfn g() {}\n\
                fn h() { assume(true); admit(); let t = Tracked::<u8>::assume_new(); let v = ViewSeen::new(); }\n\
                axiom fn i();\nunsafe impl Objective for T {}\n";
    let (_, uses) = scan(&one("euhedral-weak-memory/src/x.rs", text));
    let count = |p: &str| {
        uses.get(&("euhedral-weak-memory/src/x.rs".to_owned(), p.to_owned()))
            .copied()
            .unwrap_or(0)
    };
    assert_eq!(count("external_body"), 2);
    for p in [
        "external",
        "external_type_specification",
        "external_fn_specification",
        "external_trait_specification",
        "exec_allows_no_decreases_clause",
        "assume",
        "admit",
        "assume_new",
        "view_new",
        "axiom",
        "objective_impl",
    ] {
        assert_eq!(count(p), 1, "{p}");
    }
    let (_, none) = scan(&one(
        "a/src/x.rs",
        "// verifier::external_body assume(x)\nlet s = \"admit()\";\n",
    ));
    assert!(none.is_empty(), "{none:?}");
}

#[test]
fn the_other_trust_spellings_are_counted() {
    let text = "pub assume_specification[ core::mem::swap::<u8> ](a: &mut u8, b: &mut u8) ensures false;\n\
                #[verus_verify(external_body)]\nfn a() {}\n#[verus_verify(external)]\nfn b() {}\n\
                verus! { fn c(o: Ordering) -> bool { o == Ordering::Relaxed } }\n";
    let (_, uses) = scan(&one("euhedral-weak-memory/src/x.rs", text));
    let count = |p: &str| {
        uses.get(&("euhedral-weak-memory/src/x.rs".to_owned(), p.to_owned()))
            .copied()
            .unwrap_or(0)
    };
    for p in [
        "assume_specification",
        "external_body",
        "external",
        "relaxed_ordering",
    ] {
        assert_eq!(count(p), 1, "{p}: {uses:?}");
    }
    let (_, plain) = scan(&one(
        "euhedral-data-structures/src/x.rs",
        "fn c() { Ordering::Relaxed; }",
    ));
    assert!(
        plain.is_empty(),
        "a relaxed ordering in code the verifier does not read is not counted: {plain:?}"
    );
}

#[test]
fn every_spelling_that_hid_a_trusted_use_is_counted() {
    let layer = "euhedral-weak-memory/src/x.rs";
    for (text, pattern) in [
        ("use vstd::prelude::*; fn a() { assume_(false); }", "assume"),
        ("use vstd::prelude::*; fn a() { (admit)(); }", "admit"),
        ("use vstd::prelude::*; fn a() { let f = admit; }", "admit"),
        (
            "use vstd::prelude::*; fn a() { assume_new::<u8>(); }",
            "assume_new",
        ),
        (
            "#[verus_verify(accept_recursive_types(T), external_body)]\nfn a() {}",
            "external_body",
        ),
        (
            "#[verus_verify(accept_recursive_types(T), external)]\nfn a() {}",
            "external",
        ),
        (
            "#[verifier::some_new_attribute]\nfn a() {}",
            "verifier_attribute",
        ),
        (
            "#[verifier(some_new_attribute)]\nfn a() {}",
            "verifier_attribute",
        ),
        (
            "use vstd::prelude::*; proof fn a() { let _ = ()..admit(); }",
            "admit",
        ),
        ("verus! { fn a(x: Foo) { x.assume(); } }", "assume"),
        (
            "use vstd::prelude::*; fn a() { let t = (conjure_entries)(i, n); }",
            "conjure_entries",
        ),
        (
            "use euhedral_weak_memory::thread_view::Objective as Obj;\nunsafe impl<T> Obj for Plain<T> {}",
            "objective_impl",
        ),
        (
            "use core::sync::atomic::Ordering;\n#[verus_verify]\nfn a() -> Ordering { Ordering::Relaxed }",
            "relaxed_ordering",
        ),
        (
            "#[verus_spec(r => ensures r == 0)]\nfn a() -> Ordering { Ordering::Relaxed }",
            "relaxed_ordering",
        ),
        (
            "use vstd::prelude::*; fn a() { let tracked v = <ViewSeen>::new(); }",
            "view_new",
        ),
    ] {
        let (_, uses) = scan(&one(layer, text));
        let n = uses.get(&(layer.to_owned(), pattern.to_owned()));
        assert_eq!(n, Some(&1), "{text}: {uses:?}");
    }
    let (_, harmless) = scan(&one(
        layer,
        "#[verifier::ext_equal]\nstruct S;\nfn admit(&self) {}\nfn conjure_entries() {}\nfn a(x: Q) { x.admit(); }",
    ));
    assert!(harmless.is_empty(), "{harmless:?}");
}

#[test]
fn a_macro_that_expands_to_verus_in_another_file_does_not_hide_a_trusted_use() {
    let member = "euhedral-data-structures/src/";
    let defines = (
        format!("{member}a.rs"),
        "macro_rules! quietly { ($($t:tt)*) => { ::vstd::prelude::verus! { $($t)* } }; }\n\
         macro_rules! twice { ($($t:tt)*) => { quietly! { $($t)* } }; }\n\
         use twice as again;\n"
            .to_owned(),
    );
    for (text, pattern) in [
        ("quietly! { proof fn a() { assume(false); } }", "assume"),
        ("quietly! { proof fn a() { admit(); } }", "admit"),
        (
            "quietly! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
        (
            "twice! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
        (
            "again! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
    ] {
        let path = format!("{member}b.rs");
        let (_, uses) = scan(&[defines.clone(), (path.clone(), text.to_owned())]);
        let n = uses.get(&(path, pattern.to_owned()));
        assert_eq!(n, Some(&1), "{text}: {uses:?}");
    }
    let path = format!("{member}b.rs");
    let plain = "fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); }";
    let (_, uses) = scan(&[defines, (path.clone(), plain.to_owned())]);
    assert!(
        !uses.contains_key(&(path, "relaxed_ordering".to_owned())),
        "{uses:?}"
    );
}

#[test]
fn every_verus_cfg_is_counted_however_it_is_spelled() {
    let text = "#[cfg(verus_keep_ghost)]\nuse a::b;\n#[cfg_attr(feature = \"verus\", allow(x))]\nfn f() {}\n\
                #[cfg(all(not(verus_keep_ghost), feature = \"other\"))]\nuse c::d;\n";
    let (_, uses) = scan(&one("euhedral-data-structures/src/x.rs", text));
    assert_eq!(
        uses.get(&(
            "euhedral-data-structures/src/x.rs".to_owned(),
            "verus_cfg".to_owned()
        )),
        Some(&3),
        "{uses:?}"
    );
}

#[test]
fn each_objective_impl_is_counted_by_the_type_it_is_for() {
    let file = "euhedral-weak-memory/src/x.rs";
    let listed = "unsafe impl<T> Objective for Plain<T> {}\nimpl !Objective for View {}\n";
    let manifest = "[[objective_for]]\nfile = \"euhedral-weak-memory/src/x.rs\"\nitem = \"Plain < T >\"\ncount = 1\n\
                    reason = \"r\"\n[[trusted]]\nfile = \"euhedral-weak-memory/src/x.rs\"\n\
                    pattern = \"objective_impl\"\ncount = 1\nitems = \"i\"\nreason = \"r\"\ntest = \"t\"\n";
    let entries = parse_manifest(manifest).unwrap().trusted;
    let (_, uses) = scan(&one(file, listed));
    assert_eq!(manifest_problems(&entries, &uses), Vec::<String>::new());
    // The same count of impls in the file, for another type: only the type tells them apart.
    let swapped = "use a::Objective as Obj;\nunsafe impl<T> Obj for Holds<T> where T: Sized {}\n\
                   impl !Objective for View {}\n";
    let (_, uses) = scan(&one(file, swapped));
    let problems = manifest_problems(&entries, &uses);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(
        problems
            .iter()
            .any(|p| p.contains("objective_for Holds < T >")),
        "{problems:?}"
    );
    assert!(
        problems
            .iter()
            .any(|p| p.contains("objective_for Plain < T >")),
        "{problems:?}"
    );
}
