//! A4 One build: no name of a proven file resolves differently in the plain and the verified build, and no glob only
//! one build imports shadows a prelude name or a crate.

use std::collections::BTreeSet;

use super::items::{after_attributes, group, item_last};
use super::paths::use_bindings;
use super::tokens::{Lines, Token, is};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, axioms_of};

/// What rustc finds without an import (A4): the std prelude of edition 2024 with its macros, and the primitive types.
pub(super) const PRELUDE_NAMES: &[&str] = &[
    "Copy",
    "Send",
    "Sized",
    "Sync",
    "Unpin",
    "Drop",
    "Fn",
    "FnMut",
    "FnOnce",
    "AsyncFn",
    "AsyncFnMut",
    "AsyncFnOnce",
    "drop",
    "align_of",
    "align_of_val",
    "size_of",
    "size_of_val",
    "Clone",
    "Eq",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "AsMut",
    "AsRef",
    "From",
    "Into",
    "Default",
    "DoubleEndedIterator",
    "ExactSizeIterator",
    "Extend",
    "IntoIterator",
    "Iterator",
    "Option",
    "None",
    "Some",
    "Result",
    "Err",
    "Ok",
    "Debug",
    "Hash",
    "ToOwned",
    "Box",
    "String",
    "ToString",
    "Vec",
    "FromIterator",
    "TryFrom",
    "TryInto",
    "Future",
    "IntoFuture",
    "assert",
    "assert_eq",
    "assert_ne",
    "cfg",
    "column",
    "compile_error",
    "concat",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "env",
    "file",
    "format_args",
    "include",
    "include_bytes",
    "include_str",
    "line",
    "matches",
    "module_path",
    "option_env",
    "stringify",
    "todo",
    "try",
    "unimplemented",
    "unreachable",
    "write",
    "writeln",
    "panic",
    "cfg_select",
    "concat_bytes",
    "const_format_args",
    "log_syntax",
    "pattern_type",
    "trace_macros",
    "alloc_error_handler",
    "bench",
    "global_allocator",
    "test",
    "test_case",
    "derive",
    "derive_const",
    "cfg_accessible",
    "cfg_eval",
    "type_ascribe",
    "deref",
    "define_opaque",
    "eii",
    "unsafe_eii",
    "eii_declaration",
    "dbg",
    "eprint",
    "eprintln",
    "format",
    "is_x86_feature_detected",
    "print",
    "println",
    "thread_local",
    "vec",
    "bool",
    "char",
    "str",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "isize",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "usize",
    "f16",
    "f32",
    "f64",
    "f128",
];

/// An item only one build compiles (`#[cfg(verus_keep_ghost)]` or its `not`): whether that build is Verus's, the
/// token range from its cfg to its end, and the token after its attributes.
pub(super) type OneBuild = (bool, usize, usize, usize);

/// The items of `tokens` that only one build compiles.
pub(super) fn one_build_items(tokens: &[Token]) -> Vec<OneBuild> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let gate = if is(tokens, at, "#") && is(tokens, at + 1, "[") && is(tokens, at + 2, "cfg") {
            let predicate = group(tokens, at + 3);
            let inside = predicate
                .get(1..predicate.len().saturating_sub(1))
                .unwrap_or(&[]);
            let text = inside
                .iter()
                .map(|t| t.text.as_str())
                .collect::<Vec<_>>()
                .join(" ");
            match text.as_str() {
                "verus_keep_ghost" => Some(true),
                "not ( verus_keep_ghost )" => Some(false),
                _ => None,
            }
        } else {
            None
        };
        let Some(verus) = gate else {
            at += 1;
            continue;
        };
        let last = item_last(tokens, at, tokens.len());
        found.push((verus, at, last + 1, after_attributes(tokens, at)));
        at = last + 1;
    }
    found
}

/// A4: the names an item only one build compiles could make the two builds resolve differently in a proven file. A
/// `use` there must be a glob from `crate`, `self`, `super`, a proven crate or an inline module of the file (`roots`),
/// so that a name it shares with another glob is an ambiguity rustc refuses, and `prelude_name_problems` keeps the
/// names such a glob brings off the prelude's. A module, trait or function must be named, in the proven files of its
/// crate (`neighbours`), only inside items of that same build, so no code both builds compile reaches it.
pub(super) fn one_build_problems(
    tokens: &[Token],
    items: &[OneBuild],
    roots: &BTreeSet<String>,
    neighbours: &[(&str, &[Token], &[OneBuild])],
) -> Lines {
    let mut found = Vec::new();
    for &(verus, from, _, word) in items {
        let line = tokens[from].line;
        let build = if verus { "Verus" } else { "a plain build" };
        let Some(kind) = (word..(word + 6).min(tokens.len())).find(|k| {
            matches!(
                tokens[*k].text.as_str(),
                "use" | "mod" | "trait" | "fn" | "impl" | "const"
            )
        }) else {
            continue;
        };
        if is(tokens, kind, "use") {
            let mut bindings = Vec::new();
            use_bindings(tokens, kind + 1, &[], &mut bindings);
            for (path, bound) in bindings {
                let root = path.first().map_or("", String::as_str);
                if bound != "*" || !roots.contains(root) {
                    found.push((
                        format!("A4: `use {}` only {build} compiles, and it is not a glob from this crate, a proven crate or an inline module", path.join("::")),
                        line,
                    ));
                }
            }
            continue;
        }
        if !matches!(tokens[kind].text.as_str(), "mod" | "trait" | "fn") {
            continue;
        }
        let name = tokens.get(kind + 1).map_or("", |t| t.text.as_str());
        for (file, other, gated) in neighbours {
            for (k, token) in other.iter().enumerate() {
                let inside = gated
                    .iter()
                    .any(|&(v, f, t, _)| v == verus && (f..t).contains(&k));
                if token.text == name && !inside {
                    found.push((
                        format!("A4: `{name}`, which only {build} declares, is named at {file}:{} outside the items only that build compiles", token.line),
                        line,
                    ));
                }
            }
        }
    }
    found
}

/// A4: each name a proven or trusted file declares or imports outside an impl, trait or function body that rustc
/// would also find without an import (`PRELUDE_NAMES`) or as a crate (`crates`): a glob only one build imports would
/// shadow it there without a word.
pub(super) fn prelude_name_problems(tokens: &[Token], crates: &BTreeSet<String>) -> Lines {
    let mut found = Vec::new();
    let mut holds_items = vec![true];
    let mut header = 0;
    for at in 0..tokens.len() {
        let text = tokens[at].text.as_str();
        let items = holds_items.last().copied().unwrap_or(true);
        if matches!(text, "{" | "}" | ";") {
            if text == "{" {
                let mut k = header;
                let mut body = false;
                while k < at {
                    if is(tokens, k, "#") {
                        k += 1 + usize::from(is(tokens, k + 1, "!"));
                        k += group(tokens, k).len().max(1);
                        continue;
                    }
                    body |= matches!(tokens[k].text.as_str(), "impl" | "trait" | "fn")
                        || (is(tokens, k, "=") && !is(tokens, k + 1, ">"));
                    k += 1;
                }
                holds_items.push(items && !body);
            } else if text == "}" {
                holds_items.pop();
            }
            header = at + 1;
            continue;
        }
        if !items {
            continue;
        }
        let mut names = Vec::new();
        if matches!(
            text,
            "fn" | "struct" | "enum" | "union" | "trait" | "type" | "mod"
        ) || (text == "!" && at > 0 && is(tokens, at - 1, "macro_rules"))
        {
            names.extend(tokens.get(at + 1).map(|t| t.text.clone()));
        }
        // `const X:` and `static mut X:`, not `*const T` or `'static`.
        let named = at + 1 + usize::from(is(tokens, at + 1, "mut"));
        if matches!(text, "const" | "static") && is(tokens, named + 1, ":") {
            names.push(tokens[named].text.clone());
        }
        if text == "use" {
            let mut bindings = Vec::new();
            use_bindings(tokens, at + 1, &[], &mut bindings);
            names.extend(bindings.into_iter().map(|(_, bound)| bound));
        }
        for name in names {
            if PRELUDE_NAMES.contains(&name.as_str()) || crates.contains(&name) {
                found.push((
                    format!("A4: `{name}` is a name rustc finds without an import, which a glob only one build imports would shadow"),
                    tokens[at].line,
                ));
            }
        }
    }
    found
}

#[test]
fn a_name_only_one_build_binds_cannot_change_what_code_both_builds_compile_calls() {
    let file = "euhedral-data-structures/src/a.rs";
    let other = "euhedral-data-structures/src/b.rs";
    let check = |text: &str, beside: &str| {
        axioms_of("partly", &[file, other], &[(file, text), (other, beside)]).0
    };
    let fine = "mod m {}\nmod n {}\n#[cfg(verus_keep_ghost)]\nuse m::*;\n#[cfg(not(verus_keep_ghost))]\nuse n::*;\n\
                #[cfg(verus_keep_ghost)]\nfn ghost() {}\n#[cfg(verus_keep_ghost)]\nfn uses_ghost() { ghost() }\n\
                #[cfg(not(verus_keep_ghost))]\nmod erased {\n    pub unsafe trait Objective {}\n    \
                unsafe impl<T: ?Sized> Objective for T {}\n}\n#[cfg(not(verus_keep_ghost))]\npub use erased::*;\n\
                impl Drop for S {\n    fn drop(&mut self) {}\n}\npub const P: *const u8 = core::ptr::null();\n\
                static S: &'static str = \"\";\n";
    assert_eq!(check(fine, ""), Vec::<String>::new());
    for (bad, beside) in [
        (
            "mod m {\n    pub fn f() {}\n}\n#[cfg(verus_keep_ghost)]\nuse m::f;\n",
            "",
        ),
        ("#[cfg(not(verus_keep_ghost))]\nuse crate::b::f as g;\n", ""),
        ("#[cfg(verus_keep_ghost)]\nuse vstd::seq::*;\n", ""),
        (
            "#[cfg(verus_keep_ghost)]\nfn f() {}\nfn g() {\n    f()\n}\n",
            "",
        ),
        (
            "#[cfg(verus_keep_ghost)]\npub fn f() {}\n",
            "fn g() {\n    crate::a::f()\n}\n",
        ),
        (
            "#[cfg(not(verus_keep_ghost))]\nmod erased {}\nfn g() {\n    erased::x()\n}\n",
            "",
        ),
        (
            "#[cfg(not(verus_keep_ghost))]\nunsafe trait Objective {}\nfn f<T: Objective>() {}\n",
            "",
        ),
        ("pub struct Option;\n", ""),
        ("mod m {\n    pub fn drop() {}\n}\n", ""),
        ("pub type u64 = u8;\n", ""),
        ("pub const Some: u8 = 1;\n", ""),
        ("mod core {}\n", ""),
        ("pub use crate::b::f as Vec;\n", ""),
    ] {
        let problems = check(bad, beside);
        assert!(
            axioms_named(&problems).contains(&"A4"),
            "{bad}: {problems:?}"
        );
    }
}
