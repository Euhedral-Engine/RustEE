//! A2 Paths: each `use`, path and `mod x;` of a proven file starts at an allowed root and lands in a proven or trusted
//! file or crate.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use super::manifest::Classes;
use super::module_files::{declares_module, inline_modules, landing, module_folder, moves_modules};
use super::paths::{path_at, use_bindings, use_trees};
use super::tokens::{Lines, Token, is, is_ident_start};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, axioms_of};

/// The crates every crate names without a dependency.
pub(super) const SYSROOT: &[&str] = &["std", "core", "alloc", "proc_macro", "test"];

/// A2: the crates a path in a proven file may start at, beside the proven crates: Rust's core and Verus's crates.
pub(super) const PATH_ROOTS: &[&str] = &[
    "core",
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
];

/// A2: the paths of a proven file that do not start where proven code may: each `use` and each path from a crate root
/// starts at `crate`, `self` or `super` (and lands in a proven or trusted file), at an inline module of the file, at a
/// crate of `PATH_ROOTS` or at a proven crate; a path from another crate the file can name (Rust's, a workspace member,
/// a dependency) is refused, and so is `extern crate` and a `mod x;` whose file is not proven.
pub(super) fn path_problems(
    all: &BTreeMap<&str, Vec<Token>>,
    file: &str,
    classes: &Classes,
    extern_names: &BTreeSet<String>,
    roots: &BTreeSet<String>,
) -> Lines {
    let tokens = &all[file];
    let mut found = Vec::new();
    let lands = |at: usize, path: &[&str]| -> Option<String> {
        let target = landing(all, file, at, path)?;
        (classes.proven.contains(&target) || classes.trusted.contains_key(&target))
            .then_some(target)
    };
    let inline: BTreeSet<&str> = (1..tokens.len())
        .filter(|k| is(tokens, k - 1, "mod") && is(tokens, k + 1, "{"))
        .map(|k| tokens[k].text.as_str())
        .collect();
    let trees = use_trees(tokens);
    for &(start, _) in &trees {
        let mut bindings = Vec::new();
        use_bindings(tokens, start, &[], &mut bindings);
        for (path, _) in bindings {
            let parts: Vec<&str> = path
                .iter()
                .map(String::as_str)
                .filter(|p| *p != "*")
                .collect();
            let root = parts.first().copied().unwrap_or("");
            let fine = match root {
                "crate" | "self" | "super" => lands(start, &parts).is_some(),
                _ => {
                    roots.contains(root)
                        || (inline.contains(root) && !declares_module(tokens, root))
                }
            };
            if !fine {
                found.push((
                    format!("A2: `use {}` does not start at a proven file, an inline module or a listed crate", path.join("::")),
                    tokens[start].line,
                ));
            }
        }
    }
    for k in 0..tokens.len() {
        let line = tokens[k].line;
        if is(tokens, k, "extern") && is(tokens, k + 1, "crate") {
            found.push(("A2: `extern crate`".to_owned(), line));
        }
        if is(tokens, k, "mod") && is(tokens, k + 2, ";") {
            let folder: String = inline_modules(tokens, k)
                .iter()
                .map(|m| format!("/{m}"))
                .collect();
            let name = &tokens[k + 1].text;
            let base = format!("{}{folder}", module_folder(file));
            let proven = [format!("{base}/{name}.rs"), format!("{base}/{name}/mod.rs")]
                .iter()
                .any(|f| classes.proven.contains(f) || classes.trusted.contains_key(f));
            if !proven || moves_modules(tokens) {
                found.push((
                    format!("A2: `mod {name};` is not a proven or trusted file"),
                    line,
                ));
            }
        }
        if !is(tokens, k, "::") || trees.iter().any(|(s, e)| (*s..*e).contains(&k)) {
            continue;
        }
        let before = k
            .checked_sub(1)
            .map(|b| tokens[b].text.as_str())
            .unwrap_or("");
        let starts = k < 2 || !is(tokens, k - 2, "::") && !is(tokens, k - 2, "$");
        if !before.starts_with(is_ident_start) && before != ">" {
            let name = tokens.get(k + 1).map_or("", |t| t.text.as_str());
            if !roots.contains(name) {
                found.push((format!("A2: `::{name}` is not a listed crate"), line));
            }
        } else if starts && matches!(before, "crate" | "self" | "super") {
            let (path, _) = path_at(tokens, k - 1);
            if lands(k, &path).is_none() {
                found.push((
                    format!(
                        "A2: `{}` does not land in a proven or trusted file",
                        path.join("::")
                    ),
                    line,
                ));
            }
        } else if starts && extern_names.contains(before) && !roots.contains(before) {
            found.push((
                format!("A2: a path from `{before}`, which is not a listed crate"),
                line,
            ));
        }
    }
    found
}

#[test]
fn a_path_in_a_proven_file_starts_only_at_a_proven_file_or_a_listed_crate() {
    let lib = "euhedral-data-structures/src/lib.rs";
    let a = "euhedral-data-structures/src/a.rs";
    let b = "euhedral-data-structures/src/b.rs";
    let check = |text: &str| {
        let files = [
            (lib, "pub mod a;\npub mod b;\n"),
            (a, text),
            (b, "pub fn f() {}\n"),
        ];
        axioms_of("partly", &[a], &files).0
    };
    let fine = "use crate::a::X;\nuse super::a::{Y, Z as W};\nuse self::inner::V;\nuse vstd::prelude::*;\n\
                use core::sync::atomic::Ordering;\nmod inner {\n    pub struct V;\n}\n\
                fn g() { core::hint::spin_loop(); crate::a::g(); <u8 as vstd::view::View>::view(&1); }\n";
    assert_eq!(check(fine), Vec::<String>::new());
    for bad in [
        "use crate::b::f;\n",
        "use super::b::*;\n",
        "use std::process::exit;\n",
        "use euhedral_hashing as h;\n",
        "use euhedral_hashing::{self as h};\n",
        "use ::other::x;\n",
        "extern crate other;\n",
        "fn g() { std::process::exit(1); }\n",
        "fn g() { ::other::f(); }\n",
        "fn g() { crate::b::f(); }\n",
        "fn g() { euhedral_hashing::xxhash64(&[]); }\n",
        "mod c;\n",
        "use inner::X;\nmod inner;\n",
        "use euhedral_hashing::Clone;\n",
        "use std::assert as debug_assert;\n",
        "fn g() { use euhedral_hashing as vstd; }\n",
        "pub use ::euhedral_hashing::*;\n",
    ] {
        let problems = check(bad);
        assert_eq!(
            axioms_named(&problems).first(),
            Some(&"A2"),
            "{bad}: {problems:?}"
        );
    }
}
