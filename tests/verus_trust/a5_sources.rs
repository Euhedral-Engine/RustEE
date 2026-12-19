//! A5 Sources: proven code reads no source from elsewhere, and no file takes source from a proven or trusted file.

use super::manifest::Classes;
use super::module_files::resolve;
use super::tokens::{Lines, Token, is};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, axioms_of};
use super::scan;

/// Where a file takes source from another file (`#[path = ".."]`, `include!(".."`) and the target is not a source file
/// the scan reads: the code in it would go unread.
pub(super) fn source_problems(
    file: &str,
    tokens: &[Token],
    known: &[&str],
) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    for token in tokens {
        let Some(target) = token.text.strip_prefix('"') else {
            continue;
        };
        let reads = resolve(file, target)
            .is_some_and(|p| p.ends_with(".rs") && known.contains(&p.as_str()));
        if !reads {
            found.push((
                format!("takes source from `{target}`, which the scan does not read"),
                token.line,
            ));
        }
    }
    found
}

/// A5: the macros that read a file or the environment.
pub(super) const A5_MACROS: &[&str] = &[
    "include",
    "include_str",
    "include_bytes",
    "env",
    "option_env",
];

/// A5: what in a proven file reads another file or the environment.
pub(super) fn source_read_problems(tokens: &[Token]) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let text = tokens[at].text.as_str();
        if let Some(target) = text.strip_prefix('"') {
            found.push((format!("A5: takes source from `{target}`"), tokens[at].line));
        }
        if A5_MACROS.contains(&text) && is(tokens, at + 1, "!") {
            found.push((format!("A5: `{text}!`"), tokens[at].line));
        }
    }
    found
}

/// A5 for every file of a crate with proven code: where it takes source from a proven or trusted file.
pub(super) fn proven_source_problems(path: &str, tokens: &[Token], classes: &Classes) -> Lines {
    let mut found = Vec::new();
    for token in tokens.iter().filter(|t| t.text.starts_with('"')) {
        let target = resolve(path, &token.text[1..]).unwrap_or_default();
        if classes.proven.contains(&target) || classes.trusted.contains_key(&target) {
            found.push((
                format!(
                    "A5: `{}` takes source from the proven or trusted `{target}`",
                    path
                ),
                token.line,
            ));
        }
    }
    found
}

#[test]
fn a_file_taken_in_by_path_or_include_must_be_a_source_file_the_scan_reads() {
    let member = "euhedral-data-structures/src/";
    let known = |name: &str| (format!("{member}{name}"), String::new());
    for text in [
        "#[path = \"zz_hidden.inc\"] mod zz_hidden;",
        "#[path = r#\"zz_hidden.inc\"#] mod zz_hidden;",
        "#[path = \"missing.rs\"] mod missing;",
        "#[path = \"../../euhedral-weak-memory/probes/case.rs\"] mod case;",
        "#[path = \"../../../outside.rs\"] mod outside;",
        "include!(\"zz_hidden.inc\");",
        "include!(\"missing.rs\");",
    ] {
        let mut files = vec![known("a.rs")];
        files.push((format!("{member}x.rs"), text.to_owned()));
        let (problems, _) = scan(&files);
        assert!(
            problems.iter().any(|p| p.contains("takes source from")),
            "{text}: {problems:?}"
        );
    }
    for text in [
        "#[path = \"a.rs\"] mod a;",
        "#[path = \"../src/a.rs\"] mod a;",
        "#[doc = include_str!(\"../README.md\")] mod a;",
    ] {
        let mut files = vec![known("a.rs")];
        files.push((format!("{member}x.rs"), text.to_owned()));
        let (problems, _) = scan(&files);
        assert!(problems.is_empty(), "{text}: {problems:?}");
    }
}

#[test]
fn a_proven_file_takes_no_source_from_another_file_or_the_environment() {
    let file = "euhedral-data-structures/src/a.rs";
    let plain = "euhedral-data-structures/src/b.rs";
    let check =
        |text: &str, other: &str| axioms_of("partly", &[file], &[(file, text), (plain, other)]).0;
    for bad in [
        "#[path = \"b.rs\"]\nmod c;\n",
        "include!(\"b.rs\");\n",
        "const X: &str = env!(\"X\");\n",
        "const X: Option<&str> = option_env!(\"X\");\n",
        "const X: &str = include_str!(\"b.rs\");\n",
    ] {
        let problems = check(bad, "");
        assert!(
            axioms_named(&problems).contains(&"A5"),
            "{bad}: {problems:?}"
        );
    }
    // A plain file of the crate may not take in a proven one either.
    let problems = check("", "#[path = \"a.rs\"]\nmod again;\n");
    assert_eq!(axioms_named(&problems), ["A5"], "{problems:?}");
}
