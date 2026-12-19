//! A6 Unverified items: each item of a proven file that the verifier does not check, each `macro_rules!` body and each
//! trusted file is pinned by its SHA-256 in the manifest, so an edit shows in the manifest diff.

use super::items::{after_attributes, group, item_header, item_last, source_lines};
use super::manifest::{Class, Classes, MACRO_RULES, Manifest, UNVERIFIED};
use super::sha256::sha256;
use super::tokens::{Lines, Token, is};
use super::verus_marks::negates_verus;

// The tests below run the whole scan.
use super::axioms::axiom_scan;
use super::fixtures::{axioms_named, axioms_of, one};

/// The macros whose items Verus verifies (A6).
pub(super) const VERIFIED_MACROS: &[&str] = &["verus", "tokenized_state_machine"];

/// A6: the items of `tokens[from..to]` (a proven file, or an inline module's body) that Verus does not verify, each
/// pinned by its source lines through its header and the SHA-256 of the whole item, with the token range of each; and
/// inside what it verifies, each item marked `external` or `external_body`. Not pinned: a `use` and a `mod x;` (A2
/// checks them), a `macro_rules!` (pinned as one), a `verus!` or `tokenized_state_machine!` call and a
/// `#[verus_verify]` item, and an item only a plain build compiles (A7 fixes what it may hold).
pub(super) fn item_pins(
    text: &str,
    tokens: &[Token],
    from: usize,
    to: usize,
    verified: bool,
    pins: &mut Lines,
) {
    let mut at = from;
    while at < to {
        if matches!(tokens[at].text.as_str(), ";" | "}" | ",") {
            at += 1;
            continue;
        }
        let word = after_attributes(tokens, at);
        let attributes = &tokens[at..word];
        let names = |n: &str| attributes.iter().any(|t| t.text == n);
        let external = names("external") || names("external_body");
        let plain_only = (at..word).any(|k| {
            is(tokens, k, "#") && is(tokens, k + 2, "cfg") && negates_verus(group(tokens, k + 1))
        });
        let kind = tokens.get(word).map_or("", |t| t.text.as_str());
        let last = item_last(tokens, at, to);
        let header = item_header(tokens, at).min(last);
        let macro_call = is(tokens, word + 1, "!") || is(tokens, word + 1, "::");
        let marked = names("verus_verify") || (macro_call && VERIFIED_MACROS.contains(&kind));
        let skipped = kind == "use"
            || kind == "macro_rules"
            || (kind == "mod" && is(tokens, word + 2, ";"))
            || plain_only;
        if (external || !(verified || marked))
            && !skipped
            && !(kind == "mod" && is(tokens, header, "{") && !external)
        {
            let line = tokens[at].line;
            let body = sha256(source_lines(text, line, tokens[last].line).as_bytes());
            pins.push((
                format!(
                    "{UNVERIFIED} {} {body}",
                    source_lines(text, line, tokens[header].line)
                ),
                line,
            ));
        } else if !skipped && is(tokens, header, "{") && !(verified || marked) {
            item_pins(text, tokens, header + 1, last, false, pins);
        } else if !skipped && (verified || marked) && kind != "fn" {
            let open = if macro_call && kind == "verus" {
                word + 2
            } else {
                header
            };
            if is(tokens, open, "{") {
                item_pins(
                    text,
                    tokens,
                    open + 1,
                    open + group(tokens, open).len() - 1,
                    true,
                    pins,
                );
            }
        }
        at = last + 1;
    }
}

/// A6: the pin of each `macro_rules!` of a proven file, by its name and the SHA-256 of its source lines.
pub(super) fn macro_rules_pins(text: &str, tokens: &[Token], pins: &mut Lines) {
    for at in 0..tokens.len() {
        if is(tokens, at, "macro_rules") && is(tokens, at + 1, "!") {
            let name = tokens.get(at + 2).map_or("", |t| t.text.as_str());
            let last = group(tokens, at + 3)
                .last()
                .map_or(tokens[at].line, |t| t.line);
            let body = sha256(source_lines(text, tokens[at].line, last).as_bytes());
            pins.push((format!("{MACRO_RULES} {name} {body}"), tokens[at].line));
        }
    }
}

/// A6: each trusted file whose text no longer has its pinned SHA-256.
pub(super) fn trusted_hash_problems(classes: &Classes, files: &[(String, String)]) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, pinned) in &classes.trusted {
        let text = files
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, t)| t.replace("\r\n", "\n"))
            .unwrap_or_default();
        let actual = sha256(text.as_bytes());
        if actual != *pinned {
            problems.push(format!(
                "A6: {path}: the trusted file's hash is {actual} but the manifest pins {pinned}"
            ));
        }
    }
    problems
}

#[test]
fn each_macro_rules_of_a_proven_file_is_pinned_by_its_body_and_only_there() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = "macro_rules! m {\n    () => { 1 };\n}\n";
    let (problems, pins) = axioms_of("proven", &[], &[(file, text)]);
    assert!(problems.is_empty(), "{problems:?}");
    let body = sha256(source_lines(text, 1, 3).as_bytes());
    assert_eq!(pins, [format!("{file} macro_rules m {body}")]);
    // A changed arm changes the pin; a file that is not proven is not pinned.
    let (_, changed) = axioms_of("proven", &[], &[(file, &text.replace("{ 1 }", "{ 2 }"))]);
    assert_ne!(changed, pins);
    let (_, plain) = axioms_of("partly", &[], &[(file, text)]);
    assert!(plain.is_empty(), "{plain:?}");
}

#[test]
fn each_item_of_a_proven_file_verus_does_not_verify_is_pinned_by_its_header_and_body() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = [
        "use vstd::prelude::*;",
        "verus! {",
        "fn v() {}",
        "#[verifier::external_body]",
        "fn e() requires { true }",
        "{ check(); }",
        "}",
        "#[verus_verify]",
        "impl C {",
        "fn w() {}",
        "}",
        "impl Drop for L {",
        "    fn drop(&mut self) { self.leave_now(); }",
        "}",
        "mod inner {",
        "pub fn f() {}",
        "}",
        "tokens_of!(M { x });",
        "const N: u64 = { 1 };",
        "#[cfg(not(verus_keep_ghost))]",
        "pub type A = ();",
        "macro_rules! tokens_of { ($($t:tt)*) => {}; }",
        "",
    ]
    .join("\n");
    let lines = |first: usize, last: usize| sha256(source_lines(&text, first, last).as_bytes());
    let pins = |text: &str| -> Vec<String> {
        let (problems, pins) = axioms_of("proven", &[], &[(file, text)]);
        assert!(problems.is_empty(), "{problems:?}");
        pins.into_iter()
            .map(|p| p.trim_start_matches(&format!("{file} ")).to_owned())
            .collect()
    };
    let before = pins(&text);
    assert_eq!(
        before,
        vec![
            format!("macro_rules tokens_of {}", lines(22, 22)),
            format!(
                "unverified #[verifier::external_body] fn e() requires {{ true }} {{ check(); }} {}",
                lines(4, 6)
            ),
            format!("unverified const N: u64 = {{ 1 }}; {}", lines(19, 19)),
            format!("unverified impl Drop for L {{ {}", lines(12, 14)),
            format!("unverified pub fn f() {{}} {}", lines(16, 16)),
            format!("unverified tokens_of!(M {{ x }}); {}", lines(18, 18)),
        ]
    );
    // A changed trusted body changes its pin (a panic in an `external_body` function too), and a new item is pinned.
    for (from, to) in [
        ("self.leave_now();", "self.count.leave(1);"),
        ("check();", "check(1);"),
    ] {
        let after = pins(&text.replace(from, to));
        assert_eq!(
            before.iter().filter(|p| after.contains(p)).count(),
            5,
            "{from}: {after:?}"
        );
    }
    let after = pins(&format!("{text}pub fn sneak(c: &C) {{ c.leave(1) }}\n"));
    assert_eq!(after.len(), 7, "{after:?}");
}

#[test]
fn verus_code_is_only_in_proven_files_and_a_trusted_file_keeps_its_pinned_hash() {
    let file = "euhedral-data-structures/src/a.rs";
    let problems = axioms_of("partly", &[], &[(file, "verus! {}\n")]).0;
    assert_eq!(axioms_named(&problems), ["A6"], "{problems:?}");
    let trusted = |sha: &str| {
        let manifest = Manifest {
            crates: vec![Class {
                name: "euhedral-data-structures".to_owned(),
                class: "partly".to_owned(),
                reason: "r".to_owned(),
                ..Class::default()
            }],
            files: vec![Class {
                name: file.to_owned(),
                class: "trusted".to_owned(),
                sha256: sha.to_owned(),
                reason: "r".to_owned(),
            }],
            ..Manifest::default()
        };
        let manifests = vec![(
            "euhedral-data-structures/Cargo.toml".to_owned(),
            "[package]\nname = \"euhedral-data-structures\"\n".to_owned(),
        )];
        axiom_scan(&manifest, &one(file, "pub struct P;\r\n"), &manifests).0
    };
    assert_eq!(trusted(&sha256(b"pub struct P;\n")), Vec::<String>::new());
    assert_eq!(axioms_named(&trusted(&sha256(b"pub struct Q;\n"))), ["A6"]);
}
