//! A7 Plain-only code: what only the plain build compiles is a `use` or a stand-in (empty aliases, traits and impls),
//! and each such item is listed in the manifest.

use super::items::group;
use super::manifest::{PLAIN_ONLY, parse_manifest};
use super::tokens::{Lines, Token, is};
use super::verus_marks::{names_verus, negates_verus};

// The tests below run the whole scan.
use super::fixtures::one;
use super::manifest_counts::manifest_problems;
use super::scan;

/// Whether the tokens are only `type X = ();` aliases, empty traits and impls, and modules of them.
pub(super) fn only_stand_ins(body: &[Token]) -> bool {
    let mut k = 0;
    while k < body.len() {
        while is(body, k, "#") {
            k += 1 + group(body, k + 1).len();
        }
        if is(body, k, "pub") {
            k += 1;
            if is(body, k, "(") {
                k += group(body, k).len();
            }
        }
        if is(body, k, "type")
            && ["=", "(", ")", ";"]
                .iter()
                .enumerate()
                .all(|(d, t)| is(body, k + 2 + d, t))
        {
            k += 6;
        } else if ["trait", "impl"]
            .iter()
            .any(|w| is(body, k, w) || (is(body, k, "unsafe") && is(body, k + 1, w)))
        {
            let open = (k..body.len())
                .find(|e| matches!(body[*e].text.as_str(), "{" | ";"))
                .unwrap_or(body.len());
            if !(is(body, open, "{") && is(body, open + 1, "}")) {
                return false;
            }
            k = open + 2;
        } else if is(body, k, "mod") && is(body, k + 2, "{") {
            let inner = group(body, k + 2);
            if !only_stand_ins(&inner[1..inner.len() - 1]) {
                return false;
            }
            k += 2 + inner.len();
        } else {
            return k >= body.len();
        }
    }
    true
}

/// What a file gates on Verus so that a plain build would run code Verus never checked.
///
/// Returns the problems, which no manifest entry can allow, and the header of each item only a plain build compiles,
/// which the manifest must list by file and header (a `[[plain_only]]` table). Refused outright: `cfg!` of Verus, a
/// `cfg_attr` that applies only in a plain build, a whole file only a plain build compiles, a `fn` anywhere in an item
/// under a negated Verus cfg (a plain-only function, method or closure has no proof whatever file holds its verified
/// twin, so none is allowed rather than matching twins), a module under one that holds anything but `type X = ();`
/// aliases and empty traits and impls, an impl or a trait under one whose body is not empty, and any item but a
/// `use`, a module, an impl or a trait (a macro call too: what it writes is not in its header). So what such an item
/// holds is fixed by these rules, and its manifest pin needs no hash.
pub(super) fn cfg_problems(tokens: &[Token]) -> (Lines, Lines) {
    let mut found = Vec::new();
    let mut plain_only = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if is(tokens, at, "cfg") && is(tokens, at + 1, "!") && names_verus(group(tokens, at + 2)) {
            found.push((
                "`cfg!` of Verus: a plain build and Verus would run different code".to_owned(),
                line,
            ));
        }
        if !is(tokens, at, "#") {
            continue;
        }
        let inner = is(tokens, at + 1, "!");
        let bracket = at + 1 + usize::from(inner);
        let attribute = group(tokens, bracket);
        if !is(tokens, bracket, "[") || !negates_verus(attribute) {
            continue;
        }
        if is(attribute, 1, "cfg_attr") {
            found.push((
                "a `cfg_attr` that only a plain build applies".to_owned(),
                line,
            ));
            continue;
        }
        if !is(attribute, 1, "cfg") {
            continue;
        }
        if inner {
            found.push(("a file that only a plain build compiles".to_owned(), line));
            continue;
        }
        let mut k = bracket + attribute.len();
        while is(tokens, k, "#") {
            k += 1 + group(tokens, k + 1).len();
        }
        if is(tokens, k, "pub") {
            k += 1;
            if is(tokens, k, "(") {
                k += group(tokens, k).len();
            }
        }
        let start = k;
        while ["unsafe", "async", "extern", "default"]
            .iter()
            .any(|q| is(tokens, k, q))
        {
            k += 1;
        }
        let kind = tokens.get(k).map_or("", |t| t.text.as_str());
        let end = (k..tokens.len())
            .find(|e| matches!(tokens[*e].text.as_str(), ";" | "{"))
            .unwrap_or(tokens.len());
        let item = if is(tokens, end, "{") {
            &tokens[k..end + group(tokens, end).len()]
        } else {
            &tokens[k..end.min(tokens.len())]
        };
        let header = tokens[start..end.min(tokens.len())]
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        let refused = if item.iter().any(|t| t.text == "fn") {
            Some(format!(
                "`{header}`, which defines a function: a plain build would run code Verus never checked"
            ))
        } else if kind == "mod" && !(is(item, 2, "{") && only_stand_ins(&item[3..item.len() - 1])) {
            Some(format!(
                "`{header}`, a module that holds more than `type X = ();` aliases and empty traits and impls"
            ))
        } else if matches!(kind, "impl" | "trait")
            && !(is(tokens, end, "{") && is(tokens, end + 1, "}"))
        {
            Some(format!("`{header}`, whose body is not empty"))
        } else if !matches!(kind, "use" | "mod" | "impl" | "trait") {
            Some(format!(
                "`{header}`, which is neither a `use`, a module of aliases, an impl nor a trait"
            ))
        } else {
            None
        };
        match refused {
            Some(what) => found.push((format!("a negated Verus cfg on {what}"), line)),
            None => plain_only.push((header, line)),
        }
    }
    (found, plain_only)
}

#[test]
fn a_plain_build_runs_no_function_verus_did_not_check() {
    let file = "euhedral-data-structures/src/atomics/closable_count.rs";
    let planted = "verus! { impl L {\n#[cfg(verus_keep_ghost)]\npub fn held(&self) -> u64 { self.held_proved() }\n\
                   #[cfg(not(verus_keep_ghost))]\npub fn held(&self) -> u64 { self.held_proved() ^ 1 }\n} }\n";
    let (problems, _) = scan(&one(file, planted));
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].contains(":4: ") && problems[0].contains("defines a function"),
        "{problems:?}"
    );
    // The verified twin in another file of the crate does not matter: a plain-only function is refused alone.
    let (problems, _) = scan(&[
        (
            file.to_owned(),
            "#[cfg(not(verus_keep_ghost))]\npub(crate) fn twin() -> u64 { 1 }\n".to_owned(),
        ),
        (
            "euhedral-data-structures/src/atomics/verus/closable_count.rs".to_owned(),
            "pub(crate) fn twin() -> u64 { 0 }\n".to_owned(),
        ),
    ]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    for refused in [
        "#[cfg(not(verus_keep_ghost))]\nimpl L { fn extra(&self) {} }\n",
        "#[cfg(not(feature = \"verus\"))]\nmod plain { pub fn held() {} }\n",
        "#[cfg(not(verus_keep_ghost))]\nmod erased { pub type A = (); }\nmod other { pub type B = u8; }\n\
         #[cfg(not(verus_keep_ghost))]\nmod plain { pub type B = u8; }\n",
        "#[cfg(not(verus_keep_ghost))]\nm! { fn f() {} }\n",
        "fn held() {\n#[cfg(not(verus_keep_ghost))]\nlet x = 1;\n}\n",
        "fn held() -> bool { cfg!(not(verus_keep_ghost)) }\n",
        "#![cfg(not(verus_keep_ghost))]\nuse a::b;\n",
        "#[cfg_attr(not(verus_keep_ghost), inline(never))]\nfn held() {}\n",
        "#[cfg(not(verus_keep_ghost))]\nstatic N: u8 = 1;\n",
        "#[cfg(not(verus_keep_ghost))]\nimpl L { const N: u8 = 1; }\n",
        "#[cfg(not(verus_keep_ghost))]\nunsafe trait O { type A; }\n",
        "#[cfg(not(verus_keep_ghost))]\nverus! { pub(crate) const K: u64 = 1; }\n",
        "#[cfg(not(verus_keep_ghost))]\nm!(pub(crate));\n",
    ] {
        let (problems, _) = scan(&one(file, refused));
        assert_eq!(problems.len(), 1, "{refused}: {problems:?}");
    }
}

#[test]
fn each_item_only_a_plain_build_compiles_is_counted_by_its_header() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = "#[cfg(not(verus_keep_ghost))]\n#[allow(x)]\nmod erased {\npub(crate) mod M { pub type A = (); }\n\
                pub(crate) type K = ();\n}\n#[cfg(not(verus_keep_ghost))]\nuse erased::*;\n\
                #[cfg(not(verus_keep_ghost))]\nunsafe impl<T> O for T {}\n#[cfg(not(feature = \"verus\"))]\n\
                use erased::*;\n";
    let (problems, uses) = scan(&one(file, text));
    assert!(problems.is_empty(), "{problems:?}");
    let plain: Vec<(&str, usize)> = uses
        .iter()
        .filter(|((_, pattern), _)| pattern.starts_with(PLAIN_ONLY))
        .map(|((_, pattern), count)| (&pattern[PLAIN_ONLY.len() + 1..], *count))
        .collect();
    assert_eq!(
        plain,
        [
            ("mod erased", 1),
            ("unsafe impl < T > O for T", 1),
            ("use erased :: *", 2),
        ],
        "{uses:?}"
    );
    let manifest = "[[plain_only]]\nfile = \"euhedral-data-structures/src/x.rs\"\nitem = \"mod erased\"\ncount = 1\n\
                    reason = \"r\"\n";
    let entries = parse_manifest(manifest).unwrap().trusted;
    let problems = manifest_problems(&entries, &uses);
    assert_eq!(
        problems.iter().filter(|p| p.contains(PLAIN_ONLY)).count(),
        2,
        "each unlisted header is reported, the listed one is not: {problems:?}"
    );
}
