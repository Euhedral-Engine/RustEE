//! A8 against the manifest: every count found is listed with its count and every listed entry is still present, and
//! each vendored file still has its pinned hash. So a new trusted item, or an edit to a trusted specification, shows in
//! the manifest diff, which the owner sees.

use std::collections::BTreeMap;

use super::a8_trusted_base::TRUST_PATTERNS;
use super::manifest::{Entry, MACRO_RULES, OBJECTIVE_FOR, PINNED, PLAIN_ONLY, Pin, UNVERIFIED};
use super::sha256::sha256;

// The tests below run the whole scan.
use super::fixtures::one;

/// What is wrong with the pinned hashes against the files: (path, text).
pub(super) fn pin_problems(pins: &[Pin], files: &[(String, String)]) -> Vec<String> {
    let mut problems = Vec::new();
    for pin in pins {
        match files.iter().find(|(path, _)| *path == pin.file) {
            None => problems.push(format!("{}: pinned but not found", pin.file)),
            Some((_, text)) => {
                // Line endings do not count: a checkout may turn them into CRLF.
                let actual = sha256(text.replace("\r\n", "\n").as_bytes());
                if actual != pin.sha256 {
                    problems.push(format!(
                        "{}: A8: the hash is {actual} but the manifest pins {}; a vendored file changed, so a reviewer must read the change",
                        pin.file, pin.sha256
                    ));
                }
            }
        }
    }
    problems
}

/// The axiom a manifest pattern counts for: A6 pins the items Verus does not verify, A7 the items only a plain build
/// compiles, and A8 counts the trusted base.
pub(super) fn axiom_of(pattern: &str) -> &'static str {
    match pattern.split(' ').next() {
        Some(UNVERIFIED | MACRO_RULES) => "A6",
        Some(PLAIN_ONLY) => "A7",
        _ => "A8",
    }
}

/// What is wrong with the manifest against the uses found: (file, pattern) -> count.
pub(super) fn manifest_problems(
    entries: &[Entry],
    uses: &BTreeMap<(String, String), usize>,
) -> Vec<String> {
    let mut problems = Vec::new();
    let mut listed: BTreeMap<(String, String), usize> = BTreeMap::new();
    for e in entries {
        let key = (e.file.clone(), e.pattern.clone());
        let plain = [PLAIN_ONLY, OBJECTIVE_FOR]
            .iter()
            .chain(PINNED)
            .any(|kind| e.pattern.starts_with(&format!("{kind} ")));
        if !plain && !TRUST_PATTERNS.contains(&e.pattern.as_str()) {
            problems.push(format!("{}: unknown pattern `{}`", e.file, e.pattern));
        }
        for (name, value) in [
            ("items", &e.items),
            ("reason", &e.reason),
            ("test", &e.test),
        ] {
            if value.trim().is_empty() && !(plain && name != "reason") {
                problems.push(format!("{} `{}`: no {name}", e.file, e.pattern));
            }
        }
        if e.count == 0 {
            problems.push(format!("{} `{}`: a count of zero", e.file, e.pattern));
        }
        if listed.insert(key, e.count).is_some() {
            problems.push(format!("{} `{}`: listed twice", e.file, e.pattern));
        }
    }
    for ((file, pattern), count) in uses {
        let axiom = axiom_of(pattern);
        match listed.get(&(file.clone(), pattern.clone())) {
            None => problems.push(format!(
                "{file}: {axiom}: {count} use(s) of `{pattern}` are not in tests/verus-trusted.toml"
            )),
            Some(n) if n != count => {
                problems.push(format!(
                    "{file}: {axiom}: `{pattern}` is used {count} time(s) but listed {n}"
                ));
            }
            Some(_) => {}
        }
    }
    for (file, pattern) in listed.keys() {
        if !uses.contains_key(&(file.clone(), pattern.clone())) {
            let axiom = axiom_of(pattern);
            problems.push(format!(
                "{file}: {axiom}: `{pattern}` is listed but no longer used"
            ));
        }
    }
    problems
}

#[test]
fn the_manifest_check_works_in_both_directions() {
    let entry = |file: &str, pattern: &str, count: usize| Entry {
        file: file.to_owned(),
        pattern: pattern.to_owned(),
        count,
        items: "i".to_owned(),
        reason: "r".to_owned(),
        test: "t".to_owned(),
    };
    let uses: BTreeMap<(String, String), usize> = [(("a.rs".to_owned(), "assume".to_owned()), 2)]
        .into_iter()
        .collect();
    assert!(manifest_problems(&[entry("a.rs", "assume", 2)], &uses).is_empty());
    assert_eq!(manifest_problems(&[], &uses).len(), 1, "an unlisted use");
    assert_eq!(
        manifest_problems(&[entry("a.rs", "assume", 1)], &uses).len(),
        1,
        "a wrong count"
    );
    assert_eq!(
        manifest_problems(
            &[entry("a.rs", "assume", 2), entry("b.rs", "admit", 1)],
            &uses
        )
        .len(),
        1,
        "a stale entry"
    );
    let mut bare = entry("a.rs", "assume", 2);
    bare.reason.clear();
    assert_eq!(manifest_problems(&[bare], &uses).len(), 1, "no reason");
    assert_eq!(
        manifest_problems(&[entry("a.rs", "nonsense", 2)], &uses).len(),
        3,
        "unknown, unlisted and stale"
    );
}

#[test]
fn the_pinned_hash_of_a_vendored_file_is_checked() {
    assert_eq!(
        sha256(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256(&[b'a'; 1000]),
        "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
    );
    let files = one("a.rs", "abc");
    let pin = |file: &str, sha256: &str| Pin {
        file: file.to_owned(),
        sha256: sha256.to_owned(),
    };
    let good = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert!(pin_problems(&[pin("a.rs", good)], &files).is_empty());
    assert_eq!(
        pin_problems(&[pin("a.rs", "00")], &files).len(),
        1,
        "a changed file"
    );
    assert_eq!(
        pin_problems(&[pin("b.rs", good)], &files).len(),
        1,
        "a missing file"
    );
}

#[test]
fn a_pinned_file_with_windows_line_endings_has_the_same_hash() {
    let pin = Pin {
        file: "a.rs".to_owned(),
        sha256: sha256(b"a\nb\n"),
    };
    let files = one("a.rs", "a\r\nb\r\n");
    assert!(pin_problems(&[pin], &files).is_empty());
}
