//! The workspace reader. It fails closed: it reads every directory of every member except the probe cases, and an
//! unreadable one is an error. It also reads the Cargo manifests' names and dependencies.

use std::fs;
use std::path::Path;
use std::path::PathBuf;

// The tests below run the whole scan.
use super::fixtures::one;
use super::scan;

pub(super) fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The member names listed in the workspace manifest's `members = [...]`.
pub(super) fn members() -> Vec<String> {
    let text = fs::read_to_string(workspace().join("Cargo.toml")).unwrap();
    let start = text.find("members").expect("a members list");
    let open = start + text[start..].find('[').expect("a members list");
    let close = open + text[open..].find(']').expect("a closed members list");
    text[open + 1..close]
        .split(',')
        .map(|m| m.trim().trim_matches('"').to_owned())
        .filter(|m| !m.is_empty())
        .collect()
}

/// The directories the scan does not read, by path from the workspace root: the probe cases, which Verus must reject or
/// checks with `--no-cheating`.
/// Nothing else is skipped, whatever its name.
pub(super) const SKIPPED_DIRS: &[&str] = &[
    "euhedral-weak-memory/probes",
    "euhedral-data-structures/probes",
];

pub(super) fn is_skipped(relative: &str) -> bool {
    SKIPPED_DIRS.contains(&relative)
}

/// Every `.rs` file under `dir`, whose path from the workspace root is `relative`. A directory that cannot be read is an
/// error, so the scan never passes by missing a place.
pub(super) fn collect(dir: &Path, relative: &str, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot read {relative}: {e}"))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read an entry of {relative}: {e}"))?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        let child = format!("{relative}/{name}");
        let metadata = fs::metadata(&path).map_err(|e| format!("cannot read {child}: {e}"))?;
        if metadata.is_dir() {
            if !is_skipped(&child) {
                collect(&path, &child, found)?;
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            found.push(path);
        }
    }
    Ok(())
}

/// Every source file of every member: (path relative to the workspace, text).
pub(super) fn sources() -> Vec<(String, String)> {
    let root = workspace();
    let mut out = Vec::new();
    // The tests at the root of the workspace are read too: members include them.
    let mut members = members();
    members.push("tests".to_owned());
    for member in members {
        let mut files = Vec::new();
        collect(&root.join(&member), &member, &mut files).unwrap();
        files.sort();
        for file in files {
            let name = format!(
                "{member}/{}",
                file.strip_prefix(root.join(&member)).unwrap().display()
            );
            let name = name.replace('\\', "/");
            out.push((name, fs::read_to_string(&file).unwrap()));
        }
    }
    out
}

/// The Cargo manifests cargo-verus reads when it verifies the workspace: the workspace's and each member's. (A probe
/// suite is a workspace of its own whose cases are its only root, and cargo-verus refuses to trust a root.)
pub(super) fn manifests() -> Vec<(String, String)> {
    let root = workspace();
    let mut dirs = vec![String::new()];
    dirs.extend(members().into_iter().map(|m| format!("{m}/")));
    dirs.into_iter()
        .map(|d| {
            let path = format!("{d}Cargo.toml");
            let text = fs::read_to_string(root.join(&path)).unwrap();
            (path, text)
        })
        .collect()
}

/// A Cargo manifest's table names with the `key = value` lines of each, comments dropped and a multi-line array joined.
pub(super) fn toml_tables(text: &str) -> Vec<(String, Vec<String>)> {
    let mut tables = vec![(String::new(), Vec::new())];
    let mut open = String::new();
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if !open.is_empty() {
            open.push_str(line);
            if open.matches('[').count() <= open.matches(']').count() {
                let done = std::mem::take(&mut open);
                tables.last_mut().unwrap().1.push(done);
            }
            continue;
        }
        if line.starts_with('[') {
            let name = line
                .trim_matches(|c| c == '[' || c == ']')
                .replace([' ', '"', '\''], "");
            tables.push((name, Vec::new()));
        } else if line.matches('[').count() > line.matches(']').count() {
            open = line.to_owned();
        } else {
            tables.last_mut().unwrap().1.push(line.to_owned());
        }
    }
    tables
}

/// The package name of a Cargo manifest.
pub(super) fn package_name(text: &str) -> Option<String> {
    toml_tables(text)
        .into_iter()
        .find(|(table, _)| table == "package")?
        .1
        .iter()
        .find_map(|l| {
            let (key, value) = l.split_once('=')?;
            (key.trim() == "name").then(|| value.trim().trim_matches('"').to_owned())
        })
}

/// The dependencies a crate's library is built with, by name, with their specification: `[dependencies]` and each
/// `[target.<cfg>.dependencies]` (a dev-dependency is not in the library).
pub(super) fn dependencies(text: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (table, lines) in toml_tables(text) {
        if table == "dependencies"
            || (table.starts_with("target.") && table.ends_with(".dependencies"))
        {
            for line in lines {
                if let Some((name, spec)) = line.split_once('=') {
                    found.push((name.trim().to_owned(), spec.trim().to_owned()));
                }
            }
        } else if let Some(name) = table.strip_prefix("dependencies.") {
            found.push((name.to_owned(), lines.join(",")));
        }
    }
    found
}

#[test]
fn only_the_probe_cases_are_skipped_and_an_unreadable_directory_is_an_error() {
    assert!(is_skipped("euhedral-weak-memory/probes"));
    for dir in [
        "euhedral-data-structures/src/probes",
        "euhedral-data-structures/target",
        "euhedral-weak-memory/src/probes",
        "euhedral-weak-memory/probes2",
        "probes",
    ] {
        assert!(!is_skipped(dir), "{dir}");
    }
    let mut found = Vec::new();
    let missing = Path::new(env!("CARGO_MANIFEST_DIR")).join("no-such-directory");
    assert!(collect(&missing, "no-such-directory", &mut found).is_err());
}

#[test]
fn a_source_hidden_in_a_directory_named_probes_or_target_is_still_scanned() {
    for dir in ["probes", "target"] {
        let text = "use vstd::invariant::AtomicInvariant;\nfn f() { assume(false); admit(); }\n#[verifier::external_body] fn g() {}\n";
        let path = format!("euhedral-data-structures/src/{dir}/hidden.rs");
        let (problems, uses) = scan(&one(&path, text));
        assert!(!problems.is_empty(), "{dir}");
        assert_eq!(uses.len(), 3, "{dir}: {uses:?}");
    }
}
