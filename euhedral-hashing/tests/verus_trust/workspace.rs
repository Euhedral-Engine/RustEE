//! The workspace reader: every source file of every member and the root's tests (each member's `probes` folder
//! excepted), and the Cargo manifests' tables. It fails closed: a directory it cannot read is an error.

use std::fs;
use std::path::{Path, PathBuf};

/// One source file: its path from the workspace root, the member it belongs to and its text.
pub(super) struct Source {
    pub(super) path: String,
    pub(super) member: String,
    pub(super) text: String,
}

pub(super) fn workspace() -> PathBuf {
    // Cargo can reuse this binary from another checkout in a shared target directory.
    // Use the running package path when supplied. Bazel also supports the compiled path.
    let manifest = std::env::var_os("CARGO_MANIFEST_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    manifest.join("..")
}

/// Read source with the committed line endings so CRLF checkouts hash the same bytes.
pub(super) fn read_source(path: &Path) -> String {
    fs::read_to_string(path).unwrap().replace("\r\n", "\n")
}

/// The member names listed in the workspace manifest's `members = [...]`.
pub(super) fn members(root_manifest: &str) -> Vec<String> {
    toml_tables(root_manifest)
        .into_iter()
        .filter(|(table, _)| table == "workspace")
        .flat_map(|(_, lines)| lines)
        .filter_map(|line| {
            let (key, value) = line.split_once('=')?;
            (key.trim() == "members").then(|| value.to_owned())
        })
        .flat_map(|value| {
            value
                .trim()
                .trim_matches(|c| c == '[' || c == ']')
                .split(',')
                .map(|m| m.trim().trim_matches('"').to_owned())
                .filter(|m| !m.is_empty())
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The folder of a member that is not read: its probe cases, which Verus checks on their own (most must fail to verify).
const PROBES: &str = "probes";

/// Every `.rs` file under `dir`, whose path from the workspace root is `relative`, outside the folder `skipped`.
fn collect(
    dir: &Path,
    relative: &str,
    skipped: &str,
    found: &mut Vec<String>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot read {relative}: {e}"))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read an entry of {relative}: {e}"))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let child = format!("{relative}/{name}");
        let metadata =
            fs::metadata(entry.path()).map_err(|e| format!("cannot read {child}: {e}"))?;
        if metadata.is_dir() {
            if child != skipped {
                collect(&entry.path(), &child, skipped, found)?;
            }
        } else if name.ends_with(".rs") {
            found.push(child);
        }
    }
    Ok(())
}

/// Every source file of every member and of the root's `tests/`, sorted by path.
pub(super) fn sources(members: &[String]) -> Vec<Source> {
    let root = workspace();
    let mut out = Vec::new();
    let dirs = members.iter().cloned().chain(["tests".to_owned()]);
    for member in dirs {
        let mut files = Vec::new();
        let probes = format!("{member}/{PROBES}");
        collect(&root.join(&member), &member, &probes, &mut files).unwrap();
        for path in files {
            let text = read_source(&root.join(&path));
            out.push(Source {
                path,
                member: member.clone(),
                text,
            });
        }
    }
    out.sort_by(|a, b| a.path.cmp(&b.path));
    out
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

/// The value of `key` in a `key = value` line or an inline table, unquoted.
pub(super) fn value_of(spec: &str, key: &str) -> Option<String> {
    spec.trim()
        .trim_matches(|c| c == '{' || c == '}')
        .split(',')
        .find_map(|part| {
            let (k, v) = part.split_once('=')?;
            (k.trim() == key).then(|| v.trim().trim_matches('"').to_owned())
        })
}

/// The package name of a Cargo manifest.
pub(super) fn package_name(text: &str) -> Option<String> {
    toml_tables(text)
        .into_iter()
        .find(|(table, _)| table == "package")?
        .1
        .iter()
        .find_map(|l| value_of(l, "name"))
}
