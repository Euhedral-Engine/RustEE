//! The workspace reader: every source file of every member and the root's tests (each member's `probes` folder
//! excepted), and the Cargo manifests' tables. It fails closed: a directory it cannot read is an error.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::Token;

/// One source file: its path from the workspace root, the member it belongs to and its text.
pub(super) struct Source {
    pub(super) path: String,
    pub(super) member: String,
    pub(super) text: String,
}

pub(super) fn workspace() -> PathBuf {
    std::env::current_dir().unwrap()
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

/// Modules reachable from one conventional library root in the native and release Verus builds.
pub(super) fn module_reachability(
    root: &str,
    sources: &BTreeMap<&str, (&Source, &[Token])>,
    proof: bool,
) -> BTreeSet<String> {
    use super::rules::close_of;

    let mut visited = BTreeSet::new();
    let mut pending = vec![(root.to_owned(), true)];
    while let Some((path, redirected_mount)) = pending.pop() {
        let Some(&(source, body)) = sources.get(path.as_str()) else {
            continue;
        };
        if !visited.insert(path.clone()) {
            continue;
        }
        let (parent, file) = path.rsplit_once('/').unwrap();
        let dir = if redirected_mount || matches!(file, "lib.rs" | "mod.rs") {
            parent.to_owned()
        } else {
            path.strip_suffix(".rs").unwrap().to_owned()
        };
        let lines: Vec<&str> = source.text.lines().collect();
        let text = |at: usize| body.get(at).map_or("", |token| token.text.as_str());
        let mut enabled = true;
        let mut redirected = None;
        let mut at = 0;
        while at < body.len() {
            let inner = text(at + 1) == "!";
            let open = at + 1 + usize::from(inner);
            if text(at) == "#" && text(open) == "[" {
                let end = close_of(body, open);
                if text(open + 1) == "cfg" {
                    let attribute: Vec<_> = body[open + 1..end]
                        .iter()
                        .map(|token| token.text.as_str())
                        .collect();
                    enabled &= match attribute.as_slice() {
                        ["cfg", "(", "verus_keep_ghost", ")"] => proof,
                        ["cfg", "(", "not", "(", "verus_keep_ghost", ")", ")"] => !proof,
                        _ => false,
                    };
                }
                if text(open + 1) == "cfg_attr"
                    && body[open + 1..end]
                        .iter()
                        .any(|t| matches!(t.text.as_str(), "path" | "cfg"))
                {
                    enabled = false;
                }
                if inner && !enabled {
                    visited.remove(&path);
                    break;
                }
                if text(open + 1) == "path" {
                    redirected = Some(
                        lines[body[at].line - 1]
                            .trim()
                            .strip_prefix("#[path = \"")
                            .and_then(|line| line.split_once("\"]").map(|(path, _)| path))
                            .and_then(|relative| resolve_path(parent, relative)),
                    );
                }
                at = end + 1;
                continue;
            }
            if text(at) == "mod" && text(at + 2) == ";" && enabled {
                let name = text(at + 1);
                match redirected.take() {
                    Some(Some(target)) => pending.push((target, true)),
                    Some(None) => {}
                    None => {
                        let flat = format!("{dir}/{name}.rs");
                        let nested = format!("{dir}/{name}/mod.rs");
                        if !sources.contains_key(flat.as_str()) {
                            pending.push((nested, false));
                        } else if !sources.contains_key(nested.as_str()) {
                            pending.push((flat, false));
                        }
                    }
                }
            }
            if matches!(text(at), ";" | "{") {
                enabled = true;
                redirected = None;
            }
            at = if matches!(text(at), "(" | "[" | "{") {
                close_of(body, at) + 1
            } else {
                at + 1
            };
        }
    }
    visited
}

pub(super) fn resolve_path(parent: &str, relative: &str) -> Option<String> {
    if relative.starts_with('/') || relative.contains(['\\', '"']) {
        return None;
    }
    let mut parts: Vec<_> = parent.split('/').collect();
    for part in relative.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}
