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

/// The trust inventory uses Cargo's conventional library root.
pub(super) fn library_root(member: &str, manifest: &str) -> Option<String> {
    for (table, lines) in toml_tables(manifest) {
        if table.starts_with("lib.") || table.contains('\\') {
            return None;
        }
        if table == "lib"
            && lines.iter().any(|line| {
                let key = line.split_once('=').map_or("", |(key, _)| key);
                !matches!(
                    key.trim().trim_matches(['"', '\'']),
                    "name"
                        | "crate-type"
                        | "test"
                        | "doctest"
                        | "bench"
                        | "doc"
                        | "proc-macro"
                        | "harness"
                        | "edition"
                        | "required-features"
                )
            })
        {
            return None;
        }
        if table.is_empty()
            && lines.iter().any(|line| {
                line.split_once('=')
                    .is_some_and(|(key, _)| key.trim() != "cargo-features")
            })
        {
            return None;
        }
    }
    Some(format!("{member}/src/lib.rs"))
}

/// Possible native reachability and guaranteed release Verus reachability.
pub(super) fn module_reachability(
    root: &str,
    sources: &BTreeMap<&str, (&Source, &[Token])>,
    proof: bool,
) -> Result<BTreeSet<String>, String> {
    let mut inspected = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut pending = vec![(root.to_owned(), true)];
    while let Some((path, redirected_mount)) = pending.pop() {
        let Some(&(source, _)) = sources.get(path.as_str()) else {
            continue;
        };
        if !inspected.insert((path.clone(), redirected_mount)) {
            continue;
        }
        let (parent, file) = path.rsplit_once('/').unwrap();
        let dir = if redirected_mount || file == "mod.rs" {
            parent
        } else {
            path.strip_suffix(".rs").unwrap()
        };
        let body = super::tokens::scan(&source.text, true);
        if scan_modules(&body, parent, dir, proof, sources, &mut pending)
            .map_err(|reason| format!("{path}:1: {reason}"))?
        {
            visited.insert(path);
        }
    }
    Ok(visited)
}

fn scan_modules(
    body: &[Token],
    parent: &str,
    dir: &str,
    proof: bool,
    sources: &BTreeMap<&str, (&Source, &[Token])>,
    pending: &mut Vec<(String, bool)>,
) -> Result<bool, &'static str> {
    use super::rules::close_of;

    let text = |at: usize| body.get(at).map_or("", normalized_identifier);
    let mut enabled = true;
    let mut redirected = None;
    let mut ambiguous = false;
    let mut at = 0;
    while at < body.len() {
        let inner = text(at + 1) == "!";
        let open = at + 1 + usize::from(inner);
        if text(at) == "#" && text(open) == "[" {
            let end = close_of(body, open);
            let attribute = &body[open + 1..end];
            match text(open + 1) {
                "cfg" => {
                    let condition: Vec<_> = attribute.iter().map(normalized_identifier).collect();
                    enabled &= match condition.as_slice() {
                        ["cfg", "(", "verus_keep_ghost", ")"] => proof,
                        ["cfg", "(", "not", "(", "verus_keep_ghost", ")", ")"] => !proof,
                        ["cfg", "(", "test" | "doctest", ")"] => false,
                        ["cfg", "(", "debug_assertions", ")"] => !proof,
                        ["cfg", "(", "any", "(", ")", ")"] => false,
                        ["cfg", "(", "all", "(", ")", ")"] => true,
                        _ => !proof,
                    };
                }
                "cfg_attr" => {
                    if attribute
                        .iter()
                        .any(|token| normalized_identifier(token) == "cfg")
                    {
                        enabled &= !proof;
                    }
                    ambiguous |= attribute
                        .iter()
                        .any(|token| normalized_identifier(token) == "path");
                }
                "path" => {
                    let literal = text(open + 3);
                    let relative = literal.strip_prefix('"').and_then(|s| s.strip_suffix('"'));
                    redirected = Some(relative.and_then(|path| resolve_path(parent, path)));
                }
                _ => {}
            }
            if inner && ambiguous && enabled {
                return Err("conditional module paths are unsupported by the trust check");
            }
            if inner && !enabled {
                return Ok(false);
            }
            at = end + 1;
            continue;
        }
        if body[at].text == "mod" && matches!(text(at + 2), ";" | "{") && enabled {
            if ambiguous || redirected == Some(None) {
                return Err("conditional or unsupported module path in the trust check");
            }
            let name = text(at + 1);
            if text(at + 2) == "{" {
                let child = redirected
                    .take()
                    .flatten()
                    .unwrap_or_else(|| format!("{dir}/{name}"));
                let close = close_of(body, at + 2);
                scan_modules(
                    &body[at + 3..close],
                    &child,
                    &child,
                    proof,
                    sources,
                    pending,
                )?;
            } else if let Some(Some(target)) = redirected.take() {
                pending.push((target, true));
            } else {
                let flat = format!("{dir}/{name}.rs");
                let nested = format!("{dir}/{name}/mod.rs");
                if !sources.contains_key(flat.as_str()) {
                    pending.push((nested, false));
                } else if !sources.contains_key(nested.as_str()) {
                    pending.push((flat, false));
                }
            }
        }
        if matches!(text(at), ";" | "{") {
            enabled = true;
            redirected = None;
            ambiguous = false;
        }
        at = if matches!(text(at), "(" | "[" | "{") {
            close_of(body, at) + 1
        } else {
            at + 1
        };
    }
    Ok(true)
}

/// Raw identifiers have the same names in Rust metadata and module paths.
fn normalized_identifier(token: &Token) -> &str {
    token.text.strip_prefix("r#").unwrap_or(&token.text)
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
