//! Labelled crates depend on labelled workspace crates and pinned Verus crates.
//! Core also uses two pinned dependencies outside the proof. Root patches cannot replace them.

use std::collections::BTreeSet;

use super::workspace::{package_name, toml_tables, value_of};

/// Verus's own crates, which a crate with labelled files may depend on.
pub(super) const VERUS_CRATES: &[&str] = &[
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
];

/// Ingest shares the production crate with hardware discovery and logging.
fn core_dependency(name: &str, spec: &str) -> bool {
    matches!(
        (name, spec),
        ("log", r#""=0.4.34""#)
            | (
                "euhedral-hardware-utils",
                r#"{ path = "../euhedral-hardware-utils", version = "=0.1.0" }"#
            )
    )
}

/// The problems of the manifests: `manifests` is (member, text) for every member; `labelled` the members with a
/// labelled file.
pub(super) fn crate_problems(
    root_manifest: &str,
    manifests: &[(String, String)],
    labelled: &BTreeSet<String>,
) -> Vec<String> {
    let mut problems = Vec::new();
    let mut guarded: BTreeSet<String> = VERUS_CRATES.iter().map(|c| (*c).to_owned()).collect();
    for (member, text) in manifests {
        if !labelled.contains(member) {
            continue;
        }
        guarded.extend(package_name(text));
        for (name, spec) in dependencies(text) {
            let place = format!("{member}/Cargo.toml: `{name}`");
            if member == "euhedral-core"
                && matches!(name.as_str(), "log" | "euhedral-hardware-utils")
            {
                if !core_dependency(&name, &spec) {
                    problems.push(format!(
                        "crate dependency: {place} must retain its reviewed source and version"
                    ));
                }
                guarded.insert(name);
                continue;
            }
            if let Some(path) = value_of(&spec, "path") {
                let target = normalize(&format!("{member}/{path}"));
                if !labelled.contains(&target) {
                    problems.push(format!(
                        "crate dependency: {place} is the path crate `{target}`, which has no labelled file"
                    ));
                }
                continue;
            }
            let package = value_of(&spec, "package").unwrap_or_else(|| name.clone());
            if !VERUS_CRATES.contains(&package.as_str()) {
                problems.push(format!(
                    "crate dependency: {place} is neither a crate with labelled files nor one of Verus's own \
                     crates ({})",
                    VERUS_CRATES.join(", ")
                ));
            }
            let version = if spec.trim_start().starts_with('{') {
                value_of(&spec, "version").unwrap_or_default()
            } else {
                spec.trim().trim_matches('"').to_owned()
            };
            if !version.starts_with('=') {
                problems.push(format!(
                    "loose version: {place} must name its version exactly (`=x.y.z`), not `{}`",
                    spec.trim()
                ));
            }
        }
    }
    for (table, lines) in toml_tables(root_manifest) {
        let patch =
            table.starts_with("patch.") || table == "replace" || table.starts_with("replace.");
        if !patch {
            continue;
        }
        let mut names: Vec<String> = lines
            .iter()
            .filter_map(|l| {
                l.split_once('=')
                    .map(|(k, _)| k.trim().trim_matches('"').to_owned())
            })
            .collect();
        names.extend(table.split('.').nth(2).map(str::to_owned));
        for name in names {
            let crate_name = name.split(':').next().unwrap_or("").to_owned();
            if guarded.contains(&crate_name) {
                problems.push(format!(
                    "patch: Cargo.toml's `[{table}]` replaces `{crate_name}`, which proven code builds on"
                ));
            }
        }
    }
    problems
}

/// The dependencies the crate's library is built with: `[dependencies]` and `[dependencies.<name>]`, by name, with
/// their specification.
fn dependencies(text: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (table, lines) in toml_tables(text) {
        if table == "dependencies" {
            for line in lines {
                if let Some((name, spec)) = line.split_once('=') {
                    found.push((name.trim().to_owned(), spec.trim().to_owned()));
                }
            }
        } else if let Some(name) = table.strip_prefix("dependencies.") {
            found.push((name.to_owned(), format!("{{{}}}", lines.join(","))));
        }
    }
    found
}

/// `a/../b/./c` as `b/c`, without a trailing `/`.
fn normalize(path: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            _ => parts.push(part),
        }
    }
    parts.join("/")
}
