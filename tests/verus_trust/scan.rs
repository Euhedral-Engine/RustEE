//! The Verus proofs rest on a few trusted items, and proven code is validated at its edges and trusted inside. This
//! scan reads every source file of every workspace member as tokens (unexpanded, comments and strings dropped) and
//! fails on any break of the axioms A1 to A8 of `docs/verus/trust-checks.md`, each failure naming its axiom, and on
//! any trusted use, pin or class that `tests/verus-trusted.toml` does not list exactly. A new trusted item therefore
//! shows in the manifest diff, which the owner reviews. It fails closed: a place it cannot read is an error. It is not
//! a defence against someone who builds a name out of macro pieces; the owner's merge approval and the manifest diff
//! stop that.
//!
//! The modules are layered bottom up: the token reader, the syntax helpers, the manifest and workspace readers, one
//! module per check, and the runners (`axioms` for A1 to A6 on the crates with proven code, `scan` here for the
//! checks every file gets, A7 among them).

#[path = "a1_crates.rs"]
mod a1_crates;
#[path = "a2_paths.rs"]
mod a2_paths;
#[path = "a3_names.rs"]
mod a3_names;
#[path = "a4_build_conditions.rs"]
mod a4_build_conditions;
#[path = "a4_one_build_names.rs"]
mod a4_one_build_names;
#[path = "a5_sources.rs"]
mod a5_sources;
#[path = "a6_items.rs"]
mod a6_items;
#[path = "a7_plain_only.rs"]
mod a7_plain_only;
#[path = "a8_trusted_base.rs"]
mod a8_trusted_base;
#[path = "axioms.rs"]
mod axioms;
#[path = "fixtures.rs"]
mod fixtures;
#[path = "items.rs"]
mod items;
#[path = "manifest.rs"]
mod manifest;
#[path = "manifest_counts.rs"]
mod manifest_counts;
#[path = "module_files.rs"]
mod module_files;
#[path = "outside_weak_memory.rs"]
mod outside_weak_memory;
#[path = "paths.rs"]
mod paths;
#[path = "sha256.rs"]
mod sha256;
#[path = "tokens.rs"]
mod tokens;
#[path = "verus_marks.rs"]
mod verus_marks;
#[path = "workspace.rs"]
mod workspace;

use std::collections::BTreeMap;
use std::fs;

use self::a5_sources::source_problems;
use self::a7_plain_only::cfg_problems;
use self::a8_trusted_base::{objective_types, trust_uses, verus_names};
use self::axioms::axiom_scan;
use self::manifest::{OBJECTIVE_FOR, PLAIN_ONLY, parse_manifest};
use self::manifest_counts::{manifest_problems, pin_problems};
use self::outside_weak_memory::{LAYER, outside_problems};
use self::tokens::{Token, tokens};
use self::workspace::{manifests, sources, workspace};

/// Everything the scan finds in `files`: the problems, and the count of each trusted use per (file, pattern).
pub(super) fn scan(files: &[(String, String)]) -> (Vec<String>, BTreeMap<(String, String), usize>) {
    let mut problems = Vec::new();
    let mut uses: BTreeMap<(String, String), usize> = BTreeMap::new();
    let known: Vec<&str> = files.iter().map(|(path, _)| path.as_str()).collect();
    let all: Vec<Vec<Token>> = files.iter().map(|(_, text)| tokens(text)).collect();
    let verus = verus_names(&all);
    for ((path, _), tokens) in files.iter().zip(&all) {
        for (what, line) in source_problems(path, tokens, &known) {
            problems.push(format!("{path}:{line}: A5: {what}"));
        }
        if !path.starts_with(LAYER) {
            for (what, line) in outside_problems(tokens) {
                problems.push(format!("{path}:{line}: A8: {what}"));
            }
        }
        let (refused, plain_only) = cfg_problems(tokens);
        for (what, line) in refused {
            problems.push(format!("{path}:{line}: A7: {what}"));
        }
        for (header, _) in plain_only {
            *uses
                .entry((path.clone(), format!("{PLAIN_ONLY} {header}")))
                .or_default() += 1;
        }
        for header in objective_types(tokens) {
            *uses
                .entry((path.clone(), format!("{OBJECTIVE_FOR} {header}")))
                .or_default() += 1;
        }
        for (pattern, _) in trust_uses(tokens, &verus) {
            *uses.entry((path.clone(), pattern.to_owned())).or_default() += 1;
        }
    }
    (problems, uses)
}

#[test]
fn nothing_outside_the_layer_breaks_the_rules() {
    let files = sources();
    let manifests = manifests();
    let manifest = fs::read_to_string(workspace().join("tests/verus-trusted.toml")).unwrap();
    let manifest = parse_manifest(&manifest).unwrap();
    let (mut problems, _) = scan(&files);
    problems.extend(axiom_scan(&manifest, &files, &manifests).0);
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_manifest_lists_every_trusted_use_and_nothing_else() {
    let manifest = fs::read_to_string(workspace().join("tests/verus-trusted.toml")).unwrap();
    let manifest = parse_manifest(&manifest).unwrap();
    let files = sources();
    let (_, mut uses) = scan(&files);
    uses.extend(axiom_scan(&manifest, &files, &manifests()).1);
    let mut problems = manifest_problems(&manifest.trusted, &uses);
    problems.extend(pin_problems(&manifest.vendored, &files));
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
