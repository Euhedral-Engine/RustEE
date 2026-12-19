//! The runner of A1 to A6: it classes every crate and file by the manifest and runs each axiom's check on the crates
//! with proven code. `scan` runs A7 and the A5 check of every file's sources.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use super::a1_crates::classify;
use super::a2_paths::{PATH_ROOTS, SYSROOT, path_problems};
use super::a3_names::{name_problems, textual_macro_problems};
use super::a4_build_conditions::condition_problems;
use super::a4_one_build_names::{
    OneBuild, one_build_items, one_build_problems, prelude_name_problems,
};
use super::a5_sources::{proven_source_problems, source_read_problems};
use super::a6_items::{item_pins, macro_rules_pins, trusted_hash_problems};
use super::manifest::Manifest;
use super::module_files::member_of;
use super::tokens::{Token, is, tokens};
use super::workspace::{dependencies, package_name};

/// Every axiom over the files: the problems, each naming its axiom, and the pins A6 asks the manifest to list.
pub(super) fn axiom_scan(
    manifest: &Manifest,
    files: &[(String, String)],
    manifests: &[(String, String)],
) -> (Vec<String>, BTreeMap<(String, String), usize>) {
    let (classes, mut problems) = classify(manifest, files, manifests);
    let mut uses: BTreeMap<(String, String), usize> = BTreeMap::new();
    let all: BTreeMap<&str, Vec<Token>> =
        files.iter().map(|(p, t)| (p.as_str(), tokens(t))).collect();
    let vendored: BTreeSet<&str> = manifest.vendored.iter().map(|p| p.file.as_str()).collect();
    let names: BTreeMap<String, String> = manifests
        .iter()
        .filter_map(|(path, text)| {
            Some((
                path.strip_suffix("/Cargo.toml")?.to_owned(),
                package_name(text)?,
            ))
        })
        .collect();
    let class_of = |path: &str| {
        names
            .get(member_of(path))
            .and_then(|n| classes.crates.get(n))
            .map_or("plain", String::as_str)
    };
    let underscored = |n: &str| n.replace('-', "_");
    let mut roots: BTreeSet<String> = PATH_ROOTS.iter().map(|r| (*r).to_owned()).collect();
    roots.extend(
        classes
            .crates
            .iter()
            .filter(|(_, c)| *c == "proven")
            .map(|(n, _)| underscored(n)),
    );
    let proven_macros: BTreeSet<String> = classes
        .proven
        .iter()
        .filter_map(|p| all.get(p.as_str()))
        .flat_map(|t| {
            (2..t.len())
                .filter(|k| is(t, k - 2, "macro_rules") && is(t, k - 1, "!"))
                .map(|k| t[k].text.clone())
        })
        .collect();
    let mut glob_crates: BTreeSet<String> = ["crate", "self", "super"]
        .iter()
        .map(|r| (*r).to_owned())
        .collect();
    glob_crates.extend(
        roots
            .iter()
            .filter(|r| !PATH_ROOTS.contains(&r.as_str()))
            .cloned(),
    );
    let gated: BTreeMap<&str, Vec<OneBuild>> = classes
        .proven
        .iter()
        .filter_map(|p| all.get_key_value(p.as_str()))
        .map(|(p, t)| (*p, one_build_items(t)))
        .collect();
    for (path, text) in files {
        let class = class_of(path);
        if !matches!(class, "proven" | "partly") {
            continue;
        }
        let tokens = &all[path.as_str()];
        let proven = classes.proven.contains(path);
        let mut found = textual_macro_problems(tokens, proven, &proven_macros);
        found.extend(proven_source_problems(path, tokens, &classes));
        let manifest_text = manifests
            .iter()
            .find(|(p, _)| *p == format!("{}/Cargo.toml", member_of(path)));
        let mut extern_names: BTreeSet<String> = SYSROOT.iter().map(|s| (*s).to_owned()).collect();
        extern_names.extend(names.values().map(|n| underscored(n)));
        extern_names.extend(
            manifest_text
                .into_iter()
                .flat_map(|(_, t)| dependencies(t))
                .map(|(n, _)| underscored(&n)),
        );
        if proven {
            let mut glob_roots = glob_crates.clone();
            glob_roots.extend(
                (1..tokens.len())
                    .filter(|k| is(tokens, k - 1, "mod") && is(tokens, k + 1, "{"))
                    .map(|k| tokens[k].text.clone()),
            );
            let neighbours: Vec<(&str, &[Token], &[OneBuild])> = gated
                .iter()
                .filter(|(p, _)| member_of(p) == member_of(path))
                .map(|(p, g)| (*p, all[p].as_slice(), g.as_slice()))
                .collect();
            let items = gated.get(path.as_str()).map_or(&[][..], Vec::as_slice);
            found.extend(one_build_problems(tokens, items, &glob_roots, &neighbours));
            found.extend(path_problems(&all, path, &classes, &extern_names, &roots));
            found.extend(name_problems(tokens, &proven_macros));
            found.extend(condition_problems(tokens));
            found.extend(source_read_problems(tokens));
            if !vendored.contains(path.as_str()) {
                let mut pins = Vec::new();
                item_pins(text, tokens, 0, tokens.len(), false, &mut pins);
                macro_rules_pins(text, tokens, &mut pins);
                for (pin, _) in pins {
                    *uses.entry((path.clone(), pin)).or_default() += 1;
                }
            }
        }
        if proven || classes.trusted.contains_key(path) {
            found.extend(prelude_name_problems(tokens, &extern_names));
        }
        for (what, line) in found {
            problems.push(format!("{path}:{line}: {what}"));
        }
    }
    problems.extend(trusted_hash_problems(&classes, files));
    (problems, uses)
}
