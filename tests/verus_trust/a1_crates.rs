//! A1 Crates: each crate's class is the manifest's, a proven crate depends only on proven or trusted crates, and the
//! Cargo manifests may tell cargo-verus only `verify = true` (its `trusted_crates` setting would leave a crate unverified).

use std::collections::BTreeMap;
use std::collections::BTreeSet;

use super::manifest::{Class, Classes, Manifest};
use super::module_files::member_of;
use super::tokens::tokens;
use super::verus_marks::holds_verus_code;
use super::workspace::{dependencies, manifests, package_name, toml_tables};

// The tests below run the whole scan.
use super::fixtures::{axioms_named, one};

/// Where a Cargo manifest gives cargo-verus a setting other than `verify = true`. cargo-verus reads its settings from the
/// `[package.metadata.verus]` and `[workspace.metadata.verus]` tables; one of them, `trusted_crates`, builds the crates
/// it names without verifying them, so any other key, a subtable or a `verus` key written inline is refused.
pub(super) fn verus_metadata_problems(path: &str, text: &str) -> Vec<String> {
    let mut problems = Vec::new();
    let mut table = String::new();
    for (n, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim();
        let flat: String = line
            .chars()
            .filter(|c| !c.is_whitespace() && *c != '"' && *c != '\'')
            .collect();
        if flat.starts_with('[') {
            table = flat.trim_matches(|c| c == '[' || c == ']').to_owned();
            if table.contains("metadata.verus.") {
                problems.push(format!("{path}:{}: cargo-verus subtable `{table}`", n + 1));
            }
            continue;
        }
        // The line as a dotted path from its table, so inline tables and dotted keys read like the table form.
        let dotted = format!("{table}.{flat}")
            .replace("={", ".")
            .replace(['{', '}'], "")
            .replace('=', ".");
        let names_verus = dotted.contains("metadata.verus") || flat.contains("trusted_crates");
        let allowed = table.ends_with("metadata.verus") && flat == "verify=true";
        if !flat.is_empty() && names_verus && !allowed {
            problems.push(format!("{path}:{}: cargo-verus setting `{line}`", n + 1));
        }
    }
    problems
}

/// The class a `[[crate]]` row may give: proven (every source file is proven), partly (the files `[[file]]` lists as
/// proven are), trusted (its code is taken as it is) or plain (no proof rests on it).
pub(super) const CRATE_CLASSES: &[&str] = &["proven", "partly", "trusted", "plain"];

/// The class a `[[file]]` row may give: proven, or trusted (pinned by its SHA-256).
pub(super) const FILE_CLASSES: &[&str] = &["proven", "trusted"];

/// A1: the classes of the manifest's `[[crate]]` and `[[file]]` rows against the crates and files, with what is wrong:
/// a member or a dependency of a proven, partly or trusted crate with no row; a crate whose dependencies are not proven
/// or trusted; a build script; a feature beyond `verus`; an unknown manifest table; a crate holding Verus code that is
/// not proven or partly; a file holding Verus code that is not proven.
pub(super) fn classify(
    manifest: &Manifest,
    files: &[(String, String)],
    manifests: &[(String, String)],
) -> (Classes, Vec<String>) {
    let mut problems = Vec::new();
    let mut crates = BTreeMap::new();
    for row in &manifest.crates {
        if !CRATE_CLASSES.contains(&row.class.as_str()) || row.reason.trim().is_empty() {
            problems.push(format!(
                "A1: [[crate]] `{}` needs a class of {CRATE_CLASSES:?} and a reason",
                row.name
            ));
        }
        if crates.insert(row.name.clone(), row.class.clone()).is_some() {
            problems.push(format!("A1: [[crate]] `{}` is listed twice", row.name));
        }
    }
    let mut names = BTreeMap::new();
    for (path, text) in manifests {
        let Some(dir) = path.strip_suffix("/Cargo.toml") else {
            continue;
        };
        let name = package_name(text).unwrap_or_default();
        names.insert(dir.to_owned(), name.clone());
        let Some(class) = crates.get(&name).cloned() else {
            problems.push(format!(
                "A1: {path}: the crate `{name}` has no [[crate]] row"
            ));
            continue;
        };
        let verified = toml_tables(text)
            .iter()
            .any(|(table, _)| table.contains("metadata.verus"));
        if verified && !matches!(class.as_str(), "proven" | "partly") {
            problems.push(format!(
                "A1: {path}: Verus verifies the {class} crate `{name}`"
            ));
        }
        if class == "plain" {
            continue;
        }
        for (table, lines) in toml_tables(text) {
            let known = matches!(
                table.as_str(),
                "" | "package" | "dependencies" | "dev-dependencies" | "features"
            ) || table.starts_with("lints.")
                || table.starts_with("package.metadata.")
                || table.starts_with("dependencies.")
                || table.starts_with("dev-dependencies.")
                || (table.starts_with("target.")
                    && (table.ends_with(".dependencies") || table.ends_with(".dev-dependencies")));
            if !known {
                problems.push(format!(
                    "A1: {path}: the table `[{table}]` is not one a {class} crate may have"
                ));
            }
            for line in &lines {
                let key = line.split('=').next().unwrap_or("").trim();
                if table == "package" && matches!(key, "build" | "links" | "proc-macro") {
                    problems.push(format!(
                        "A1: {path}: `{line}`: a {class} crate has no build script"
                    ));
                }
                if table == "features" && key != "verus" {
                    problems.push(format!("A1: {path}: the feature `{key}`: a {class} crate has no feature but `verus`"));
                }
            }
        }
        if files.iter().any(|(p, _)| *p == format!("{dir}/build.rs")) {
            problems.push(format!(
                "A1: {dir}/build.rs: a {class} crate has no build script"
            ));
        }
        for (dependency, spec) in dependencies(text) {
            let target = crates.get(&dependency).map(String::as_str);
            let fine = match (class.as_str(), target) {
                (_, None) => false,
                ("partly", Some(_)) => true,
                (_, Some(t)) => matches!(t, "proven" | "trusted"),
            };
            if !fine {
                problems.push(format!(
                    "A1: {path}: the dependency `{dependency}` of a {class} crate is {}",
                    target.map_or("not classified".to_owned(), |t| format!(
                        "{t}, not proven or trusted"
                    ))
                ));
            }
            if class != "partly" && !spec.contains("path") && !spec.contains("\"=") {
                problems.push(format!(
                    "A1: {path}: the dependency `{dependency}` is not pinned with `=`: `{spec}`"
                ));
            }
        }
    }
    let mut proven = BTreeSet::new();
    let mut trusted = BTreeMap::new();
    for row in &manifest.files {
        let class = names
            .get(member_of(&row.name))
            .and_then(|n| crates.get(n))
            .map(String::as_str);
        if !FILE_CLASSES.contains(&row.class.as_str())
            || row.reason.trim().is_empty()
            || !matches!(class, Some("partly"))
            || !files.iter().any(|(p, _)| *p == row.name)
        {
            problems.push(format!(
                "A1: [[file]] `{}` needs a class of {FILE_CLASSES:?}, a reason and to be a file of a partly crate",
                row.name
            ));
        }
        if row.class == "trusted" {
            trusted.insert(row.name.clone(), row.sha256.clone());
        } else {
            proven.insert(row.name.clone());
        }
    }
    for (path, text) in files {
        let class = names
            .get(member_of(path))
            .and_then(|n| crates.get(n))
            .map(String::as_str);
        let source = path.starts_with(&format!("{}/src/", member_of(path)));
        if class == Some("proven") && source {
            proven.insert(path.clone());
        }
        if holds_verus_code(&tokens(text)) && !proven.contains(path) {
            problems.push(format!(
                "A6: {path}: holds Verus code but is not a proven file"
            ));
        }
    }
    (
        Classes {
            crates,
            proven,
            trusted,
        },
        problems,
    )
}

#[test]
fn cargo_verus_is_told_only_to_verify() {
    let problems: Vec<String> = manifests()
        .iter()
        .flat_map(|(path, text)| verus_metadata_problems(path, text))
        .collect();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn every_way_to_give_cargo_verus_another_setting_is_refused() {
    for text in [
        "[workspace.metadata.verus]\ntrusted_crates = [\"euhedral-weak-memory\"]\n",
        "[package.metadata.verus]\nverify = true\ntrusted_crates = [\"vstd\"]\n",
        "[package.metadata.verus]\nverify = false\n",
        "[ package.metadata . \"verus\" ]\nno-vstd = true\n",
        "[package.metadata.verus.extra]\nverify = true\n",
        "[package.metadata]\nverus = { verify = true, trusted_crates = [] }\n",
        "[package]\nmetadata.verus.verify = true\n",
        "[workspace]\nmetadata = { verus = { verify = false } }\n",
    ] {
        assert!(
            !verus_metadata_problems("Cargo.toml", text).is_empty(),
            "{text}"
        );
    }
    let fine = "[package.metadata.verus]\nverify = true # checked\n[features]\nverus = [\"dep:x\"]\n\
                [package.metadata.bazel.test.verus_trust]\ndata = [\"x\"]\n";
    assert_eq!(
        verus_metadata_problems("Cargo.toml", fine),
        Vec::<String>::new()
    );
}

#[test]
fn a_crate_with_proven_code_has_only_listed_dependencies_no_build_script_and_no_feature_but_verus()
{
    let row = |name: &str, class: &str| Class {
        name: name.to_owned(),
        class: class.to_owned(),
        reason: "r".to_owned(),
        ..Class::default()
    };
    let manifest = Manifest {
        crates: vec![
            row("p", "proven"),
            row("t", "trusted"),
            row("q", "plain"),
            row("vstd", "trusted"),
        ],
        ..Manifest::default()
    };
    let check = |name: &str, toml: &str| {
        let manifests = vec![(
            format!("{name}/Cargo.toml"),
            format!("[package]\nname = \"{name}\"\n{toml}"),
        )];
        classify(&manifest, &[], &manifests).1
    };
    let fine = "[dependencies]\nvstd = \"=1\"\nt = { path = \"../t\" }\n[features]\nverus = []\n[lints.rust]\n\
                x = 1\n[package.metadata.verus]\nverify = true\n";
    assert_eq!(check("p", fine), Vec::<String>::new());
    for bad in [
        "[build-dependencies]\nx = \"1\"\n",
        "build = \"b.rs\"\n",
        "[features]\nextra = []\n",
        "[dependencies]\nq = { path = \"../q\" }\n",
        "[dependencies]\nunknown = \"=1\"\n",
        "[dependencies]\nvstd = \"1\"\n",
        "[target.'cfg(unix)'.dependencies]\nq = \"=1\"\n",
        "[patch.crates-io]\nvstd = { path = \"x\" }\n",
    ] {
        let problems = check("p", bad);
        assert_eq!(
            axioms_named(&problems).first(),
            Some(&"A1"),
            "{bad}: {problems:?}"
        );
    }
    // A trusted crate too depends only on proven and trusted ones; a plain crate is not read; Verus verifies only
    // a proven or partly crate; an unlisted crate fails.
    assert!(!check("t", "[dependencies]\nq = { path = \"../q\" }\n").is_empty());
    assert_eq!(
        check("q", "[dependencies]\nanything = \"1\"\n"),
        Vec::<String>::new()
    );
    assert!(!check("q", "[package.metadata.verus]\nverify = true\n").is_empty());
    assert!(!check("unlisted", "").is_empty());
    let manifests = vec![(
        "p/Cargo.toml".to_owned(),
        "[package]\nname = \"p\"\n".to_owned(),
    )];
    let problems = classify(&manifest, &one("p/build.rs", "fn main() {}\n"), &manifests).1;
    assert_eq!(axioms_named(&problems), ["A1"], "{problems:?}");
}
