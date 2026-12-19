//! Fixtures the tests share: a one-file workspace and the axiom problems the scan finds in it.

use super::axioms::axiom_scan;
use super::manifest::{Class, Manifest};

pub(super) fn one(path: &str, text: &str) -> Vec<(String, String)> {
    vec![(path.to_owned(), text.to_owned())]
}

/// The axioms over `files` of the data-structures crate as `class`, with `proven` its proven `[[file]]` rows: the
/// problems and the pins A6 asks the manifest to list, each as `<file> <pin>`.
pub(super) fn axioms_of(
    class: &str,
    proven: &[&str],
    files: &[(&str, &str)],
) -> (Vec<String>, Vec<String>) {
    let name = "euhedral-data-structures";
    let row = |name: &str, class: &str| Class {
        name: name.to_owned(),
        class: class.to_owned(),
        reason: "r".to_owned(),
        ..Class::default()
    };
    let manifest = Manifest {
        crates: vec![row(name, class), row("euhedral-hashing", "trusted")],
        files: proven.iter().map(|f| row(f, "proven")).collect(),
        ..Manifest::default()
    };
    let files: Vec<(String, String)> = files
        .iter()
        .map(|(p, t)| ((*p).to_owned(), (*t).to_owned()))
        .collect();
    let manifests = vec![(
        format!("{name}/Cargo.toml"),
        format!(
            "[package]\nname = \"{name}\"\n[dependencies]\neuhedral-hashing = {{ path = \"x\" }}\n"
        ),
    )];
    let (problems, uses) = axiom_scan(&manifest, &files, &manifests);
    (
        problems,
        uses.into_keys()
            .map(|(file, pin)| format!("{file} {pin}"))
            .collect(),
    )
}

/// The axiom (`A1: `..) each problem names, one per problem.
pub(super) fn axioms_named(problems: &[String]) -> Vec<&str> {
    problems
        .iter()
        .map(|p| {
            let at = if p.starts_with('A') {
                Some(0)
            } else {
                p.find(": A").map(|at| at + 2)
            };
            at.map_or("?", |at| &p[at..at + 2])
        })
        .collect()
}
