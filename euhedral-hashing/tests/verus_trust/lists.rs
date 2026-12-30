//! The per-crate file lists, `<crate>/verus-files.toml`: the proven files, and the trusted files with the SHA-256 of
//! each, so a change to a trusted file or to a label shows in the list's diff.

use super::labels::Label;
use super::sha256::sha256;
use super::workspace::Source;

/// The name of a crate's file list.
pub(super) const FILE_LIST: &str = "verus-files.toml";

/// Bazel uses these includes to ship the inventory. The checker reads the
/// files in the active checkout even when a different checkout built the test.
pub(super) const COMMITTED: &[(&str, &str)] = &[
    (
        "euhedral-core",
        include_str!("../../../euhedral-core/verus-files.toml"),
    ),
    (
        "euhedral-data-structures",
        include_str!("../../../euhedral-data-structures/verus-files.toml"),
    ),
    ("euhedral-hashing", include_str!("../../verus-files.toml")),
    (
        "euhedral-ingest-proofs",
        include_str!("../../../euhedral-ingest-proofs/verus-files.toml"),
    ),
    (
        "euhedral-weak-memory",
        include_str!("../../../euhedral-weak-memory/verus-files.toml"),
    ),
];

/// The list of `member`'s labelled files, from `files` (each with its label), in path order.
pub(super) fn render(member: &str, files: &[(&Source, Label)]) -> String {
    let relative = |source: &Source| source.path[member.len() + 1..].to_owned();
    let mut out = String::from(
        "# The Verus labels of this crate's files, written from the first line of each file by\n\
         # euhedral-hashing/tests/verus_trust.rs; set VERUS_FILES_UPDATE=1 when running it to rewrite this file.\n\
         # A proven file is checked by Verus; a trusted file is reviewed by hand, pinned here by its SHA-256.\n\
         proven = [\n",
    );
    for (source, _) in files.iter().filter(|(_, label)| *label == Label::Proven) {
        out.push_str(&format!("    \"{}\",\n", relative(source)));
    }
    out.push_str("]\n\n[trusted]\n");
    for (source, _) in files.iter().filter(|(_, label)| *label == Label::Trusted) {
        out.push_str(&format!(
            "\"{}\" = \"{}\"\n",
            relative(source),
            sha256(source.text.as_bytes())
        ));
    }
    out
}
