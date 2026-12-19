//! The reader of `tests/verus-trusted.toml`: its trusted counts, pins, objective types, plain-only items, and the class
//! of every crate and of the files of a partly proven crate.

use std::collections::BTreeMap;
use std::collections::BTreeSet;

/// The pattern under which the scan counts each `Objective` impl by the type it is for, so that swapping the type of
/// an impl for another (the count per file unchanged) still fails.
pub(super) const OBJECTIVE_FOR: &str = "objective_for";

/// One entry of `tests/verus-trusted.toml`.
#[derive(Debug, Default, Clone, PartialEq)]
pub(super) struct Entry {
    pub(super) file: String,
    pub(super) pattern: String,
    pub(super) count: usize,
    pub(super) items: String,
    pub(super) reason: String,
    pub(super) test: String,
}

/// The hash pinned for a vendored file.
#[derive(Debug, Default, Clone, PartialEq)]
pub(super) struct Pin {
    pub(super) file: String,
    pub(super) sha256: String,
}

#[derive(Debug, Default)]
pub(super) struct Manifest {
    pub(super) trusted: Vec<Entry>,
    pub(super) vendored: Vec<Pin>,
    pub(super) crates: Vec<Class>,
    pub(super) files: Vec<Class>,
}

/// The text of a one-line TOML string: `"..."` (with no escapes), or the literal `'...'` or `'''...'''`, which a
/// pinned source line holding a `"` (or a `'` too) needs.
pub(super) fn unquote(value: &str) -> Option<&str> {
    ["'''", "'", "\""].iter().find_map(|q| {
        let text = value.strip_prefix(q)?.strip_suffix(q)?;
        let plain = match *q {
            "\"" => !text.contains(['"', '\\']),
            "'" => !text.contains('\''),
            _ => !text.contains("'''"),
        };
        plain.then_some(text)
    })
}

/// Reads the manifest: `[[trusted]]`, `[[plain_only]]`, `[[objective_for]]`, `[[macro_rules]]`, `[[unverified]]`,
/// `[[vendored]]`, `[[crate]]` and `[[file]]` tables of `key = "text"` and `count = N` lines, and nothing else. Each
/// of `[[plain_only]]`, `[[objective_for]]`, `[[macro_rules]]` and `[[unverified]]` (`file`, `item`, `count`,
/// `reason`) lists an item by its header (an item only a plain build compiles; the type of an `Objective` impl; an
/// item of a proven file Verus does not verify), as the entry of pattern `<table> <header>`.
pub(super) fn parse_manifest(text: &str) -> Result<Manifest, String> {
    let mut manifest = Manifest::default();
    let mut in_pin = false;
    let mut class: Option<bool> = None;
    let mut header: Option<&str> = None;
    for (number, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let table = line.strip_prefix("[[").and_then(|l| l.strip_suffix("]]"));
        if let Some(name) = table
            && (name == "trusted"
                || name == PLAIN_ONLY
                || name == OBJECTIVE_FOR
                || PINNED.contains(&name))
        {
            header = [PLAIN_ONLY, OBJECTIVE_FOR]
                .iter()
                .chain(PINNED)
                .copied()
                .find(|kind| *kind == name);
            manifest.trusted.push(Entry::default());
            (in_pin, class) = (false, None);
            continue;
        }
        if line == "[[vendored]]" {
            manifest.vendored.push(Pin::default());
            (in_pin, class) = (true, None);
            continue;
        }
        if line == "[[crate]]" || line == "[[file]]" {
            let crates = line == "[[crate]]";
            let rows = if crates {
                &mut manifest.crates
            } else {
                &mut manifest.files
            };
            rows.push(Class::default());
            (in_pin, class) = (false, Some(crates));
            continue;
        }
        let at = format!("verus-trusted.toml:{}", number + 1);
        let (key, value) = line
            .split_once('=')
            .ok_or(format!("{at}: not `key = value`"))?;
        let (key, value) = (key.trim(), value.trim());
        if let Some(crates) = class {
            let row = if crates {
                manifest.crates.last_mut()
            } else {
                manifest.files.last_mut()
            }
            .unwrap();
            let text = unquote(value).ok_or(format!("{at}: `{key}` is not a quoted string"))?;
            let field = match key {
                "name" if crates => &mut row.name,
                "file" if !crates => &mut row.name,
                "class" => &mut row.class,
                "sha256" if !crates => &mut row.sha256,
                "reason" => &mut row.reason,
                _ => return Err(format!("{at}: unknown key `{key}`")),
            };
            *field = text.to_owned();
            continue;
        }
        if in_pin {
            let pin = manifest.vendored.last_mut().unwrap();
            let text = value
                .strip_prefix('"')
                .and_then(|v| v.strip_suffix('"'))
                .ok_or(format!("{at}: `{key}` is not a quoted string"))?;
            match key {
                "file" => pin.file = text.to_owned(),
                "sha256" => pin.sha256 = text.to_owned(),
                _ => return Err(format!("{at}: unknown key `{key}`")),
            }
            continue;
        }
        let entry = manifest
            .trusted
            .last_mut()
            .ok_or(format!("{at}: a line before the first table"))?;
        if key == "count" {
            entry.count = value
                .parse()
                .map_err(|_| format!("{at}: `count` is not a number"))?;
            continue;
        }
        let text = unquote(value).ok_or(format!("{at}: `{key}` is not a quoted string"))?;
        if let Some(kind) = header
            && key == "item"
        {
            entry.pattern = format!("{kind} {text}");
            continue;
        }
        let plain = header.is_some();
        let field = match key {
            "file" => &mut entry.file,
            "pattern" if !plain => &mut entry.pattern,
            "items" if !plain => &mut entry.items,
            "reason" => &mut entry.reason,
            "test" if !plain => &mut entry.test,
            _ => return Err(format!("{at}: unknown key `{key}`")),
        };
        *field = text.to_owned();
    }
    Ok(manifest)
}

/// The pattern under which the scan counts an item that only a plain build compiles, by its header.
pub(super) const PLAIN_ONLY: &str = "plain_only";

pub(super) const MACRO_RULES: &str = "macro_rules";

pub(super) const UNVERIFIED: &str = "unverified";

/// The manifest tables of A6's pins.
pub(super) const PINNED: &[&str] = &[MACRO_RULES, UNVERIFIED];

/// One `[[crate]]` or `[[file]]` row: the crate's name or the file's path, its class, the pinned SHA-256 of a trusted
/// file, and the reason.
#[derive(Debug, Default, Clone, PartialEq)]
pub(super) struct Class {
    pub(super) name: String,
    pub(super) class: String,
    pub(super) sha256: String,
    pub(super) reason: String,
}

/// Where each file and crate stands: the crates by name with their class, the proven files, and the trusted files with
/// their pinned SHA-256.
pub(super) struct Classes {
    pub(super) crates: BTreeMap<String, String>,
    pub(super) proven: BTreeSet<String>,
    pub(super) trusted: BTreeMap<String, String>,
}

#[test]
fn the_manifest_parser_reads_its_format_and_refuses_the_rest() {
    let text = "# c\n[[trusted]]\nfile = \"a.rs\"\npattern = \"assume\"\ncount = 2\nitems = \"x\"\nreason = \"y\"\ntest = \"z\"\n";
    let manifest = parse_manifest(text).unwrap();
    assert_eq!(manifest.trusted.len(), 1);
    assert_eq!(manifest.trusted[0].count, 2);
    let pins = parse_manifest("[[vendored]]\nfile = \"a.rs\"\nsha256 = \"ab\"\n").unwrap();
    assert_eq!(
        pins.vendored,
        vec![Pin {
            file: "a.rs".to_owned(),
            sha256: "ab".to_owned()
        }]
    );
    assert!(parse_manifest("[[vendored]]\ncount = 1\n").is_err());
    assert!(parse_manifest("file = \"a\"\n").is_err());
    assert!(parse_manifest("[[trusted]]\nfile = a\n").is_err());
    assert!(parse_manifest("[[trusted]]\nbogus = \"a\"\n").is_err());
    assert!(parse_manifest("[[trusted]]\ncount = many\n").is_err());
}
