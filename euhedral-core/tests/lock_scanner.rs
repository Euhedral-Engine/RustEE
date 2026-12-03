//! Workspace lock scanner. Every library source across the workspace obeys the lock policy:
//!
//! - A lock for start, stop, or rebalance state uses `LifecycleMutex` or `LifecycleRwLock`; the
//!   workspace lint (`clippy.toml`) refuses the standard lock types everywhere else.
//! - Every `allow(clippy::disallowed_types)` or `allow(clippy::disallowed_methods)` in the library
//!   sources begins its reason with `LIFECYCLE(<id>)` (a row of the audit) or, for a call,
//!   `JAVA-BACKOFF`; or it is a test-only `cfg_attr`, or a file-level allow of a file on
//!   [`EXEMPT_FILES`].
//! - No library source calls the `lock!` macro (which names no lock type, so the lint cannot see it).
//! - A type alias may not name a lock type: the lint reports the alias, not its uses, so an alias
//!   would hide the lock from every site that uses it.

// The test reads the workspace's sources.
#![allow(clippy::disallowed_methods)]

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Files whose file-level `allow` of a disallowed type is part of their design.
const EXEMPT_FILES: &[&str] = &[
    // The lifecycle locks wrap the standard types.
    "euhedral-data-structures/src/sync/lifecycle.rs",
    // The simulated device is one state behind a mutex: it stands for hardware, not for a submission path.
    "euhedral-gpu/src/fake/mod.rs",
];

/// The audit the lifecycle ids are findings of.
const AUDIT: &str = "docs/superpowers/specs/2026-10-28-lock-free-hot-path-audit.md";

const LIFECYCLE: &str = "LIFECYCLE(";
const JAVA_BACKOFF: &str = "JAVA-BACKOFF";

/// Types that make a lock, a wait, or a channel.
const LOCK_TYPES: &[&str] = &[
    "Mutex",
    "RwLock",
    "Condvar",
    "Barrier",
    "Sender",
    "SyncSender",
    "Receiver",
];

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// Whether `path` is test code, which the scanner skips.
fn is_test_code(path: &Path) -> bool {
    let name = path.file_name().and_then(|name| name.to_str());
    matches!(name, Some("tests.rs" | "testing.rs" | "tests" | "testing"))
}

fn collect(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if is_test_code(&path) {
            continue;
        }
        if path.is_dir() {
            collect(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
}

/// Whether `line` is a `cfg` attribute that holds in test builds only: `#[cfg(test)]`, or an `all(..)` with `test`.
fn is_test_only_cfg(line: &str) -> bool {
    line.trim_end() == "#[cfg(test)]" || (line.starts_with("#[cfg(all(") && line.contains("test"))
}

/// The modules a file declares for test builds only (`#[cfg(test)] mod name;`).
fn test_modules(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut modules = Vec::new();
    for (at, line) in lines.iter().enumerate() {
        if !is_test_only_cfg(line) {
            continue;
        }
        if let Some(next) = lines.get(at + 1)
            && let Some(name) = next.trim_end().strip_prefix("mod ")
            && let Some(name) = name.strip_suffix(';')
        {
            modules.push(name.to_owned());
        }
    }
    modules
}

/// `text` without its inline test modules (a test-only `cfg`, any attributes and comments, `mod name {` at the left
/// margin, and the body up to the closing brace at the left margin). The removed lines stay as blank lines, so line
/// numbers hold, and the library code after a test module is still there.
fn library_part(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut kept = String::new();
    let mut at = 0;
    while at < lines.len() {
        if is_test_only_cfg(lines[at]) {
            let module = (at + 1..lines.len())
                .find(|&next| !(lines[next].starts_with("#[") || lines[next].starts_with("//")));
            if let Some(module) = module
                && lines[module].starts_with("mod ")
                && lines[module].trim_end().ends_with('{')
            {
                let end = (module..lines.len())
                    .find(|&next| lines[next] == "}")
                    .unwrap_or(lines.len() - 1);
                kept.extend((at..=end).map(|_| '\n'));
                at = end + 1;
                continue;
            }
        }
        kept.push_str(lines[at]);
        kept.push('\n');
        at += 1;
    }
    kept
}

/// Removes a `#` comment from a manifest line, keeping any `#` inside a quoted string.
fn strip_comment(line: &str) -> &str {
    let mut quote = None;
    for (at, character) in line.char_indices() {
        match (quote, character) {
            (None, '"' | '\'') => quote = Some(character),
            (Some(open), close) if open == close => quote = None,
            (None, '#') => return &line[..at],
            _ => {}
        }
    }
    line
}

/// The entries of an array body: a comma splits entries only outside quoted strings.
fn split_entries(body: &str) -> Vec<&str> {
    let mut entries = Vec::new();
    let mut quote = None;
    let mut start = 0;
    for (at, character) in body.char_indices() {
        match (quote, character) {
            (None, '"' | '\'') => quote = Some(character),
            (Some(open), close) if open == close => quote = None,
            (None, ',') => {
                entries.push(&body[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    entries.push(&body[start..]);
    entries
}

/// The entries of the workspace manifest's `members = [...]` array, as written. Only a line that begins with the key
/// `members` starts the array (`default-members` does not); comments are dropped; an entry is a `"..."` or `'...'`
/// string. Globs are refused, not expanded: an entry with `*`, an absolute path, a `..` part, or a backslash is an
/// error, as is an entry that is not quoted. An error names the entry.
fn parse_members(manifest: &str) -> Result<Vec<String>, String> {
    let mut text = String::new();
    let mut found = false;
    for line in manifest.lines().map(strip_comment) {
        if !found {
            let rest = line
                .trim_start()
                .strip_prefix("members")
                .and_then(|rest| rest.trim_start().strip_prefix('='));
            match rest {
                Some(rest) => {
                    found = true;
                    text.push_str(rest);
                }
                None => continue,
            }
        } else {
            text.push_str(line);
        }
        text.push('\n');
        if text.contains(']') {
            break;
        }
    }
    if !found {
        return Err("the workspace manifest has no `members` array".to_owned());
    }
    let open = text
        .find('[')
        .ok_or("the `members` value is not an array")?;
    let close = text[open..]
        .find(']')
        .ok_or("the `members` array is not closed")?
        + open;
    let mut members = Vec::new();
    for entry in split_entries(&text[open + 1..close]) {
        let entry = entry.trim();
        if entry.is_empty() {
            continue;
        }
        let quoted =
            |quote: char| entry.len() >= 2 && entry.starts_with(quote) && entry.ends_with(quote);
        if !(quoted('"') || quoted('\'')) {
            return Err(format!("member entry `{entry}` is not a quoted string"));
        }
        let name = &entry[1..entry.len() - 1];
        if name.contains('*') {
            return Err(format!(
                "member `{name}` is a glob: globs are refused, list each member"
            ));
        }
        let plain = !name.is_empty()
            && !name.contains('\\')
            && Path::new(name)
                .components()
                .all(|part| matches!(part, Component::Normal(_)));
        if !plain {
            return Err(format!("member `{name}` is not a plain relative path"));
        }
        members.push(name.to_owned());
    }
    Ok(members)
}

/// The `src` directory of every workspace member under `root`. The member's `Cargo.toml` is checked by the caller.
fn member_src_dirs(root: &Path, manifest: &str) -> Result<Vec<PathBuf>, String> {
    Ok(parse_members(manifest)?
        .into_iter()
        .map(|member| root.join(member).join("src"))
        .collect())
}

/// Every library source: `<member>/src/**/*.rs` except the modules declared for test builds, as (path from the
/// workspace root, text without its inline test modules).
fn sources() -> Vec<(String, String)> {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let srcs = member_src_dirs(&workspace(), &manifest)
        .unwrap_or_else(|error| panic!("the workspace manifest: {error}"));
    let mut crates: Vec<PathBuf> = Vec::new();
    for src in srcs {
        let member = src.parent().expect("a member directory");
        assert!(
            member.join("Cargo.toml").is_file(),
            "member `{}` has no Cargo.toml",
            member.display()
        );
        // A member without a `src` directory has no library source to scan.
        if src.is_dir() {
            crates.push(src);
        }
    }
    crates.sort();
    let mut files = Vec::new();
    for src in &crates {
        collect(src, &mut files);
    }
    let texts: Vec<(PathBuf, String)> = files
        .into_iter()
        .map(|file| {
            let text = fs::read_to_string(&file).expect("a readable source file");
            (file, text)
        })
        .collect();
    // The files those declarations name: `dir/name.rs`, `dir/name/mod.rs`, `dir/<this file>/name.rs`.
    let mut test_only = BTreeSet::new();
    for (file, text) in &texts {
        let dir = file.parent().expect("a file has a directory");
        let own = file.file_stem().map(PathBuf::from).unwrap_or_default();
        for name in test_modules(text) {
            test_only.insert(dir.join(format!("{name}.rs")));
            test_only.insert(dir.join(&name).join("mod.rs"));
            test_only.insert(dir.join(&own).join(format!("{name}.rs")));
        }
    }
    texts
        .into_iter()
        .filter(|(file, _)| !test_only.contains(file))
        .map(|(file, text)| {
            let relative = file
                .strip_prefix(workspace())
                .expect("under the workspace")
                .to_string_lossy()
                .replace('\\', "/");
            (relative, library_part(&text))
        })
        .collect()
}

/// The text between the parenthesis that opens at `open` and its match.
fn balanced(text: &str, open: usize) -> &str {
    let mut depth = 0_usize;
    for (at, character) in text[open..].char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return &text[open + 1..open + at];
                }
            }
            _ => {}
        }
    }
    &text[open + 1..]
}

/// The text of `reason = "..."` in the body of an attribute.
fn reason_of(body: &str) -> Option<&str> {
    let after = &body[body.find("reason")? + "reason".len()..];
    let after = after.trim_start().strip_prefix('=')?.trim_start();
    let after = after.strip_prefix('"')?;
    Some(&after[..after.find('"')?])
}

/// What is wrong with a reason that must begin with an explanation, if anything. `methods_only` says the allow names
/// no disallowed type; `audit` is the audit's text.
fn reason_problem(reason: &str, methods_only: bool, audit: &str) -> Option<String> {
    let id_of = |rest: &str| rest.split_once(')').map(|(id, _)| id.to_owned());
    if let Some(tagged) = reason.strip_prefix(LIFECYCLE) {
        let id = id_of(tagged).unwrap_or_default();
        (!is_a_finding(audit, &id)).then(|| format!("`LIFECYCLE({id})` is no row of the audit"))
    } else if reason.starts_with(JAVA_BACKOFF) {
        (!methods_only).then(|| "`JAVA-BACKOFF` explains a call, not a type".to_owned())
    } else {
        Some(format!(
            "the reason `{reason}` begins with no LIFECYCLE or JAVA-BACKOFF tag"
        ))
    }
}

/// The problems in one library source: an `allow` of a disallowed type or call with no explanation, and a type alias
/// of a lock type.
fn problems(path: &str, text: &str, audit: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("allow(") {
        let start = from + at;
        from = start + "allow(".len();
        let body = balanced(text, start + "allow".len());
        let types = body.contains("clippy::disallowed_types");
        if !(types || body.contains("clippy::disallowed_methods")) {
            continue;
        }
        let before = text[..start].trim_end();
        let file_level = before.ends_with("#![");
        let test_only = before.ends_with("test,") && before.contains("cfg_attr(");
        let line = text[..start].matches('\n').count() + 1;
        if test_only || (file_level && EXEMPT_FILES.contains(&path)) {
            continue;
        }
        let problem = match reason_of(body) {
            None => Some("an allow of a disallowed type or call has no reason".to_owned()),
            Some(reason) => reason_problem(reason, !types, audit),
        };
        if let Some(problem) = problem {
            found.push(format!("{path}:{line}: {problem}"));
        }
    }
    for (index, line) in text.lines().enumerate() {
        let line = line.trim_start();
        let line = line
            .strip_prefix("pub(crate) ")
            .or_else(|| line.strip_prefix("pub(super) "))
            .or_else(|| line.strip_prefix("pub "))
            .unwrap_or(line);
        let Some(alias) = line.strip_prefix("type ") else {
            continue;
        };
        let Some((_, aliased)) = alias.split_once('=') else {
            continue;
        };
        let names_a_lock = aliased
            .split(|character: char| !(character.is_alphanumeric() || character == '_'))
            .any(|word| LOCK_TYPES.contains(&word));
        if names_a_lock {
            found.push(format!(
                "{path}:{}: a type alias of a lock type hides the lock from the lint",
                index + 1
            ));
        }
    }
    found
}

/// Whether `id` is a row of one of the audit's tables.
fn is_a_finding(audit: &str, id: &str) -> bool {
    !id.is_empty()
        && audit
            .lines()
            .any(|line| line.starts_with(&format!("| {id} |")))
}

fn audit() -> String {
    fs::read_to_string(workspace().join(AUDIT)).expect("the audit")
}

#[test]
fn a_member_under_tools_is_walked() {
    let manifest =
        "[workspace]\nmembers = [\"euhedral-core\", \"tools/build-tool\"]\nresolver = \"3\"\n";
    assert_eq!(
        parse_members(manifest).expect("a plain member list"),
        ["euhedral-core", "tools/build-tool"]
    );
    let srcs = member_src_dirs(Path::new("ws"), manifest).expect("a plain member list");
    assert!(
        srcs.contains(&Path::new("ws").join("tools").join("build-tool").join("src")),
        "the member walk does not reach tools/build-tool/src: {srcs:?}"
    );
}

#[test]
fn every_member_with_a_src_directory_is_scanned_in_the_real_manifest() {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let members = parse_members(&manifest).expect("a plain member list");
    let scanned: Vec<String> = sources().into_iter().map(|(path, _)| path).collect();
    for member in members {
        if !workspace().join(&member).join("src").is_dir() {
            continue;
        }
        let prefix = format!("{member}/src/");
        assert!(
            scanned.iter().any(|path| path.starts_with(&prefix)),
            "no library source under `{prefix}` is scanned"
        );
    }
}

#[test]
fn the_member_parser_reads_every_spelling_it_accepts_and_refuses_the_rest() {
    let parsed = |manifest: &str| parse_members(manifest).expect("a plain member list");
    let refused = |manifest: &str, entry: &str| {
        let error = parse_members(manifest).expect_err("a refused member list");
        assert!(
            error.contains(entry),
            "the error `{error}` does not name `{entry}`"
        );
    };
    let comment_line =
        "[workspace]\nmembers = [\n  \"a\", # first\n  # \"x\",\n  \"tools/b\",\n]\n";
    assert_eq!(parsed(comment_line), ["a", "tools/b"]);
    assert_eq!(parsed("members = ['a', 'tools/b']"), ["a", "tools/b"]);
    assert_eq!(
        parsed("members = [\"a\", # keep ] going\n \"b\"]"),
        ["a", "b"]
    );
    assert_eq!(
        parsed("default-members = [\"x\"]\nmembers = [\"a\"]"),
        ["a"]
    );
    refused("members = [\"tools/*\"]", "tools/*");
    refused("members = [\"/abs\"]", "/abs");
    refused("members = [\"../x\"]", "../x");
    assert_eq!(parsed("members = [\"a,b\"]"), ["a,b"]);
    refused("members = [unquoted_member]", "unquoted_member");
    refused("default-members = [\"x\"]", "no `members` array");
}

/// The `lock!(` call sites in `text`.
///
/// A site is `lock!` (not the tail of a longer name) followed by optional whitespace and an opening delimiter.
fn lock_sites(text: &str) -> usize {
    let mut count = 0;
    let mut rest = text;
    while let Some(at) = rest.find("lock!") {
        let before = rest[..at].chars().next_back();
        let after = rest[at + "lock!".len()..].trim_start();
        let part_of_a_name = before.is_some_and(|c| c.is_alphanumeric() || c == '_');
        if !part_of_a_name && after.starts_with(['(', '[', '{']) {
            count += 1;
        }
        rest = &rest[at + "lock!".len()..];
    }
    count
}

#[test]
fn no_library_source_calls_the_lock_macro() {
    let mut found = Vec::new();
    for (path, text) in sources() {
        let count = lock_sites(&text);
        if count > 0 {
            found.push(format!("{path}: {count} `lock!(` sites"));
        }
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn lock_sites_are_found_however_they_are_spelled() {
    assert_eq!(lock_sites("lock!(&a) lock! (&b) lock!\n[c] lock!{d}"), 4);
    assert_eq!(
        lock_sites("unlock!(a) block!(b) my_lock!(c) macro_rules! lock {"),
        0
    );
}

/// The files of the stage graph's path, which take no lock at all.
const LOCK_FREE_FILES: &[&str] = &[
    "euhedral-graph/src/stage_graph.rs",
    "euhedral-graph/src/take_all.rs",
];

/// The words of the code of `text`, without its comments.
fn code_words(text: &str) -> Vec<String> {
    text.lines()
        .map(|line| line.split("//").next().unwrap_or(""))
        .flat_map(|line| {
            line.split(|character: char| !(character.is_alphanumeric() || character == '_'))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .filter(|word| !word.is_empty())
        .collect()
}

#[test]
fn the_stage_graph_path_names_no_lock() {
    let sources = sources();
    for file in LOCK_FREE_FILES {
        let (_, text) = sources
            .iter()
            .find(|(path, _)| path == file)
            .unwrap_or_else(|| panic!("{file} is a library source"));
        let locks: Vec<String> = code_words(text)
            .into_iter()
            .filter(|word| LOCK_TYPES.contains(&word.as_str()) || word == "lock")
            .collect();
        assert!(locks.is_empty(), "{file} names a lock: {locks:?}");
    }
}

#[test]
fn code_words_skip_comments() {
    assert_eq!(code_words("let a = 1; // a Mutex"), ["let", "a", "1"]);
    assert_eq!(
        code_words("use std::sync::Mutex;"),
        ["use", "std", "sync", "Mutex"]
    );
}

#[test]
fn every_disallowed_allow_is_explained_and_no_alias_hides_a_lock() {
    let audit = audit();
    let mut found = Vec::new();
    for (path, text) in sources() {
        found.extend(problems(&path, &text, &audit));
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn the_scan_finds_what_it_looks_for() {
    let audit = "| C25 | `x` |\n| load | `y` |\n";
    let check = |path: &str, text: &str| problems(path, text, audit);

    let tagged = "#[allow(clippy::disallowed_types, reason = \"LIFECYCLE(C25)\")]\nstruct A;\n\
                  #[allow(\n    clippy::disallowed_methods,\n    reason = \"JAVA-BACKOFF\"\n)]\nfn b() {}\n\
                  #[allow(clippy::disallowed_methods, reason = \"LIFECYCLE(load): it loads\")]\nfn c() {}\n\
                  #![cfg_attr(\n    test,\n    allow(clippy::disallowed_types, reason = \"fixtures\")\n)]\n";
    assert!(check("a.rs", tagged).is_empty());

    for bad in [
        "#[allow(clippy::disallowed_types)]\nstruct A;\n",
        "#[allow(clippy::disallowed_types, reason = \"it is fine\")]\nstruct A;\n",
        // The tag must open the reason.
        "#[allow(clippy::disallowed_methods, reason = \"see LIFECYCLE(load)\")]\nfn a() {}\n",
        // An id the audit lacks.
        "#[allow(clippy::disallowed_methods, reason = \"LIFECYCLE(C99)\")]\nfn a() {}\n",
        // A back-off explains a call, not a type.
        "#[allow(clippy::disallowed_types, reason = \"JAVA-BACKOFF\")]\nstruct A;\n",
        "#[allow(clippy::disallowed_types, clippy::disallowed_methods, reason = \"JAVA-BACKOFF\")]\nfn a() {}\n",
    ] {
        assert_eq!(check("a.rs", bad).len(), 1, "{bad}");
    }

    let hot_fix = check(
        "a.rs",
        "#[allow(clippy::disallowed_types, reason = \"HOT-FIX(C4)\")]\nstruct A;\n",
    );
    assert_eq!(hot_fix.len(), 1, "{hot_fix:?}");
    assert!(
        hot_fix[0].contains("begins with no LIFECYCLE or JAVA-BACKOFF tag"),
        "{hot_fix:?}"
    );

    let file_level = "#![allow(clippy::disallowed_types, reason = \"a double\")]\n";
    assert_eq!(check("a.rs", file_level).len(), 1);
    assert!(check("euhedral-gpu/src/fake/mod.rs", file_level).is_empty());

    let alias = "type Queue = Arc<Mutex<Vec<u8>>>;\npub(crate) type Rx = Receiver<u8>;\ntype Fine = Vec<u8>;\n";
    assert_eq!(check("a.rs", alias).len(), 2);
    let other = "#[allow(clippy::needless_range_loop)]\ntype Mutexes = Vec<u8>;\n";
    assert!(check("a.rs", other).is_empty());
}

#[test]
fn library_code_after_an_inline_test_module_is_still_scanned() {
    let text = "fn a() {}\n#[cfg(test)]\n#[allow(clippy::disallowed_types)]\nmod tests {\n    use super::*;\n}\n\
                #[allow(clippy::disallowed_types)]\nstruct Late;\n";
    let kept = library_part(text);
    assert_eq!(
        kept.lines().count(),
        text.lines().count(),
        "line numbers hold"
    );
    assert!(!kept.contains("mod tests") && kept.contains("struct Late"));
    let audit = "";
    let found = problems("a.rs", &kept, audit);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("a.rs:7:"), "{found:?}");
}

#[test]
fn the_audit_names_findings_by_row() {
    let audit = "| C4 | `x` | y |\n| S6a | `z` |\n";
    assert!(is_a_finding(audit, "C4"));
    assert!(is_a_finding(audit, "S6a"));
    assert!(!is_a_finding(audit, "C5"));
    assert!(!is_a_finding(audit, "C"));
    assert!(!is_a_finding(audit, ""));
}

// The frame lifecycle ban. Only `euhedral-core` calls `execute`, `do_finally`, `do_finally_with_error` or `recycle` on
// `Frame`, `FrameBox` or `TypedFrame`. Clippy reads only the first `clippy.toml` found walking up from a crate and does
// not merge, so every file a crate resolves to must carry the ban, and `euhedral-core`'s own file must carry the lock
// rules the root has.

const CORE: &str = "euhedral-core";
const LIFECYCLE_TYPES: [&str; 3] = ["Frame", "FrameBox", "TypedFrame"];
const LIFECYCLE_METHODS: [&str; 4] = ["execute", "do_finally", "do_finally_with_error", "recycle"];
/// The step methods of `Stepper`, which only the lattice calls through `StepFrame`.
const STEPPER_METHODS: [&str; 8] = [
    "execute_step",
    "next_step",
    "abandoned",
    "failed",
    "reset",
    "park",
    "take_terminal",
    "after_recycle",
];

/// The step methods whose names no other call shares, so the text scan can refuse them too. The clippy ban covers all
/// of `STEPPER_METHODS` by type.
const SCANNED_STEP_METHODS: [&str; 2] = ["execute_step", "next_step"];

/// The twenty disallowed method paths of the frame lifecycle and the stepper's step methods.
fn lifecycle_paths() -> Vec<String> {
    STEPPER_METHODS
        .iter()
        .map(|method| format!("euhedral_core::frames::Stepper::{method}"))
        .chain(lifecycle_type_paths())
        .collect()
}

fn lifecycle_type_paths() -> impl Iterator<Item = String> {
    LIFECYCLE_TYPES.iter().flat_map(|kind| {
        LIFECYCLE_METHODS
            .iter()
            .map(move |method| format!("euhedral_core::frames::{kind}::{method}"))
    })
}

/// The entries of a `clippy.toml` as `section:path` (`methods:std::thread::park`, `types:std::sync::Mutex`), comments
/// dropped.
fn clippy_entries(toml: &str) -> BTreeSet<String> {
    let mut section = "";
    let mut entries = BTreeSet::new();
    for line in toml.lines().map(strip_comment) {
        let line = line.trim_start();
        if line.starts_with("disallowed-methods") {
            section = "methods";
        } else if line.starts_with("disallowed-types") {
            section = "types";
        } else if let Some(after) = line.split_once("path = \"")
            && let Some((path, _)) = after.1.split_once('"')
        {
            entries.insert(format!("{section}:{path}"));
        }
    }
    entries
}

/// What is wrong with the clippy files of the workspace: `members` pairs each member with the text of its own
/// `clippy.toml`, if it has one.
fn clippy_problems(root: &str, members: &[(String, Option<String>)]) -> Vec<String> {
    let mut found = Vec::new();
    let ban: BTreeSet<String> = lifecycle_paths()
        .into_iter()
        .map(|path| format!("methods:{path}"))
        .collect();
    let root_entries = clippy_entries(root);
    let carries_ban = |name: &str, entries: &BTreeSet<String>, found: &mut Vec<String>| {
        for path in ban.difference(entries) {
            let path = path.trim_start_matches("methods:");
            found.push(format!(
                "{name}/clippy.toml lacks the lifecycle ban `{path}`"
            ));
        }
    };
    carries_ban("<root>", &root_entries, &mut found);
    for (member, own) in members {
        match (member == CORE, own) {
            (true, None) => found.push(format!(
                "{CORE} has no clippy.toml: it would resolve to the root file and its own lattice would meet the ban"
            )),
            (true, Some(text)) => {
                let entries = clippy_entries(text);
                for path in entries.intersection(&ban) {
                    found.push(format!("{CORE}/clippy.toml carries the lifecycle ban `{path}`"));
                }
                for path in root_entries.difference(&ban).filter(|p| !entries.contains(*p)) {
                    found.push(format!("{CORE}/clippy.toml lacks the root entry `{path}`"));
                }
            }
            // A member without a file resolves to the root, which was checked above.
            (false, None) => {}
            (false, Some(text)) => carries_ban(member, &clippy_entries(text), &mut found),
        }
    }
    found
}

/// Every `.rs` file under `dir`, test directories included.
fn collect_all(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_all(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
}

/// The code of `text` without `//` comments.
fn without_comments(text: &str) -> String {
    text.lines()
        .map(|line| line.split("//").next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The calls of `recycle` that return an item to a pool rather than finish a frame, each as (repo-relative file, exact
/// call text, times it occurs there). No name decides this: a type can be renamed, aliased or shadowed by a generic
/// parameter, so only these spellings in these files pass, and `listed_calls_occur_as_often_as_listed` fails when one
/// moves or goes, so the list cannot go stale. Clippy's ban, which names the frame types, covers every call on a frame.
const ALLOWED_RECYCLES: [(&str, &str, usize); 6] = [
    (
        "euhedral-graph/src/stage_graph.rs",
        "SharedPool::recycle(&self.runs, run)",
        1,
    ),
    (
        "euhedral-graph/src/stage_graph.rs",
        "PoolRecycler::recycle(&self.home, self.clone())",
        1,
    ),
    (
        "euhedral-graph/src/sequencer.rs",
        "PoolRecycler::recycle(&tickets, ticket.clone())",
        1,
    ),
    (
        "euhedral-net/src/piece.rs",
        "BufferPool::recycle(&mut pool, buf)",
        2,
    ),
    (
        "euhedral-net/src/piece.rs",
        "BufferPool::recycle(&mut pool, BytesMut::with_capacity(64))",
        2,
    ),
    (
        "euhedral-net/src/piece.rs",
        "BufferPool::recycle(&mut pool, BytesMut::with_capacity(16))",
        1,
    ),
];

/// Where `call` stands in `code` with no identifier or path character before it (`MySharedPool::recycle(` and
/// `x::SharedPool::recycle(` are not the listed call).
fn listed_at(code: &str, call: &str) -> Vec<usize> {
    code.match_indices(call)
        .filter(|(at, _)| {
            !code[..*at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == ':' || c == '#')
        })
        .map(|(at, _)| at)
        .collect()
}

/// `code` of the file `path` without the calls `ALLOWED_RECYCLES` lists for it, as many of each as listed.
fn without_allowed_recycles(path: &str, code: &str) -> String {
    let mut spans: Vec<(usize, usize)> = Vec::new();
    for (file, call, count) in ALLOWED_RECYCLES {
        if file == path {
            spans.extend(
                listed_at(code, call)
                    .into_iter()
                    .take(count)
                    .map(|at| (at, at + call.len())),
            );
        }
    }
    spans.sort_unstable();
    let mut kept = String::new();
    let mut from = 0;
    for (start, end) in spans {
        if start >= from {
            kept.push_str(&code[from..start]);
            from = end;
        }
    }
    kept.push_str(&code[from..]);
    kept
}

/// The lifecycle method `code` of the file `path` calls (`.name(` or `::name(`), if any. An executor's own
/// `AbstractExecutor::execute(` runs a frame under a lattice executor, which the ban allows, and a pool's `recycle` is
/// one of `ALLOWED_RECYCLES`, so neither is a call of a frame's method.
fn calls_lifecycle(path: &str, code: &str) -> Option<&'static str> {
    let code = without_allowed_recycles(path, &code.replace("AbstractExecutor::execute(", ""));
    LIFECYCLE_METHODS
        .iter()
        .chain(&SCANNED_STEP_METHODS)
        .copied()
        .find(|method| {
            [".", "::"].iter().any(|prefix| {
                code.contains(&format!("{prefix}{method}("))
                    || code.contains(&format!("{prefix}{method}::<"))
            })
        })
}

/// The clippy files of the workspace by owner (`""` is the root), embedded so that the Bazel build, which derives a
/// test's data from such paths, ships them. Another file on disk must be named here.
const CLIPPY_FILES: [(&str, &str); 5] = [
    ("", include_str!("../../clippy.toml")),
    (CORE, include_str!("../clippy.toml")),
    (
        "euhedral-gpu",
        include_str!("../../euhedral-gpu/clippy.toml"),
    ),
    (
        "euhedral-graph",
        include_str!("../../euhedral-graph/clippy.toml"),
    ),
    ("euhedral-io", include_str!("../../euhedral-io/clippy.toml")),
];

#[test]
fn the_frame_lifecycle_ban_is_in_every_clippy_file_but_cores() {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let embedded = |owner: &str| {
        CLIPPY_FILES
            .iter()
            .find(|(name, _)| *name == owner)
            .map(|(_, text)| (*text).to_owned())
    };
    let mut unnamed = Vec::new();
    let members: Vec<(String, Option<String>)> = parse_members(&manifest)
        .expect("a plain member list")
        .into_iter()
        .map(|member| {
            let own = embedded(&member);
            let on_disk = workspace().join(&member).join("clippy.toml").is_file();
            if own.is_some() != on_disk {
                unnamed.push(format!(
                    "{member}/clippy.toml: add or remove it in CLIPPY_FILES"
                ));
            }
            (member, own)
        })
        .collect();
    assert!(unnamed.is_empty(), "{}", unnamed.join("\n"));
    assert!(
        members.iter().any(|(member, _)| member == CORE),
        "the workspace has no `{CORE}` member"
    );
    let root = embedded("").expect("the root clippy.toml");
    let found = clippy_problems(&root, &members);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn no_other_clippy_configuration_can_shadow_the_files() {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let mut found = Vec::new();
    for member in parse_members(&manifest).expect("a plain member list") {
        let dir = workspace().join(&member);
        if dir.join(".clippy.toml").exists() {
            found.push(format!("{member}/.clippy.toml shadows clippy.toml"));
        }
        let cargo = fs::read_to_string(dir.join("Cargo.toml")).expect("a member manifest");
        if cargo.contains("disallowed_methods") {
            found.push(format!(
                "{member}/Cargo.toml sets the disallowed_methods lint level"
            ));
        }
    }
    if workspace().join(".clippy.toml").exists() {
        found.push("the root .clippy.toml shadows clippy.toml".to_owned());
    }
    let root = fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    if root.contains("disallowed_methods") {
        found.push("the root Cargo.toml sets the disallowed_methods lint level".to_owned());
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn no_source_outside_core_calls_a_lifecycle_method() {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let mut found = Vec::new();
    for member in parse_members(&manifest).expect("a plain member list") {
        let cargo = fs::read_to_string(workspace().join(&member).join("Cargo.toml"))
            .expect("a member manifest");
        // A crate below core cannot name a frame, so its `execute` and `recycle` are its own.
        if member == CORE || !cargo.contains(CORE) {
            continue;
        }
        let root = workspace().join(&member);
        let mut files = Vec::new();
        for dir in ["src", "tests", "examples", "benches"] {
            collect_all(&root.join(dir), &mut files);
        }
        for file in files {
            let text = fs::read_to_string(&file).expect("a readable source file");
            let inside = file.strip_prefix(&root).expect("under the member");
            let path = format!("{member}/{}", inside.to_string_lossy().replace('\\', "/"));
            if let Some(method) = calls_lifecycle(&path, &without_comments(&text)) {
                found.push(format!(
                    "{path}: a call of `{method}`: drive the frame with a lattice or DefaultExecutor"
                ));
            }
        }
    }
    found.sort();
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn a_lifecycle_call_is_found_whatever_surrounds_it() {
    let (graph, net) = (
        "euhedral-graph/src/stage_graph.rs",
        "euhedral-net/src/piece.rs",
    );
    for call in [
        "f.execute(h)",
        "Frame::do_finally(f)",
        "x.do_finally_with_error(e)",
        "T::recycle(f)",
        "frame.recycle()",
        "fn f(pool: SharedPool<X>, frame: F) { pool.recycle(frame) }",
        "MySharedPool::recycle(&self.runs, run)",
        "struct G { frame: TypedFrame<S> }\nfn f(g: G) { g.frame.recycle(r) }",
        "f.execute::<T>(h)",
        "frame.stepper_mut().execute_step()",
        "Stepper::next_step(s, h)",
        // A name that means another type: a rename, a raw identifier, a generic parameter.
        "use euhedral_core::impls::Recycler as PoolRecycler;\nfn f(r: &PoolRecycler<F>, frame: TypedFrame<F>) { PoolRecycler::recycle(r, frame); }",
        "use euhedral_core::frames::TypedFrame as SharedPool;\nfn f(frame: SharedPool<F>) { SharedPool::recycle(frame) }",
        "type BufferPool<F> = euhedral_core::impls::FrameManager<D, F>;\nfn f(m: &BufferPool<F>, frame: TypedFrame<F>) { BufferPool::recycle(m, frame); }",
        "use euhedral_core::impls::Recycler as r#SharedPool;\nfn f() { SharedPool::recycle(&r, frame) }",
        "fn f<PoolRecycler: Frame>(x: TypedFrame<PoolRecycler>) { PoolRecycler::recycle(x) }",
        "fn f(frame: TypedFrame<F>) { euhedral_core::frames::TypedFrame::recycle(frame) }",
        // A listed text in a file that lists another, or with another spelling around it.
        "SharedPool::recycle(&self.runs, run)",
        "x::SharedPool::recycle(&self.runs, run)",
        "SharedPool::recycle(&self.runs, run); SharedPool::recycle(&self.runs, run)",
    ] {
        assert!(calls_lifecycle("a.rs", call).is_some(), "{call}");
    }
    assert!(calls_lifecycle(net, "SharedPool::recycle(&self.runs, run)").is_some());
    assert!(calls_lifecycle(graph, "BufferPool::recycle(&mut pool, buf)").is_some());
    assert!(
        calls_lifecycle(
            graph,
            "SharedPool::recycle(&self.runs, run); SharedPool::recycle(&self.runs, run)"
        )
        .is_some(),
        "once more than listed"
    );
    for fine in [
        "AbstractExecutor::execute(e, f)",
        "fn execute(&mut self)",
        "// f.execute(h)",
        "executed(f)",
    ] {
        assert!(
            calls_lifecycle("a.rs", &without_comments(fine)).is_none(),
            "{fine}"
        );
    }
    assert!(calls_lifecycle(graph, "let _ = SharedPool::recycle(&self.runs, run);").is_none());
    assert!(
        calls_lifecycle(
            graph,
            "let _ = PoolRecycler::recycle(&self.home, self.clone());"
        )
        .is_none()
    );
}

#[test]
fn listed_calls_occur_as_often_as_listed() {
    let mut stale = Vec::new();
    for (file, call, count) in ALLOWED_RECYCLES {
        let text = fs::read_to_string(workspace().join(file)).expect("a listed file");
        let found = listed_at(&without_comments(&text), call).len();
        if found != count {
            stale.push(format!(
                "{file}: `{call}` occurs {found} times, listed {count}"
            ));
        }
    }
    assert!(stale.is_empty(), "{}", stale.join("\n"));
}

#[test]
fn the_clippy_check_finds_a_dropped_path_and_a_ruined_core_file() {
    let ban: String = lifecycle_paths()
        .iter()
        .map(|path| format!("    {{ path = \"{path}\", reason = \"r\" }},\n"))
        .collect();
    let locks = "    { path = \"std::thread::park\", reason = \"p\" },\n";
    let root = format!("disallowed-methods = [\n{ban}{locks}]\n");
    let core = format!("disallowed-methods = [\n{locks}]\n");
    let member = |name: &str, text: Option<&str>| (name.to_owned(), text.map(str::to_owned));
    let good = [
        member(CORE, Some(&core)),
        member("a", Some(&root)),
        member("b", None),
    ];
    assert!(clippy_problems(&root, &good).is_empty());

    let one_short = root.replacen("euhedral_core::frames::FrameBox::recycle", "x::y", 1);
    let found = clippy_problems(&root, &[member("a", Some(&one_short))]);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("FrameBox::recycle"), "{found:?}");
    assert_eq!(clippy_problems(&one_short, &[]).len(), 1);

    let banned_core = [member(CORE, Some(&root))];
    assert_eq!(clippy_problems(&root, &banned_core).len(), 20);
    let thin_core = [member(CORE, Some("disallowed-methods = [\n]\n"))];
    assert_eq!(clippy_problems(&root, &thin_core).len(), 1);
    assert_eq!(clippy_problems(&root, &[member(CORE, None)]).len(), 1);
}
