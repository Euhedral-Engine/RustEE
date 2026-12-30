//! Workspace lock scanner. Every library source across the workspace obeys the lock policy:
//!
//! - A lock for start, stop, or rebalance state uses `LifecycleMutex` or `LifecycleRwLock`; the
//!   workspace lint (`clippy.toml`) refuses the standard lock types everywhere else.
//! - Every `allow(clippy::disallowed_types)` or `allow(clippy::disallowed_methods)` in the library
//!   sources begins its reason with `LIFECYCLE(<id>)` (a row of the audit) or, for a call,
//!   `JAVA-BACKOFF` or `EXECUTOR-LIFECYCLE` (only in executor and internal frame files); or it is a
//!   test-only `cfg_attr`, a file-level allow on [`EXEMPT_FILES`], or the busy partition hint.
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
    // The graph's fakes ship behind the `testing` feature; their records are locked by the test thread.
    "euhedral-graph/src/testing.rs",
];

/// The audit the lifecycle ids are findings of.
const AUDIT: &str = "docs/euhedral-core/lock-free-hot-path-audit.md";

const LIFECYCLE: &str = "LIFECYCLE(";
const JAVA_BACKOFF: &str = "JAVA-BACKOFF";
const EXECUTOR_LIFECYCLE: &str = "EXECUTOR-LIFECYCLE";

#[path = "../../euhedral-hashing/tests/verus_trust/tokens.rs"]
mod tokens;

/// Executors and the internal frame dispatch they drive.
const EXECUTOR_LIFECYCLE_FILES: &[&str] = &[
    "euhedral-core/src/generics/executor.rs",
    "euhedral-core/src/impls/default_executor.rs",
    "euhedral-core/src/frames/mod.rs",
    "euhedral-core/src/frames/step.rs",
];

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
    // Cargo can reuse this binary from another checkout in a shared target directory.
    // Use the running package path when supplied. Bazel also supports the compiled path.
    let manifest = std::env::var_os("CARGO_MANIFEST_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    manifest.join("..")
}

/// Whether `path` is test code, which the scanner skips. A `testing` module is not: it may ship behind a feature, and
/// one declared for test builds only is skipped by its declaration.
fn is_test_code(path: &Path) -> bool {
    let name = path.file_name().and_then(|name| name.to_str());
    matches!(name, Some("tests.rs" | "tests"))
}

fn collect(dir: &Path, found: &mut Vec<PathBuf>, include_tests: bool) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return,
        Err(err) => panic!("cannot read {}: {err}", dir.display()),
    };
    for entry in entries {
        let entry = entry.expect("a readable source directory entry");
        let path = entry.path();
        if !include_tests && is_test_code(&path) {
            continue;
        }
        if path.is_dir() {
            collect(&path, found, include_tests);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
}

/// Whether `line` is a `cfg` attribute that holds in test builds only: `#[cfg(test)]`, or an `all(..)` that lists
/// `test` as one of its own entries (`all(not(test), ..)` and `all(any(test, ..), ..)` hold outside tests).
fn is_test_only_cfg(line: &str) -> bool {
    let line = line.trim_end();
    if line == "#[cfg(test)]" {
        return true;
    }
    line.strip_prefix("#[cfg(all(")
        .and_then(|rest| rest.strip_suffix("))]"))
        .is_some_and(|inner| {
            let (mut depth, mut start) = (0_usize, 0);
            let mut entries = Vec::new();
            for (at, character) in inner.char_indices() {
                match character {
                    '(' => depth += 1,
                    ')' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        entries.push(&inner[start..at]);
                        start = at + 1;
                    }
                    _ => {}
                }
            }
            entries.push(&inner[start..]);
            entries.iter().any(|entry| entry.trim() == "test")
        })
}

/// `line` without a leading visibility (`pub `, `pub(crate) `, `pub(super) `).
fn without_visibility(line: &str) -> &str {
    ["pub(crate) ", "pub(super) ", "pub "]
        .iter()
        .find_map(|visibility| line.strip_prefix(visibility))
        .unwrap_or(line)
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
            && let Some(name) = without_visibility(next.trim_end()).strip_prefix("mod ")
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
                && without_visibility(lines[module]).starts_with("mod ")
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
        collect(src, &mut files, false);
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
fn reason_problem(path: &str, reason: &str, methods_only: bool, audit: &str) -> Option<String> {
    let id_of = |rest: &str| rest.split_once(')').map(|(id, _)| id.to_owned());
    if let Some(tagged) = reason.strip_prefix(LIFECYCLE) {
        let id = id_of(tagged).unwrap_or_default();
        (!is_a_finding(audit, &id)).then(|| format!("`LIFECYCLE({id})` is no row of the audit"))
    } else if reason.starts_with(JAVA_BACKOFF) {
        (!methods_only).then(|| "`JAVA-BACKOFF` explains a call, not a type".to_owned())
    } else if reason.starts_with(EXECUTOR_LIFECYCLE) {
        if !methods_only {
            Some("`EXECUTOR-LIFECYCLE` explains a call, not a type".to_owned())
        } else if !EXECUTOR_LIFECYCLE_FILES.contains(&path) {
            Some(
                "`EXECUTOR-LIFECYCLE` is allowed only in executor and internal frame implementations"
                    .to_owned(),
            )
        } else {
            None
        }
    } else {
        Some(format!(
            "the reason `{reason}` begins with no LIFECYCLE, JAVA-BACKOFF or EXECUTOR-LIFECYCLE tag"
        ))
    }
}

/// The lints an attribute body names: `clippy::all` and the rest of the list, without `reason = ".."`.
fn lints_of(body: &str) -> Vec<&str> {
    body.split(',')
        .map(str::trim)
        .filter(|item| !item.is_empty() && !item.contains('='))
        .collect()
}

/// The lints and lint groups whose `allow` or `expect` silences the disallowed types and calls: the two lints, their
/// group (`clippy::style`) and the groups that hold that one (`clippy::all`, `clippy::restriction`, `warnings`).
const SILENCING: [&str; 6] = [
    "clippy::disallowed_types",
    "clippy::disallowed_methods",
    "clippy::style",
    "clippy::all",
    "clippy::restriction",
    "warnings",
];

/// The start of the next `allow(` or `expect(` attribute in `text` from `from`, and the length of its keyword.
fn next_silencer(text: &str, from: usize) -> Option<(usize, usize)> {
    ["allow(", "expect("]
        .iter()
        .filter_map(|keyword| {
            let mut at = from;
            // A word that only ends in the keyword (`disallow(`) is no attribute.
            while let Some(found) = text[at..].find(keyword) {
                let start = at + found;
                let word = text[..start]
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_');
                if !word {
                    return Some((start, keyword.len()));
                }
                at = start + keyword.len();
            }
            None
        })
        .min()
}

/// Whether the attribute enclosing `before` is an inner attribute (`#![...]`), including inner
/// `cfg_attr(..., allow/expect(...))`.
fn is_inner_attribute(before: &str) -> bool {
    let mut bracket = 0_usize;
    let mut in_string = false;
    let bytes = before.as_bytes();
    let mut at = bytes.len();
    while at > 0 {
        at -= 1;
        match bytes[at] {
            b'"' => {
                let mut backslashes = 0;
                let mut check = at;
                while check > 0 && bytes[check - 1] == b'\\' {
                    backslashes += 1;
                    check -= 1;
                }
                if backslashes % 2 == 0 {
                    in_string = !in_string;
                }
            }
            _ if in_string => {}
            b']' => bracket += 1,
            b'[' if bracket > 0 => bracket -= 1,
            b'[' => return before[..at].trim_end().ends_with("#!"),
            _ => {}
        }
    }
    false
}

/// Only the failed claim before another partition may issue this single hint.
fn busy_partition_hint(path: &str, text: &str, start: usize) -> bool {
    const GUARD: &str = "consumer.core.try_acquire_consumer_lock_at()
        };
        if !acquired {
            if has_next_partition {
                #[";
    const HINT: &str = r#"allow(
                    clippy::disallowed_methods,
                    reason = "Space out contended partition claims"
                )]
                std::hint::spin_loop();
            }"#;
    path == "euhedral-data-structures/src/queues/queue/mpmc.rs"
        && text[..start].ends_with(GUARD)
        && text[start..].starts_with(HINT)
        && text.matches(HINT).count() == 1
}

/// The problems in one library source: an `allow` or `expect` of a disallowed type or call (by name or by a group
/// that holds the lint) with no explanation, and a type alias of a lock type.
fn problems(path: &str, text: &str, audit: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut from = 0;
    while let Some((start, keyword)) = next_silencer(text, from) {
        from = start + keyword;
        let body = balanced(text, start + keyword - 1);
        let lints = lints_of(body);
        if !lints.iter().any(|lint| SILENCING.contains(lint)) {
            continue;
        }
        // A group silences types as well as calls, so it needs a type's explanation.
        let types = lints
            .iter()
            .any(|lint| *lint != "clippy::disallowed_methods" && SILENCING.contains(lint));
        let before = text[..start].trim_end();
        let file_level = is_inner_attribute(before);
        let test_only = before.ends_with("test,") && before.contains("cfg_attr(");
        let line = text[..start].matches('\n').count() + 1;
        if test_only || (file_level && EXEMPT_FILES.contains(&path)) {
            continue;
        }
        if busy_partition_hint(path, text, start) {
            continue;
        }
        let problem = match reason_of(body) {
            None => Some("an allow of a disallowed type or call has no reason".to_owned()),
            // An inner allow covers the whole module, the lifecycle calls with it: a back-off or
            // executor-lifecycle reason for one call does not explain that.
            Some(reason) if file_level && reason.starts_with(JAVA_BACKOFF) => Some(
                "`JAVA-BACKOFF` on an inner allow silences every call of the module; use an outer allow on the call"
                    .to_owned(),
            ),
            Some(reason) if file_level && reason.starts_with(EXECUTOR_LIFECYCLE) => Some(
                "`EXECUTOR-LIFECYCLE` on an inner allow silences every call of the module; use an outer allow on the item"
                    .to_owned(),
            ),
            Some(reason) => reason_problem(path, reason, !types, audit),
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
    "euhedral-data-structures/src/sync/take_all.rs",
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
        // A group that holds the lint, or an `expect`, gets around the ban as well.
        "#[allow(clippy::all)]\nfn a() { frame.execute(); }\n",
        "#[allow(clippy::style, reason = \"a call\")]\nfn a() {}\n",
        "#![allow(clippy::restriction)]\n",
        "#[allow(warnings)]\nfn a() {}\n",
        "#[expect(clippy::disallowed_methods)]\nfn a() {}\n",
        "#[allow(clippy::needless_range_loop, clippy::all)]\nfn a() {}\n",
    ] {
        assert_eq!(check("a.rs", bad).len(), 1, "{bad}");
    }

    let hot_fix = check(
        "a.rs",
        "#[allow(clippy::disallowed_types, reason = \"HOT-FIX(C4)\")]\nstruct A;\n",
    );
    assert_eq!(hot_fix.len(), 1, "{hot_fix:?}");
    assert!(
        hot_fix[0].contains("begins with no LIFECYCLE, JAVA-BACKOFF or EXECUTOR-LIFECYCLE tag"),
        "{hot_fix:?}"
    );

    // An inner allow covers the module, so a back-off reason is not enough; a lifecycle reason is.
    let inner = "#![allow(clippy::disallowed_methods, reason = \"JAVA-BACKOFF\")]\n";
    let found = check("a.rs", inner);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("inner allow"), "{found:?}");
    let inner_lifecycle =
        "#![allow(clippy::disallowed_methods, reason = \"LIFECYCLE(load): it loads\")]\n";
    assert!(check("a.rs", inner_lifecycle).is_empty());

    let file_level = "#![allow(clippy::disallowed_types, reason = \"a double\")]\n";
    assert_eq!(check("a.rs", file_level).len(), 1);
    assert!(check("euhedral-gpu/src/fake/mod.rs", file_level).is_empty());

    let alias = "type Queue = Arc<Mutex<Vec<u8>>>;\npub(crate) type Rx = Receiver<u8>;\ntype Fine = Vec<u8>;\n";
    assert_eq!(check("a.rs", alias).len(), 2);
    let lookalike = "#[allow(clippy::all_features, reason = \"x\")]\nfn a() {}\n";
    assert!(check("a.rs", lookalike).is_empty());
    let other = "#[allow(clippy::needless_range_loop)]\ntype Mutexes = Vec<u8>;\n";
    assert!(check("a.rs", other).is_empty());
}

#[test]
fn executor_lifecycle_allow_is_scoped_to_methods_and_allowlisted_files() {
    let audit = "";
    let ok = "#[allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: dispatch\")]\nfn a() {}\n";
    for allowed in EXECUTOR_LIFECYCLE_FILES {
        assert!(
            problems(allowed, ok, audit).is_empty(),
            "{allowed} should accept EXECUTOR-LIFECYCLE on disallowed_methods"
        );
    }
    for rejected in [
        "euhedral-core/tests/unit/frames.rs",
        "euhedral-core/src/frames/callback.rs",
        "euhedral-core/src/frames/once.rs",
        "euhedral-core/src/ingest/queue.rs",
        "euhedral-core/src/control_plane/cache.rs",
        "euhedral-core/src/flow_control/vertex.rs",
        "euhedral-core/src/flow_control/edge.rs",
        "euhedral-core/src/flow_control/hot_source.rs",
        "euhedral-core/src/flow_control/hot_receiver.rs",
        "euhedral-core/src/ingest/single_use.rs",
        "euhedral-core/src/ingest/pipeline_runner.rs",
        "euhedral-graph/src/stage_graph.rs",
    ] {
        for attr in [
            ok,
            "#[expect(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
        ] {
            let found = problems(rejected, attr, audit);
            assert_eq!(found.len(), 1, "{rejected}: {found:?}");
            assert!(
                found[0].contains("allowed only in executor and internal frame implementations"),
                "{rejected}: {found:?}"
            );
        }
    }
    let allowed = "euhedral-core/src/generics/executor.rs";
    assert!(
        problems(
            allowed,
            "#[cfg_attr(all(), allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\"))]\nfn a() {}\n",
            audit
        )
        .is_empty(),
        "outer cfg_attr allow on an allowlisted file is item-level"
    );
    for bad in [
        "#[allow(clippy::disallowed_types, reason = \"EXECUTOR-LIFECYCLE: x\")]\nstruct A;\n",
        "#[allow(clippy::disallowed_types, clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
        "#[allow(clippy::style, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
        "#[allow(clippy::all, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
        "#[allow(clippy::restriction, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
        "#[allow(warnings, reason = \"EXECUTOR-LIFECYCLE: x\")]\nfn a() {}\n",
    ] {
        let found = problems(allowed, bad, audit);
        assert_eq!(found.len(), 1, "{bad}: {found:?}");
    }
    for inner in [
        "#![allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\")]\n",
        "#![expect(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\")]\n",
        "#![cfg_attr(all(), allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\"))]\n",
        "#![cfg_attr(all(), expect(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: x\"))]\n",
    ] {
        let found = problems(allowed, inner, audit);
        assert_eq!(found.len(), 1, "{inner}: {found:?}");
        assert!(found[0].contains("on an inner allow"), "{inner}: {found:?}");
    }
}

#[test]
fn only_a_cfg_that_holds_in_test_builds_alone_marks_test_code() {
    for test_only in [
        "#[cfg(test)]",
        "#[cfg(all(test, feature = \"x\"))]",
        "#[cfg(all(feature = \"x\", test))]",
    ] {
        assert!(is_test_only_cfg(test_only), "{test_only}");
    }
    for library in [
        "#[cfg(all(not(test), feature = \"x\"))]",
        "#[cfg(all(any(test, feature = \"x\"), unix))]",
        "#[cfg(not(test))]",
        "#[cfg(feature = \"testing\")]",
        "#[cfg(all(unix, feature = \"testing\"))]",
    ] {
        assert!(!is_test_only_cfg(library), "{library}");
    }
    let text = "#[cfg(all(not(test), unix))]\nmod fast {\n    fn a() {}\n}\n";
    assert!(library_part(text).contains("fn a()"));
    assert!(!library_part("#[cfg(test)]\nmod fast {\n    fn a() {}\n}\n").contains("fn a()"));
    assert_eq!(
        test_modules(
            "#[cfg(test)]\npub(crate) mod testing;\n#[cfg(test)]\nmod tests;\nmod real;\n"
        ),
        ["testing", "tests"]
    );
    assert!(is_test_code(Path::new("src/tests.rs")));
    assert!(!is_test_code(Path::new("src/testing.rs")));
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

// Clippy resolves methods by type. The token scan also covers test fixtures with
// blocking-method allowances, uncompiled branches and function item references.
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

/// The frame pools' returns, which hand a frame back without finishing it.
const POOL_RETURNS: [&str; 2] = [
    "euhedral_core::impls::Recycler::recycle",
    "euhedral_core::impls::FrameManager::recycle",
];

/// The twenty-two disallowed method paths of the frame lifecycle, the frame pools'
/// returns and the stepper's step methods.
fn lifecycle_paths() -> Vec<String> {
    STEPPER_METHODS
        .iter()
        .map(|method| format!("euhedral_core::frames::Stepper::{method}"))
        .chain(lifecycle_type_paths())
        .chain(POOL_RETURNS.map(str::to_owned))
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
        // A member without a file resolves to the root, which was checked above.
        if let Some(text) = own {
            carries_ban(member, &clippy_entries(text), &mut found);
        }
    }
    found
}

/// Bazel derives the test data paths from these includes. The scanner reads the
/// active workspace at run time because another checkout may have built the test.
const CLIPPY_FILES: [(&str, &str); 4] = [
    ("", include_str!("../../clippy.toml")),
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
fn the_frame_lifecycle_ban_is_in_every_clippy_file() {
    let workspace = workspace();
    let manifest =
        fs::read_to_string(workspace.join("Cargo.toml")).expect("the workspace manifest");
    let mut unnamed = Vec::new();
    let members: Vec<(String, Option<String>)> = parse_members(&manifest)
        .expect("a plain member list")
        .into_iter()
        .map(|member| {
            let path = workspace.join(&member).join("clippy.toml");
            let own = match fs::read_to_string(&path) {
                Ok(text) => Some(text),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                Err(error) => panic!("could not read {}: {error}", path.display()),
            };
            if own.is_some() != CLIPPY_FILES.iter().any(|(name, _)| *name == member) {
                unnamed.push(format!(
                    "{member}/clippy.toml: add or remove it in CLIPPY_FILES"
                ));
            }
            (member, own)
        })
        .collect();
    assert!(unnamed.is_empty(), "{}", unnamed.join("\n"));
    let root = fs::read_to_string(workspace.join("clippy.toml")).expect("the root clippy.toml");
    let found = clippy_problems(&root, &members);
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// The key paths of a manifest and their values as written (`lints.clippy.all` and `"allow"`): the table headers and
/// dotted keys joined, and an inline table (`{ all = "allow" }`) spread into its own keys.
fn manifest_values(manifest: &str) -> Vec<(Vec<String>, String)> {
    let mut section: Vec<String> = Vec::new();
    let mut found = Vec::new();
    for line in manifest.lines().map(strip_comment) {
        let line = line.trim();
        if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            section = key_parts(name.trim_matches(['[', ']']));
        } else if let Some((key, value)) = line.split_once('=') {
            let mut path = section.clone();
            path.extend(key_parts(key));
            spread(path, value.trim(), &mut found);
        }
    }
    found
}

/// The parts of a dotted key, without their quotes.
fn key_parts(key: &str) -> Vec<String> {
    key.split('.')
        .map(|part| part.trim().trim_matches(['"', '\'']).to_owned())
        .collect()
}

/// Adds `value` under `path`, or the keys of the inline table it is.
fn spread(path: Vec<String>, value: &str, found: &mut Vec<(Vec<String>, String)>) {
    let Some(inner) = value
        .strip_prefix('{')
        .and_then(|v| v.trim_end().strip_suffix('}'))
    else {
        found.push((path, value.to_owned()));
        return;
    };
    let (mut depth, mut start) = (0_usize, 0);
    let mut entries = Vec::new();
    let mut quote = None;
    for (at, character) in inner.char_indices() {
        match (quote, character) {
            (None, '"' | '\'') => quote = Some(character),
            (Some(open), close) if open == close => quote = None,
            (None, '{' | '[') => depth += 1,
            (None, '}' | ']') => depth = depth.saturating_sub(1),
            (None, ',') if depth == 0 => {
                entries.push(&inner[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    entries.push(&inner[start..]);
    for entry in entries {
        if let Some((key, value)) = entry.split_once('=') {
            let mut own = path.clone();
            own.extend(key_parts(key));
            spread(own, value.trim(), found);
        }
    }
}

/// The lints and groups of `SILENCING` (by their short names) that a manifest sets to `allow`, in a `[lints.*]` or
/// `[workspace.lints.*]` table, by a dotted key, or inside an inline table, and whether the level is the key (`all =
/// "allow"`) or a `level` of the lint's own table.
fn manifest_silencers(manifest: &str) -> Vec<String> {
    let mut found = Vec::new();
    for (path, value) in manifest_values(manifest) {
        if !path.iter().any(|part| part == "lints") || value.trim_matches('"') != "allow" {
            continue;
        }
        let lint = match path.as_slice() {
            [.., lint, level] if level == "level" => lint,
            [.., lint] => lint,
            [] => continue,
        };
        if SILENCING
            .iter()
            .any(|silencing| silencing.rsplit("::").next() == Some(lint.as_str()))
        {
            found.push(lint.clone());
        }
    }
    found
}

#[test]
fn a_manifest_that_allows_a_banned_lint_or_its_group_is_found() {
    let table = "[lints.clippy]\ndisallowed_methods = \"allow\"\n";
    assert_eq!(manifest_silencers(table), ["disallowed_methods"]);
    for name in ["disallowed_types", "all", "style", "restriction"] {
        let text =
            format!("[workspace.lints.clippy]\n{name} = {{ level = \"allow\", priority = -1 }}\n");
        assert_eq!(manifest_silencers(&text), [name], "{text}");
    }
    assert_eq!(
        manifest_silencers("[lints.rust]\nwarnings = \"allow\"\n"),
        ["warnings"]
    );
    assert_eq!(
        manifest_silencers("lints.clippy.all = \"allow\"\n"),
        ["all"]
    );
    let fine = "[lints.clippy]\nall = \"warn\"\ndisallowed_methods = \"deny\"\nunwrap_used = \"allow\"\n\
                [dependencies]\nall = \"allow\"\n";
    assert!(manifest_silencers(fine).is_empty(), "{fine}");
    for text in [
        "[lints.clippy.all]\nlevel = \"allow\"\npriority = -1\n",
        "[lints]\nclippy = { all = \"allow\" }\n",
        "[workspace]\nlints = { clippy = { style = { level = \"allow\" } } }\n",
        "[workspace.lints.clippy]\ndisallowed_types = { level = \"allow\" }\n",
    ] {
        assert_eq!(manifest_silencers(text).len(), 1, "{text}");
    }
    let other =
        "[lints.clippy.all]\nlevel = \"warn\"\n[lints.clippy.unwrap_used]\nlevel = \"allow\"\n";
    assert!(manifest_silencers(other).is_empty(), "{other}");
}

/// The compiler flags a cargo config sets that would silence the lifecycle ban: an `-A` or `--allow` of one of
/// `SILENCING`, and any `--cap-lints`, which caps a denied lint to a warning or less.
fn flag_silencers(config: &str) -> Vec<String> {
    let text: Vec<&str> = config
        .lines()
        .map(strip_comment)
        .flat_map(|line| line.split(|c: char| c.is_whitespace() || "\"',[]=".contains(c)))
        .filter(|word| !word.is_empty())
        .collect();
    let mut found = Vec::new();
    for (at, word) in text.iter().enumerate() {
        let lint = match *word {
            "--cap-lints" => {
                found.push("--cap-lints".to_owned());
                continue;
            }
            "-A" | "--allow" => text.get(at + 1).copied(),
            other => other.strip_prefix("-A"),
        };
        if let Some(lint) = lint
            && SILENCING.contains(&lint)
        {
            found.push(lint.to_owned());
        }
    }
    found
}

#[test]
fn a_cargo_config_that_silences_the_lints_with_flags_is_found() {
    for bad in [
        "[build]\nrustflags = [\"-Aclippy::all\"]\n",
        "[build]\nrustflags = [\"-A\", \"clippy::disallowed_methods\"]\n",
        "[target.x]\nrustflags = [\"--allow=warnings\"]\n",
        "[build]\nrustflags = \"--allow clippy::style\"\n",
        "[build]\nrustflags = [\"--cap-lints\", \"warn\"]\n",
        "[build]\nrustflags = [\"--cap-lints=allow\"]\n",
    ] {
        assert_eq!(flag_silencers(bad).len(), 1, "{bad}");
    }
    let fine = "[build]\n# -Aclippy::all would be bad\nrustflags = [\"-Dwarnings\", \"-Aunused\", \"-C\", \"target-cpu=native\"]\n";
    assert!(flag_silencers(fine).is_empty(), "{fine}");
}

#[test]
fn no_cargo_config_silences_the_lints_with_compiler_flags() {
    let manifest =
        fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    let mut dirs = vec![workspace()];
    dirs.extend(
        parse_members(&manifest)
            .expect("a plain member list")
            .iter()
            .map(|member| workspace().join(member)),
    );
    let mut found = Vec::new();
    for dir in dirs {
        for name in ["config.toml", "config"] {
            let path = dir.join(".cargo").join(name);
            if let Ok(config) = fs::read_to_string(&path) {
                for lint in flag_silencers(&config) {
                    found.push(format!("{} sets {lint}", path.display()));
                }
            }
        }
    }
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
        for lint in manifest_silencers(&cargo) {
            found.push(format!("{member}/Cargo.toml allows {lint}"));
        }
    }
    if workspace().join(".clippy.toml").exists() {
        found.push("the root .clippy.toml shadows clippy.toml".to_owned());
    }
    let root = fs::read_to_string(workspace().join("Cargo.toml")).expect("the workspace manifest");
    for lint in manifest_silencers(&root) {
        found.push(format!("the root Cargo.toml allows {lint}"));
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn the_clippy_check_finds_a_dropped_path_in_any_crate() {
    let ban: String = lifecycle_paths()
        .iter()
        .map(|path| format!("    {{ path = \"{path}\", reason = \"r\" }},\n"))
        .collect();
    let locks = "    { path = \"std::thread::park\", reason = \"p\" },\n";
    let root = format!("disallowed-methods = [\n{ban}{locks}]\n");
    let without_ban = format!("disallowed-methods = [\n{locks}]\n");
    let member = |name: &str, text: Option<&str>| (name.to_owned(), text.map(str::to_owned));
    let good = [
        member("euhedral-core", None),
        member("a", Some(&root)),
        member("b", None),
    ];
    assert!(clippy_problems(&root, &good).is_empty());

    let one_short = root.replacen("euhedral_core::frames::FrameBox::recycle", "x::y", 1);
    let found = clippy_problems(&root, &[member("a", Some(&one_short))]);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("FrameBox::recycle"), "{found:?}");
    assert_eq!(clippy_problems(&one_short, &[]).len(), 1);

    // Even euhedral-core cannot ship a clippy.toml that omits the lifecycle ban.
    let unbanned_core = [member("euhedral-core", Some(&without_ban))];
    assert_eq!(clippy_problems(&root, &unbanned_core).len(), 22);
}

const TEST_EXECUTOR: &str = "euhedral-core/tests/unit/impls/default_executor.rs";

/// Frame dispatch inside an executor, or forwarding of an already dispatched frame.
fn owns_dispatch(path: &str, signature: &[&str]) -> bool {
    if signature.contains(&"impl")
        && (signature
            .windows(2)
            .any(|pair| pair == ["AbstractExecutor", "for"])
            || path == TEST_EXECUTOR && signature.ends_with(&["impl", "DefaultExecutor"]))
    {
        return true;
    }
    let Some(name) = signature
        .windows(2)
        .find(|pair| pair[0] == "fn")
        .map(|pair| pair[1])
    else {
        return false;
    };
    match path {
        "euhedral-core/src/generics/executor.rs" => matches!(
            name,
            "run"
                | "run_batch"
                | "finalize_dead"
                | "finish_error"
                | "finish_error_unchecked"
                | "finish_panic"
        ),
        "euhedral-core/src/frames/mod.rs" => {
            LIFECYCLE_METHODS.contains(&name)
                || matches!(
                    name,
                    "execute_erased"
                        | "do_finally_erased"
                        | "do_finally_with_error_erased"
                        | "recycle_erased"
                        | "execute_all"
                )
        }
        "euhedral-core/src/frames/step.rs" => name == "finish",
        _ => false,
    }
}

/// The private helper is imported only by the two batches, which borrow their members.
fn batch_dispatch(path: &str, before: &[&str], after: &[&str], scopes: &[&[&str]]) -> bool {
    let batch = match path {
        "euhedral-core/src/frames/mod.rs" => return before.ends_with(&["fn"]) && scopes.is_empty(),
        "euhedral-core/src/frames/array.rs" => "ArrayFrame",
        "euhedral-core/src/frames/collection.rs" => "CollectionFrame",
        _ => return false,
    };
    match scopes {
        [import] => import.ends_with(&["use", "super", "::"]) && !after.starts_with(&["as"]),
        [implementation, method] => {
            implementation
                .windows(3)
                .any(|w| w == ["Frame", "for", batch])
                && method.windows(2).any(|w| w == ["fn", "execute"])
                && after.starts_with(&["("])
        }
        _ => false,
    }
}

/// Both frame handles execute without arguments. The body takes a header.
/// Leave other argument-bearing calls to Clippy, which resolves the receiver type.
fn other_operation(path: &str, before: &[&str], method: &str, after: &[&str]) -> bool {
    match (before, method, after) {
        ([.., "."], "recycle", ["(", arg, ..]) => {
            *arg != ")" || path.starts_with("euhedral-data-structures/tests/")
        }
        ([.., "."], "execute", ["(", args @ ..]) => !matches!(
            args,
            [")", ..] | ["&", "mut", "header" | "FrameHeader", ..] | ["header", ..]
        ),
        ([.., "AbstractExecutor", "::"], "execute", _) => true,
        ([.., "dispatch", "::"], "execute", _) => path == "euhedral-core/src/ingest/dead_letter.rs",
        ([.., "BufferPool", "::"], "recycle", _) => path == "euhedral-net/tests/unit/piece.rs",
        ([.., "PoolRecycler" | "SharedPool", "::"], "recycle", _) => matches!(
            path,
            "euhedral-graph/src/sequencer.rs" | "euhedral-graph/src/stage_graph.rs"
        ),
        _ => false,
    }
}

fn lifecycle_calls(path: &str, text: &str) -> Vec<String> {
    if !LIFECYCLE_METHODS.iter().any(|method| text.contains(method)) {
        return Vec::new();
    }
    let tokens = tokens::tokens(text);
    let words: Vec<_> = tokens.iter().map(|token| token.text.as_str()).collect();
    let mut violations = Vec::new();
    let mut start = 0;
    let mut scopes = Vec::new();
    for (i, &word) in words.iter().enumerate() {
        let mut before = &words[..i];
        match word {
            "{" => {
                scopes.push(&words[start..i]);
                start = i + 1;
            }
            "}" => {
                scopes.pop();
                start = i + 1;
            }
            ";" => start = i + 1,
            _ => {}
        }
        if word != "execute_all" && !LIFECYCLE_METHODS.contains(&word) {
            continue;
        }
        if let Some(prefix) = before.strip_suffix(&["r", "#"]) {
            before = prefix;
        }
        let after = &words[i + 1..];
        if word == "execute_all" {
            if (path.starts_with("euhedral-core/src/frames/")
                || path.starts_with("euhedral-core/tests/unit/frames"))
                && !before.ends_with(&["."])
                && !batch_dispatch(path, before, after, &scopes)
            {
                violations.push(format!(
                    "{path}:{}: only batches dispatch member frames",
                    tokens[i].line
                ));
            }
            continue;
        }
        if scopes
            .iter()
            .any(|signature| owns_dispatch(path, signature))
        {
            continue;
        }
        let associated = before.ends_with(&["::"]);
        let method = before.ends_with(&["."]) && matches!(after.first(), Some(&"(" | &"::"));
        if (associated || method) && !other_operation(path, before, word, after) {
            violations.push(format!(
                "{path}:{}: dispatch {word} through an executor",
                tokens[i].line
            ));
        }
    }
    violations
}

#[test]
fn only_executors_drive_frame_lifecycles_including_in_tests() {
    let root = workspace();
    let members = parse_members(&fs::read_to_string(root.join("Cargo.toml")).unwrap()).unwrap();
    let mut files = Vec::new();
    for member in members {
        let dir = root.join(member);
        for tree in ["src", "tests", "examples", "benches"] {
            collect(&dir.join(tree), &mut files, true);
        }
        let build = dir.join("build.rs");
        if build.is_file() {
            files.push(build);
        }
    }
    let mut found = Vec::new();
    for file in files {
        let path = file
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let text = fs::read_to_string(&file).unwrap();
        found.extend(lifecycle_calls(&path, &text));
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[test]
fn the_lifecycle_scan_rejects_nested_calls_and_method_aliases() {
    for path in [
        "euhedral-core/src/frames/mod.rs",
        "euhedral-core/src/frames/step.rs",
        "euhedral-core/src/generics/executor.rs",
        "euhedral-core/src/impls/default_executor.rs",
        TEST_EXECUTOR,
        "euhedral-graph/tests/work_pool.rs",
    ] {
        for call in [
            "run(|| self.inner /* comment */ .\n execute());",
            "type Alias = TypedFrame<Job>; let finish = Alias::do_finally; finish(job);",
            "let fail = <Job as Frame>::do_finally_with_error;",
            "Self::recycle(frame);",
            "frame.r#recycle();",
            "FrameBox::execute(&mut f);",
            "type dispatch = FrameBox; let alias = dispatch::execute;",
            "job.execute(&mut header);",
            "let _ = items.map(TypedFrame::<F>::do_finally);",
        ] {
            let source = format!("#[cfg(test)] fn check() {{ {call} }}");
            assert_eq!(lifecycle_calls(path, &source).len(), 1, "{path}: {call}");
        }
    }
    let executor =
        "impl AbstractExecutor for Worker { fn execute(&self, f: &mut FrameBox) { f.execute(); } }";
    assert!(lifecycle_calls("x.rs", executor).is_empty());
    let source = "impl DefaultExecutor { fn finish(f: FrameBox) { f.do_finally(); } } fn test() { f.do_finally(); }";
    assert_eq!(lifecycle_calls(TEST_EXECUTOR, source).len(), 1);
    assert!(
        lifecycle_calls(
            "x.rs",
            "manager.recycle(frame); pool.execute(|| {}); // f.execute()"
        )
        .is_empty()
    );
}

#[test]
fn executor_calls_and_unrelated_work_are_accepted() {
    for source in [
        "let exec = DefaultExecutor::new(); exec.execute(&mut frame);",
        "DefaultExecutor::on_cpu(0).execute(&mut frame);",
        "fn run<E: AbstractExecutor>(exec: &E, frame: &mut FrameBox) { exec.execute(frame); }",
        "pool.execute(task); renderer.execute(&mut command);",
    ] {
        assert!(
            lifecycle_calls("euhedral-core/tests/public_api.rs", source).is_empty(),
            "{source}"
        );
    }
}

#[test]
fn only_the_two_batch_implementations_dispatch_members_inline() {
    for path in [
        "euhedral-core/src/frames/mod.rs",
        "euhedral-core/src/frames/array.rs",
        "euhedral-core/tests/unit/frames.rs",
    ] {
        for source in [
            "fn check() { super::execute_all([&mut frame]); }",
            "fn check() { let run = execute_all; run([&mut frame]); }",
            "impl Frame for Third { fn execute(&mut self) { execute_all(&mut self.frames); } }",
            "use super::execute_all as run;",
        ] {
            assert_eq!(lifecycle_calls(path, source).len(), 1, "{path}: {source}");
        }
    }
}
