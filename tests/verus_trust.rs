//! The Verus proofs rest on a few trusted items. This scan keeps them few and listed: it reads every source file of every
//! workspace member as tokens (comments and strings dropped) and checks, outside `euhedral-weak-memory/src`, that
//!
//! 1. no `Objective` impl is written by hand (the `objective_tokens!` macro checks one before it writes it),
//! 2. the only `vstd` paths named are on a short list (`ALLOWED_VSTD`), so vstd's sequentially consistent atomics, its
//!    unbounded `AtomicInvariant` and its other invariants are out of reach (the weak-memory atomics and
//!    `ObjectiveInvariant` are the way in), and no `inner` function is written that could open one by another route,
//! 3. no struct, enum or type alias holds a thread's view (`ViewSeen`, `ReleaseViewSeen`, `AcquireViewSeen`): a view
//!    moves through function arguments only.
//!
//! In every member, including that crate, each use of a trust-adding construct (an `external` attribute, an assumption,
//! an axiom, a made-up view or token, an `Ordering::Relaxed` in a file the verifier reads) is listed in `tests/verus-trusted.toml` with its count, the items, the reason and the
//! test that covers it, and every listed entry is still present. So a new trusted item shows up in the manifest diff,
//! which the owner sees. The manifest also pins the hash of each vendored file, so an edit to a trusted specification
//! shows in the manifest diff even when no count changes.
//!
//! The Cargo manifests may tell cargo-verus only `verify = true`: its `trusted_crates` setting would leave a crate
//! unverified.
//!
//! The scan reads unexpanded source and fails closed: it reads every directory of every member except the probe
//! cases, and an unreadable one is an error. It is not a defence against someone who builds a name out of macro pieces;
//! the owner's merge approval for these crates and the manifest diff stop that.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// One token of a source file with the line it starts on. Comments and the contents of strings and characters are gone.
#[derive(Debug, Clone, PartialEq)]
struct Token {
    text: String,
    line: usize,
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The number of `#` that open a raw string at `chars[at]` (`r"`, `r#"`, `br##"`), with the offset of its `"`.
fn raw_string_start(chars: &[char], at: usize) -> Option<(usize, usize)> {
    let mut i = at;
    if chars.get(i) == Some(&'b') {
        i += 1;
    }
    if chars.get(i) != Some(&'r') {
        return None;
    }
    i += 1;
    let hashes = chars[i..].iter().take_while(|c| **c == '#').count();
    (chars.get(i + hashes) == Some(&'"')).then_some((hashes, i + hashes))
}

/// Whether the string that follows `out` is a feature's name: `feature = ".."`, which the scan keeps as `@name`.
fn names_feature(out: &[Token]) -> bool {
    let at = |back: usize| out.len().checked_sub(back).map(|k| out[k].text.as_str());
    at(1) == Some("=") && at(2) == Some("feature")
}

/// Whether the string that follows `out` names a source file: `path = ".."` or `include!(".."`.
fn names_source_file(out: &[Token]) -> bool {
    let at = |back: usize| out.len().checked_sub(back).map(|k| out[k].text.as_str());
    (at(1) == Some("=") && at(2) == Some("path"))
        || (at(1) == Some("(") && at(2) == Some("!") && at(3) == Some("include"))
}

fn tokens(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let (mut i, mut line) = (0, 1);
    while i < chars.len() {
        let c = chars[i];
        if c == '\n' {
            line += 1;
            i += 1;
        } else if c.is_whitespace() {
            i += 1;
        } else if c == '/' && chars.get(i + 1) == Some(&'/') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && chars.get(i + 1) == Some(&'*') {
            let mut depth = 0;
            while i < chars.len() {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && chars.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    line += usize::from(chars[i] == '\n');
                    i += 1;
                }
            }
        } else if let Some((hashes, quote)) = raw_string_start(&chars, i) {
            i = quote + 1;
            let (start, start_line) = (i, line);
            let mut end = chars.len();
            while i < chars.len() {
                let closes = chars[i] == '"'
                    && chars[i + 1..]
                        .iter()
                        .take(hashes)
                        .filter(|c| **c == '#')
                        .count()
                        == hashes;
                line += usize::from(chars[i] == '\n');
                i += 1;
                if closes {
                    end = i - 1;
                    i += hashes;
                    break;
                }
            }
            if names_source_file(&out) {
                let text: String = chars[start..end].iter().collect();
                out.push(Token {
                    text: format!("\"{text}"),
                    line: start_line,
                });
            }
        } else if c == '"' || (c == 'b' && chars.get(i + 1) == Some(&'"')) {
            i += if c == 'b' { 2 } else { 1 };
            let (start, start_line) = (i, line);
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    i += 1;
                }
                line += usize::from(chars.get(i) == Some(&'\n'));
                i += 1;
            }
            // The strings the scan reads: where a file takes source from another file, and a feature's name.
            let text: String = chars[start..i.min(chars.len())].iter().collect();
            if names_source_file(&out) {
                out.push(Token {
                    text: format!("\"{text}"),
                    line: start_line,
                });
            } else if names_feature(&out) {
                out.push(Token {
                    text: format!("@{text}"),
                    line: start_line,
                });
            }
            i += 1;
        } else if c == '\'' {
            // A lifetime (`'a`) has no closing quote; a character literal does.
            let next = chars.get(i + 1).copied().unwrap_or(' ');
            let lifetime = is_ident_start(next) && chars.get(i + 2) != Some(&'\'');
            i += 1;
            if !lifetime {
                while i < chars.len() && chars[i] != '\'' {
                    i += if chars[i] == '\\' { 2 } else { 1 };
                }
                i += 1;
            }
        } else if is_ident_start(c) {
            let start = i;
            while i < chars.len() && is_ident_continue(chars[i]) {
                i += 1;
            }
            let text: String = chars[start..i].iter().collect();
            out.push(Token { text, line });
        } else if c.is_ascii_digit() {
            while i < chars.len() && (is_ident_continue(chars[i]) || chars[i] == '.') {
                i += 1;
            }
            out.push(Token {
                text: "0".to_owned(),
                line,
            });
        } else if c == ':' && chars.get(i + 1) == Some(&':') {
            out.push(Token {
                text: "::".to_owned(),
                line,
            });
            i += 2;
        } else {
            out.push(Token {
                text: c.to_string(),
                line,
            });
            i += 1;
        }
    }
    out
}

fn is(tokens: &[Token], at: usize, text: &str) -> bool {
    tokens.get(at).is_some_and(|t| t.text == text)
}

/// Constructs that add trust, which the manifest lists by file with their count.
const TRUST_PATTERNS: &[&str] = &[
    "external",
    "external_body",
    "external_type_specification",
    "external_fn_specification",
    "external_trait_specification",
    "exec_allows_no_decreases_clause",
    "assume",
    "assume_new",
    "admit",
    "axiom",
    "view_new",
    "objective_impl",
    "assume_specification",
    "relaxed_ordering",
    "verifier_attribute",
    "conjure_entries",
    "verus_cfg",
];

/// The `verifier` attribute names that add no trust; every other name is counted as `verifier_attribute`, so an
/// attribute the scan has not met shows in the manifest diff.
const HARMLESS_NAMES: &[&str] = &[
    "accept_recursive_types",
    "atomic",
    "bit_vector",
    "ext_equal",
    "inline",
    "integer_ring",
    "loop_isolation",
    "nonlinear",
    "opaque",
    "rlimit",
    "spinoff_prover",
    "truncate",
    "type_invariant",
    "when_used_as_spec",
];

/// The `verifier` attribute names that are counted as `external*` uses.
const EXTERNAL_NAMES: &[&str] = &[
    "external",
    "external_body",
    "external_type_specification",
    "external_fn_specification",
    "external_trait_specification",
    "exec_allows_no_decreases_clause",
];

/// Every use of a trust-adding construct in the tokens: (pattern, line).
/// `verus_names` are the names that reach `verus!` (see `verus_names`).
fn trust_uses(tokens: &[Token], verus_names: &BTreeSet<String>) -> Vec<(&'static str, usize)> {
    let mut found = Vec::new();
    // Attribute-style verified code (`#[verus_verify]`, `#[verus_spec]`) reaches the verifier without `verus!`.
    let reads_verus = tokens.iter().any(|t| {
        verus_names.contains(&t.text) || t.text == "verus_verify" || t.text == "verus_spec"
    });
    let objective = objective_names(tokens);
    for (i, token) in tokens.iter().enumerate() {
        let line = token.line;
        let word = token.text.as_str();
        // `verifier::name` and `verifier(name)`, whichever attribute wraps them.
        if word == "verifier" && (is(tokens, i + 1, "::") || is(tokens, i + 1, "(")) {
            let name = tokens.get(i + 2).map_or("", |t| t.text.as_str());
            if let Some(pattern) = EXTERNAL_NAMES.iter().find(|p| **p == name) {
                found.push((*pattern, line));
            } else if !HARMLESS_NAMES.contains(&name) {
                found.push(("verifier_attribute", line));
            }
        }
        // `#[verus_verify(external_body)]`: the same attributes, spelled for code that Rust also compiles. It reads
        // to the matching parenthesis, so a name after an argument list is found too.
        if word == "verus_verify" && is(tokens, i + 1, "(") {
            let mut depth = 0_usize;
            for token in &tokens[i + 1..] {
                match token.text.as_str() {
                    "(" => depth += 1,
                    ")" => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    name => {
                        if let Some(pattern) = EXTERNAL_NAMES.iter().find(|p| **p == name) {
                            found.push((*pattern, line));
                        }
                    }
                }
            }
        }
        if word == "assume_specification" {
            found.push(("assume_specification", line));
        }
        // A relaxed ordering in a file the verifier reads leans on the model's ban of load buffering.
        if word == "Relaxed" && reads_verus {
            found.push(("relaxed_ordering", line));
        }
        // vstd's `assume`, `admit` and `Tracked::assume_new`, however they are written or called (`assume_(..)` is
        // the prelude's export of `assume`, and `()..admit()` a range that calls it), but not a definition of the same
        // name. They count in every file: one that names neither vstd nor `verus!` still reaches the verifier through
        // another file's macro. A method of the same name (`x.admit()`) counts where the verifier reads the file.
        let definition = i > 0 && is(tokens, i - 1, "fn");
        let range = i > 1 && is(tokens, i - 1, ".") && is(tokens, i - 2, ".");
        let method = i > 0 && is(tokens, i - 1, ".") && !range && !reads_verus;
        let pattern = match word {
            "assume" | "assume_" => Some("assume"),
            "admit" => Some("admit"),
            _ if word.starts_with("assume_new") => Some("assume_new"),
            _ => None,
        };
        if let Some(pattern) = pattern.filter(|_| !definition && !method) {
            found.push((pattern, line));
        }
        // A function that makes entry tokens from nothing, called or taken as a value (`(conjure_entries)(..)`): each
        // use hands a proof entries it never counted in.
        if word == "conjure_entries" && !definition {
            found.push(("conjure_entries", line));
        }
        // Code that only Verus or only a plain build compiles: each `verus_keep_ghost` and `feature = "verus"`, in a
        // `cfg`, `cfg_attr` or `cfg!`. What only the plain build compiles is checked by `cfg_problems`
        // and listed by its header; the count keeps a new gate from slipping in unseen.
        if matches!(
            word,
            "verus_keep_ghost" | "verus_keep_ghost_body" | "@verus"
        ) {
            found.push(("verus_cfg", line));
        }
        if word == "axiom" && is(tokens, i + 1, "fn") {
            found.push(("axiom", line));
        }
        // `ViewSeen::new()` and the qualified form `<ViewSeen>::new()`.
        let path = if is(tokens, i + 1, ">") { i + 2 } else { i + 1 };
        if matches!(word, "ViewSeen" | "ReleaseViewSeen" | "AcquireViewSeen")
            && is(tokens, path, "::")
            && is(tokens, path + 1, "new")
        {
            found.push(("view_new", line));
        }
        if is_objective_impl(tokens, i, &objective) {
            found.push(("objective_impl", line));
        }
    }
    found
}

/// `Objective` and the names a `use ... as` gives it, so a renamed impl is still counted.
fn objective_names(tokens: &[Token]) -> BTreeSet<&str> {
    let mut names = BTreeSet::from(["Objective"]);
    for i in 0..tokens.len() {
        if is(tokens, i, "Objective")
            && is(tokens, i + 1, "as")
            && let Some(alias) = tokens.get(i + 2)
        {
            names.insert(alias.text.as_str());
        }
    }
    names
}

/// Whether token `i` is the trait of a positive `Objective` impl (`Objective for`, not `!Objective for`).
fn is_objective_impl(tokens: &[Token], i: usize, names: &BTreeSet<&str>) -> bool {
    names.contains(tokens[i].text.as_str())
        && is(tokens, i + 1, "for")
        && !(i > 0 && is(tokens, i - 1, "!"))
}

/// The pattern under which the scan counts each `Objective` impl by the type it is for, so that swapping the type of
/// an impl for another (the count per file unchanged) still fails.
const OBJECTIVE_FOR: &str = "objective_for";

/// The type of each `Objective` impl in a file: its tokens joined by spaces, from after `for` to `{` or `where`.
fn objective_types(tokens: &[Token]) -> Vec<String> {
    let names = objective_names(tokens);
    (0..tokens.len())
        .filter(|&i| is_objective_impl(tokens, i, &names))
        .map(|i| {
            tokens[i + 2..]
                .iter()
                .take_while(|t| t.text != "{" && t.text != "where")
                .map(|t| t.text.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect()
}

/// The names that only `euhedral-weak-memory` may use or write. (`vstd::atomic` has the sequentially consistent atomics.)
const BANNED_NAMES: &[&str] = &[
    "AtomicInvariant",
    "atomic_ghost",
    "atomic_with_ghost",
    "struct_with_invariants",
    "LocalInvariant",
    "open_local_invariant",
];

/// The `vstd` paths that code outside the layer may name; any other path (also by a brace group, a glob, an `as` or a
/// bare `vstd`) is a problem, so a new vstd name stays out until the list gains it.
const ALLOWED_VSTD: &[&str] = &[
    "vstd::cell::CellId",
    "vstd::invariant::InvariantPredicate",
    "vstd::invariant::OpenInvariantCredit",
    "vstd::multiset::Multiset",
    "vstd::multiset::group_multiset_axioms",
    "vstd::open_atomic_invariant",
    "vstd::open_atomic_invariant_in_proof",
    "vstd::predicate::Predicate",
    "vstd::prelude::*",
    "vstd::resource::Loc",
    "vstd::resource::ghost_var::GhostVar",
    "vstd::tokens::InstanceId",
    "vstd::wrapping::i64_specs::wrapping_add",
    "vstd::wrapping::i64_specs::wrapping_sub",
];

/// Reads the path tree that follows `prefix::` from `at` (an identifier, a `*` or a `{..}` group), pushing every full
/// path it names. Returns the index after it.
fn path_tree(tokens: &[Token], at: usize, prefix: &str, out: &mut Vec<String>) -> usize {
    if is(tokens, at, "{") {
        let mut i = at + 1;
        while i < tokens.len() && !is(tokens, i, "}") {
            i = path_tree(tokens, i, prefix, out);
            if is(tokens, i, ",") {
                i += 1;
            }
        }
        return i + 1;
    }
    if is(tokens, at, "*") {
        out.push(format!("{prefix}::*"));
        return at + 1;
    }
    let Some(name) = tokens
        .get(at)
        .filter(|t| t.text.chars().next().is_some_and(is_ident_start))
    else {
        out.push(prefix.to_owned());
        return at;
    };
    let path = format!("{prefix}::{}", name.text);
    if is(tokens, at + 1, "::") {
        return path_tree(tokens, at + 2, &path, out);
    }
    out.push(path);
    at + 1
}

/// The `vstd` paths named at `at` (empty when the token is not `vstd`).
fn vstd_paths(tokens: &[Token], at: usize) -> Vec<String> {
    let mut out = Vec::new();
    if is(tokens, at, "vstd") && !(at > 0 && is(tokens, at - 1, ".")) {
        if is(tokens, at + 1, "::") {
            path_tree(tokens, at + 2, "vstd", &mut out);
        } else {
            out.push("vstd".to_owned());
        }
    }
    out
}

/// vstd's macros that open an invariant. Outside the weak-memory crate they may open only an objective one, whose
/// invariant is reached through `inner()`.
const OPENERS: &[&str] = &["open_atomic_invariant", "open_atomic_invariant_in_proof"];

/// Whether the invariant opened by the macro call at `at` is written `<expr>.inner() => ..` (after the credit's
/// `credit =>` in `open_atomic_invariant_in_proof!`).
fn opens_through_inner(tokens: &[Token], at: usize) -> bool {
    if !(is(tokens, at + 1, "!") && is(tokens, at + 2, "(")) {
        return false;
    }
    let mut arrows =
        (at + 3..tokens.len()).filter(|i| is(tokens, *i, "=") && is(tokens, i + 1, ">"));
    if is(tokens, at, "open_atomic_invariant_in_proof") {
        arrows.next();
    }
    let Some(arrow) = arrows.next() else {
        return false;
    };
    arrow >= 4
        && is(tokens, arrow - 1, ")")
        && is(tokens, arrow - 2, "(")
        && is(tokens, arrow - 3, "inner")
        && is(tokens, arrow - 4, ".")
}

/// A problem found outside the weak-memory crate: (what, line).
fn outside_problems(tokens: &[Token]) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let word = token.text.as_str();
        let line = token.line;
        if BANNED_NAMES.contains(&word) {
            found.push((format!("uses the banned name `{word}`"), line));
        }
        for path in vstd_paths(tokens, i) {
            if !ALLOWED_VSTD.contains(&path.as_str()) {
                found.push((
                    format!("names the vstd path `{path}`, which is not allowed"),
                    line,
                ));
            }
        }
        if word == "inner" && i > 0 && is(tokens, i - 1, "fn") {
            found.push((
                "writes an `inner` function, which only the layer may".to_owned(),
                line,
            ));
        }
        if word.starts_with("PAtomicU") || word.starts_with("PAtomicI") || word == "PAtomicBool" {
            found.push((
                format!("uses vstd's sequentially consistent atomic `{word}`"),
                line,
            ));
        }
        if OPENERS.contains(&word) && is(tokens, i + 1, "!") && !opens_through_inner(tokens, i) {
            found.push((
                format!("opens an invariant other than through `inner()`: `{word}`"),
                line,
            ));
        }
        if word == "Objective" && is(tokens, i + 1, "for") {
            found.push(("writes an `Objective` impl by hand".to_owned(), line));
        }
        if matches!(word, "struct" | "enum" | "type") {
            let Some(body) = item_body(tokens, i) else {
                continue;
            };
            if let Some(view) = body.iter().find(|t| {
                matches!(
                    t.text.as_str(),
                    "ViewSeen" | "ReleaseViewSeen" | "AcquireViewSeen"
                )
            }) {
                found.push((format!("holds a `{}` in a {word}", view.text), line));
            }
        }
    }
    found
}

/// The tokens of the body of the `struct`, `enum` or `type` at `at`: what follows the name up to the closing brace or
/// parenthesis, or to the `;` of an alias.
fn item_body(tokens: &[Token], at: usize) -> Option<&[Token]> {
    let name = tokens.get(at + 1)?;
    if !name.text.chars().next().is_some_and(is_ident_start) {
        return None;
    }
    let keyword = tokens[at].text.as_str();
    let mut angle = 0_i32;
    let mut i = at + 2;
    while i < tokens.len() {
        match tokens[i].text.as_str() {
            "<" => angle += 1,
            ">" => angle -= 1,
            "=" if keyword == "type" && angle == 0 => {
                let end = tokens[i..].iter().position(|t| t.text == ";")?;
                return Some(&tokens[i..i + end]);
            }
            "{" | "(" if angle <= 0 && keyword != "type" => {
                let (open, close) = if tokens[i].text == "{" {
                    ("{", "}")
                } else {
                    ("(", ")")
                };
                let mut depth = 0;
                for (k, t) in tokens[i..].iter().enumerate() {
                    depth += i32::from(t.text == open) - i32::from(t.text == close);
                    if depth == 0 {
                        return Some(&tokens[i..i + k]);
                    }
                }
                return None;
            }
            ";" => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

/// One entry of `tests/verus-trusted.toml`.
#[derive(Debug, Default, Clone, PartialEq)]
struct Entry {
    file: String,
    pattern: String,
    count: usize,
    items: String,
    reason: String,
    test: String,
}

/// The hash pinned for a vendored file.
#[derive(Debug, Default, Clone, PartialEq)]
struct Pin {
    file: String,
    sha256: String,
}

#[derive(Debug, Default)]
struct Manifest {
    trusted: Vec<Entry>,
    vendored: Vec<Pin>,
    crates: Vec<Class>,
    files: Vec<Class>,
}

/// The text of a one-line TOML string: `"..."` (with no escapes), or the literal `'...'` or `'''...'''`, which a
/// pinned source line holding a `"` (or a `'` too) needs.
fn unquote(value: &str) -> Option<&str> {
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

/// Reads the manifest: `[[trusted]]`, `[[plain_only]]`, `[[objective_for]]`, `[[cfg]]`, `[[macro_rules]]`,
/// `[[macro_call]]` and `[[vendored]]` tables of `key = "text"` and `count = N` lines, and nothing else. Each table but
/// `[[trusted]]` and `[[vendored]]` (`file`, `item`, `count`, `reason`) lists an item by its header (an item only a
/// plain build compiles; the type of an `Objective` impl; a cfg, `macro_rules!` or macro call of a file Verus reads),
/// as the entry of pattern `<table> <header>`.
fn parse_manifest(text: &str) -> Result<Manifest, String> {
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
                || DIVERGENCE.contains(&name))
        {
            header = [PLAIN_ONLY, OBJECTIVE_FOR]
                .iter()
                .chain(DIVERGENCE)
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

/// SHA-256 of `data`, as lowercase hex.
fn sha256(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let mut padded = data.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in padded.chunks(64) {
        let mut w = [0_u32; 64];
        for (i, word) in block.chunks(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7]
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [
                t1.wrapping_add(t2),
                v[0],
                v[1],
                v[2],
                v[3].wrapping_add(t1),
                v[4],
                v[5],
                v[6],
            ];
        }
        for (a, b) in h.iter_mut().zip(v) {
            *a = a.wrapping_add(b);
        }
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

/// What is wrong with the pinned hashes against the files: (path, text).
fn pin_problems(pins: &[Pin], files: &[(String, String)]) -> Vec<String> {
    let mut problems = Vec::new();
    for pin in pins {
        match files.iter().find(|(path, _)| *path == pin.file) {
            None => problems.push(format!("{}: pinned but not found", pin.file)),
            Some((_, text)) => {
                // Line endings do not count: a checkout may turn them into CRLF.
                let actual = sha256(text.replace("\r\n", "\n").as_bytes());
                if actual != pin.sha256 {
                    problems.push(format!(
                        "{}: A8: the hash is {actual} but the manifest pins {}; a vendored file changed, so a reviewer must read the change",
                        pin.file, pin.sha256
                    ));
                }
            }
        }
    }
    problems
}

/// The axiom a manifest pattern counts for: A6 pins the items Verus does not verify, A7 the items only a plain build
/// compiles, and A8 counts the trusted base.
fn axiom_of(pattern: &str) -> &'static str {
    match pattern.split(' ').next() {
        Some(UNVERIFIED | MACRO_RULES) => "A6",
        Some(PLAIN_ONLY) => "A7",
        _ => "A8",
    }
}

/// What is wrong with the manifest against the uses found: (file, pattern) -> count.
fn manifest_problems(entries: &[Entry], uses: &BTreeMap<(String, String), usize>) -> Vec<String> {
    let mut problems = Vec::new();
    let mut listed: BTreeMap<(String, String), usize> = BTreeMap::new();
    for e in entries {
        let key = (e.file.clone(), e.pattern.clone());
        let plain = [PLAIN_ONLY, OBJECTIVE_FOR]
            .iter()
            .chain(DIVERGENCE)
            .any(|kind| e.pattern.starts_with(&format!("{kind} ")));
        // A macro call is pinned by its path alone; what it can do is in its definition or its crate.
        let call = e.pattern.starts_with(&format!("{MACRO_CALL} "));
        if !plain && !TRUST_PATTERNS.contains(&e.pattern.as_str()) {
            problems.push(format!("{}: unknown pattern `{}`", e.file, e.pattern));
        }
        for (name, value) in [
            ("items", &e.items),
            ("reason", &e.reason),
            ("test", &e.test),
        ] {
            if value.trim().is_empty()
                && !(plain && name != "reason")
                && !(call && name == "reason")
            {
                problems.push(format!("{} `{}`: no {name}", e.file, e.pattern));
            }
        }
        if e.count == 0 {
            problems.push(format!("{} `{}`: a count of zero", e.file, e.pattern));
        }
        if listed.insert(key, e.count).is_some() {
            problems.push(format!("{} `{}`: listed twice", e.file, e.pattern));
        }
    }
    for ((file, pattern), count) in uses {
        let axiom = axiom_of(pattern);
        match listed.get(&(file.clone(), pattern.clone())) {
            None => problems.push(format!(
                "{file}: {axiom}: {count} use(s) of `{pattern}` are not in tests/verus-trusted.toml"
            )),
            Some(n) if n != count => {
                problems.push(format!(
                    "{file}: {axiom}: `{pattern}` is used {count} time(s) but listed {n}"
                ));
            }
            Some(_) => {}
        }
    }
    for (file, pattern) in listed.keys() {
        if !uses.contains_key(&(file.clone(), pattern.clone())) {
            let axiom = axiom_of(pattern);
            problems.push(format!(
                "{file}: {axiom}: `{pattern}` is listed but no longer used"
            ));
        }
    }
    problems
}

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The member names listed in the workspace manifest's `members = [...]`.
fn members() -> Vec<String> {
    let text = fs::read_to_string(workspace().join("Cargo.toml")).unwrap();
    let start = text.find("members").expect("a members list");
    let open = start + text[start..].find('[').expect("a members list");
    let close = open + text[open..].find(']').expect("a closed members list");
    text[open + 1..close]
        .split(',')
        .map(|m| m.trim().trim_matches('"').to_owned())
        .filter(|m| !m.is_empty())
        .collect()
}

/// The directories the scan does not read, by path from the workspace root: the probe cases, which Verus must reject or
/// checks with `--no-cheating`.
/// Nothing else is skipped, whatever its name.
const SKIPPED_DIRS: &[&str] = &[
    "euhedral-weak-memory/probes",
    "euhedral-data-structures/probes",
];

fn is_skipped(relative: &str) -> bool {
    SKIPPED_DIRS.contains(&relative)
}

/// Every `.rs` file under `dir`, whose path from the workspace root is `relative`. A directory that cannot be read is an
/// error, so the scan never passes by missing a place.
fn collect(dir: &Path, relative: &str, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("cannot read {relative}: {e}"))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read an entry of {relative}: {e}"))?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        let child = format!("{relative}/{name}");
        let metadata = fs::metadata(&path).map_err(|e| format!("cannot read {child}: {e}"))?;
        if metadata.is_dir() {
            if !is_skipped(&child) {
                collect(&path, &child, found)?;
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            found.push(path);
        }
    }
    Ok(())
}

const LAYER: &str = "euhedral-weak-memory/src/";

/// Every source file of every member: (path relative to the workspace, text).
fn sources() -> Vec<(String, String)> {
    let root = workspace();
    let mut out = Vec::new();
    // The tests at the root of the workspace are read too: members include them.
    let mut members = members();
    members.push("tests".to_owned());
    for member in members {
        let mut files = Vec::new();
        collect(&root.join(&member), &member, &mut files).unwrap();
        files.sort();
        for file in files {
            let name = format!(
                "{member}/{}",
                file.strip_prefix(root.join(&member)).unwrap().display()
            );
            let name = name.replace('\\', "/");
            out.push((name, fs::read_to_string(&file).unwrap()));
        }
    }
    out
}

/// Where a Cargo manifest gives cargo-verus a setting other than `verify = true`. cargo-verus reads its settings from the
/// `[package.metadata.verus]` and `[workspace.metadata.verus]` tables; one of them, `trusted_crates`, builds the crates
/// it names without verifying them, so any other key, a subtable or a `verus` key written inline is refused.
fn verus_metadata_problems(path: &str, text: &str) -> Vec<String> {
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

/// The Cargo manifests cargo-verus reads when it verifies the workspace: the workspace's and each member's. (A probe
/// suite is a workspace of its own whose cases are its only root, and cargo-verus refuses to trust a root.)
fn manifests() -> Vec<(String, String)> {
    let root = workspace();
    let mut dirs = vec![String::new()];
    dirs.extend(members().into_iter().map(|m| format!("{m}/")));
    dirs.into_iter()
        .map(|d| {
            let path = format!("{d}Cargo.toml");
            let text = fs::read_to_string(root.join(&path)).unwrap();
            (path, text)
        })
        .collect()
}

/// `target` joined to the directory of `file`, with `.` and `..` folded, as a path from the workspace root. `None` when
/// it leaves the workspace.
fn resolve(file: &str, target: &str) -> Option<String> {
    let mut parts: Vec<&str> = file.split('/').collect();
    parts.pop();
    let target = target.replace('\\', "/");
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    Some(parts.join("/"))
}

/// Where a file takes source from another file (`#[path = ".."]`, `include!(".."`) and the target is not a source file
/// the scan reads: the code in it would go unread.
fn source_problems(file: &str, tokens: &[Token], known: &[&str]) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    for token in tokens {
        let Some(target) = token.text.strip_prefix('"') else {
            continue;
        };
        let reads = resolve(file, target)
            .is_some_and(|p| p.ends_with(".rs") && known.contains(&p.as_str()));
        if !reads {
            found.push((
                format!("takes source from `{target}`, which the scan does not read"),
                token.line,
            ));
        }
    }
    found
}

/// The tokens from the bracket at `at` to its matching close; to the end when it has none, so an unbalanced body is
/// read whole.
fn group(tokens: &[Token], at: usize) -> &[Token] {
    let mut depth = 0_i32;
    for (k, t) in tokens.iter().enumerate().skip(at) {
        match t.text.as_str() {
            "{" | "(" | "[" => depth += 1,
            "}" | ")" | "]" => depth -= 1,
            _ => {}
        }
        if depth <= 0 {
            return &tokens[at..=k];
        }
    }
    &tokens[at.min(tokens.len())..]
}

/// The names that reach `verus!` in any of the files: `verus` itself, every `macro_rules!` whose body names one of
/// them, and every `as` alias of one. A file that names one is read by the verifier, also when the macro that
/// expands to `verus!` is defined in another file.
fn verus_names(files: &[Vec<Token>]) -> BTreeSet<String> {
    let mut names = BTreeSet::from(["verus".to_owned()]);
    loop {
        let before = names.len();
        for tokens in files {
            for i in 0..tokens.len() {
                if is(tokens, i, "macro_rules") && is(tokens, i + 1, "!") {
                    let body = group(tokens, i + 3);
                    if body.iter().any(|t| names.contains(&t.text)) {
                        names.insert(tokens[i + 2].text.clone());
                    }
                }
                if names.contains(&tokens[i].text)
                    && is(tokens, i + 1, "as")
                    && let Some(alias) = tokens.get(i + 2)
                {
                    names.insert(alias.text.clone());
                }
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

/// Findings, each with the line it is on.
type Lines = Vec<(String, usize)>;

/// The pattern under which the scan counts an item that only a plain build compiles, by its header.
const PLAIN_ONLY: &str = "plain_only";

/// Whether a cfg predicate (the tokens of its group) names Verus: `verus_keep_ghost`, `verus_keep_ghost_body` (set
/// while Verus checks bodies, not while it compiles them) or `feature = "verus"`.
fn names_verus(predicate: &[Token]) -> bool {
    predicate.iter().any(|t| {
        matches!(
            t.text.as_str(),
            "verus_keep_ghost" | "verus_keep_ghost_body" | "@verus"
        )
    })
}

/// Whether a cfg predicate holds a `not(..)` of Verus: the plain build compiles what it gates and Verus does not.
fn negates_verus(predicate: &[Token]) -> bool {
    (0..predicate.len()).any(|k| {
        predicate[k].text == "not"
            && is(predicate, k + 1, "(")
            && names_verus(group(predicate, k + 1))
    })
}

/// Whether the tokens are only `type X = ();` aliases and modules of them.
fn only_unit_aliases(body: &[Token]) -> bool {
    let mut k = 0;
    while k < body.len() {
        while is(body, k, "#") {
            k += 1 + group(body, k + 1).len();
        }
        if is(body, k, "pub") {
            k += 1;
            if is(body, k, "(") {
                k += group(body, k).len();
            }
        }
        if is(body, k, "type")
            && ["=", "(", ")", ";"]
                .iter()
                .enumerate()
                .all(|(d, t)| is(body, k + 2 + d, t))
        {
            k += 6;
        } else if is(body, k, "mod") && is(body, k + 2, "{") {
            let inner = group(body, k + 2);
            if !only_unit_aliases(&inner[1..inner.len() - 1]) {
                return false;
            }
            k += 2 + inner.len();
        } else {
            return k >= body.len();
        }
    }
    true
}

/// What a file gates on Verus so that a plain build would run code Verus never checked.
///
/// Returns the problems, which no manifest entry can allow, and the header of each item only a plain build compiles,
/// which the manifest must list by file and header (a `[[plain_only]]` table). Refused outright: `cfg!` of Verus, a
/// `cfg_attr` that applies only in a plain build, a whole file only a plain build compiles, a `fn` anywhere in an item
/// under a negated Verus cfg (a plain-only function, method or closure has no proof whatever file holds its verified
/// twin, so none is allowed rather than matching twins), a module under one that holds anything but `type X = ();`
/// aliases, an impl or a trait under one whose body is not empty, and any item but a `use`, a module, an impl, a trait
/// or a macro call. So what such an item holds is fixed by these rules, and its manifest pin needs no hash.
fn cfg_problems(tokens: &[Token]) -> (Lines, Lines) {
    let mut found = Vec::new();
    let mut plain_only = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if is(tokens, at, "cfg") && is(tokens, at + 1, "!") && names_verus(group(tokens, at + 2)) {
            found.push((
                "`cfg!` of Verus: a plain build and Verus would run different code".to_owned(),
                line,
            ));
        }
        if !is(tokens, at, "#") {
            continue;
        }
        let inner = is(tokens, at + 1, "!");
        let bracket = at + 1 + usize::from(inner);
        let attribute = group(tokens, bracket);
        if !is(tokens, bracket, "[") || !negates_verus(attribute) {
            continue;
        }
        if is(attribute, 1, "cfg_attr") {
            found.push((
                "a `cfg_attr` that only a plain build applies".to_owned(),
                line,
            ));
            continue;
        }
        if !is(attribute, 1, "cfg") {
            continue;
        }
        if inner {
            found.push(("a file that only a plain build compiles".to_owned(), line));
            continue;
        }
        let mut k = bracket + attribute.len();
        while is(tokens, k, "#") {
            k += 1 + group(tokens, k + 1).len();
        }
        if is(tokens, k, "pub") {
            k += 1;
            if is(tokens, k, "(") {
                k += group(tokens, k).len();
            }
        }
        let start = k;
        while ["unsafe", "async", "extern", "default"]
            .iter()
            .any(|q| is(tokens, k, q))
        {
            k += 1;
        }
        let kind = tokens.get(k).map_or("", |t| t.text.as_str());
        let end = (k..tokens.len())
            .find(|e| matches!(tokens[*e].text.as_str(), ";" | "{"))
            .unwrap_or(tokens.len());
        let item = if is(tokens, end, "{") {
            &tokens[k..end + group(tokens, end).len()]
        } else {
            &tokens[k..end.min(tokens.len())]
        };
        let header = tokens[start..end.min(tokens.len())]
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        let macro_call = is(tokens, k + 1, "!") && kind.starts_with(is_ident_start);
        let refused = if item.iter().any(|t| t.text == "fn") {
            Some(format!(
                "`{header}`, which defines a function: a plain build would run code Verus never checked"
            ))
        } else if kind == "mod"
            && !(is(item, 2, "{") && only_unit_aliases(&item[3..item.len() - 1]))
        {
            Some(format!(
                "`{header}`, a module that holds more than `type X = ();` aliases"
            ))
        } else if matches!(kind, "impl" | "trait")
            && !(is(tokens, end, "{") && is(tokens, end + 1, "}"))
        {
            Some(format!("`{header}`, whose body is not empty"))
        } else if !(macro_call || matches!(kind, "use" | "mod" | "impl" | "trait")) {
            Some(format!(
                "`{header}`, which is neither a `use`, a module of aliases, an impl, a trait nor a macro call"
            ))
        } else {
            None
        };
        match refused {
            Some(what) => found.push((format!("a negated Verus cfg on {what}"), line)),
            None => plain_only.push((header, line)),
        }
    }
    (found, plain_only)
}

/// The tables of the build-divergence allow-list: each cfg, `cfg!` and `macro_rules!` and each macro call of a file
/// Verus reads, by its header.
const CFG: &str = "cfg";
const MACRO_RULES: &str = "macro_rules";
const MACRO_CALL: &str = "macro_call";
const UNVERIFIED: &str = "unverified";
const DIVERGENCE: &[&str] = &[CFG, MACRO_RULES, MACRO_CALL, UNVERIFIED];

/// Words that can stand before `!` without calling a macro (`if !(..)`).
const KEYWORDS: &[&str] = &[
    "if", "while", "match", "return", "in", "let", "else", "break", "yield", "as", "mut", "move",
];

/// The source lines `first..=last` (from 1), with each run of whitespace made one space.
fn source_lines(text: &str, first: usize, last: usize) -> String {
    let lines: Vec<&str> = text
        .lines()
        .skip(first - 1)
        .take(last + 1 - first)
        .collect();
    lines
        .join(" ")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// Words that start an item.
const ITEM_WORDS: &[&str] = &[
    "fn",
    "struct",
    "enum",
    "union",
    "impl",
    "trait",
    "mod",
    "use",
    "static",
    "const",
    "type",
    "unsafe",
    "extern",
    "async",
    "macro_rules",
];

/// Words that may stand between an item's visibility and `fn`, and that may start the item after a function.
const FN_WORDS: &[&str] = &[
    "const",
    "async",
    "unsafe",
    "extern",
    "default",
    "open",
    "closed",
    "spec",
    "proof",
    "exec",
    "broadcast",
    "uninterp",
    "axiom",
    "tracked",
    "ghost",
];

/// The end of the header of what starts at `at` (after its attributes): for a function, the brace that opens its
/// body (a `requires` or `ensures` clause may hold a block before it) or its `;`; for another item, its first `{` or
/// `;`; for a field, an argument or a statement, its first `{`, `;`, `,` or `}` outside parentheses and brackets.
fn item_header(tokens: &[Token], at: usize) -> usize {
    let mut k = at;
    while is(tokens, k, "#") {
        k += 1 + group(tokens, k + 1).len();
    }
    let mut word = k;
    if is(tokens, word, "pub") {
        word += 1;
        if is(tokens, word, "(") {
            word += group(tokens, word).len();
        }
    }
    let item = tokens
        .get(word)
        .is_some_and(|t| ITEM_WORDS.contains(&t.text.as_str()))
        || (is(tokens, word + 1, "!") && is(tokens, word + 2, "("));
    let mut name = word;
    while tokens
        .get(name)
        .is_some_and(|t| FN_WORDS.contains(&t.text.as_str()))
    {
        name += 1;
        if is(tokens, name, "(") {
            name += group(tokens, name).len();
        }
    }
    if is(tokens, name, "fn") {
        return function_body(tokens, name);
    }
    let mut depth = 0_i32;
    (k..tokens.len())
        .find(|e| {
            let text = tokens[*e].text.as_str();
            match text {
                "(" | "[" => depth += 1,
                ")" | "]" => depth -= 1,
                _ => {}
            }
            if item {
                matches!(text, ";" | "{")
            } else {
                depth <= 0 && matches!(text, ";" | "{" | "," | "}")
            }
        })
        .unwrap_or(tokens.len().saturating_sub(1))
}

/// The brace that opens the body of the function whose `fn` is at `at`, or its `;`: the first brace group outside
/// parentheses that the end of the file, a `}`, an attribute or the start of an item follows (a block in a clause is
/// followed by more of the clause); the last such group when none is.
fn function_body(tokens: &[Token], at: usize) -> usize {
    let mut k = at;
    let mut last = None;
    while k < tokens.len() {
        match tokens[k].text.as_str() {
            "(" | "[" => k += group(tokens, k).len(),
            ";" => return k,
            "}" => break,
            "{" => {
                let after = k + group(tokens, k).len();
                let next = tokens.get(after).map_or("}", |t| t.text.as_str());
                let item = ITEM_WORDS.contains(&next)
                    || FN_WORDS.contains(&next)
                    || matches!(next, "}" | "#" | "pub")
                    || is(tokens, after + 1, "!");
                if item {
                    return k;
                }
                last = Some(k);
                k = after;
            }
            _ => k += 1,
        }
    }
    last.unwrap_or(tokens.len().saturating_sub(1))
}

/// The index of the last token of the item whose header ends at `end` (its body's closing brace, or its `;`).
fn item_end(tokens: &[Token], end: usize) -> usize {
    if is(tokens, end, "{") {
        end + group(tokens, end).len().max(1) - 1
    } else {
        end
    }
}

/// The source lines of the innermost function around token `at` (`at`'s own line when it is in none).
fn enclosing_function(tokens: &[Token], at: usize) -> (usize, usize) {
    let mut found = (tokens[at].line, tokens[at].line);
    for k in (0..at).filter(|k| is(tokens, *k, "fn")) {
        let Some(open) = (k..tokens.len()).find(|e| matches!(tokens[*e].text.as_str(), ";" | "{"))
        else {
            continue;
        };
        let close = item_end(tokens, open);
        if open < at && at < close {
            found = (tokens[k].line, tokens[close].line);
        }
    }
    found
}

/// What can make a plain build and Verus compile different code in a file Verus reads, so the manifest lists it.
///
/// Returns the problems, which no manifest entry can allow, and each header to pin: a `cfg` or `cfg_attr` attribute,
/// by its source lines through the header of the item it is on and the SHA-256 of the whole item (of the whole file
/// for an inner attribute), so a changed body shows, except for a `use`, a module, an impl or a trait under a negated
/// Verus cfg, whose whole text `cfg_problems` fixes; a `cfg!`, by the source lines it is on and the SHA-256 of the
/// function around it; a `macro_rules!`, by its name and the SHA-256 of its source lines; and a macro call, by its
/// path. Refused: a `cfg_attr` that sets a `path` or a `cfg`, which would swap a module's file or gate an item away from
/// what its header shows.
fn divergence_pins(text: &str, tokens: &[Token]) -> (Lines, Lines) {
    let mut found = Vec::new();
    let mut pins = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if is(tokens, at, "#") {
            let bracket = at + 1 + usize::from(is(tokens, at + 1, "!"));
            let attribute = group(tokens, bracket);
            let name = attribute.get(1).map_or("", |t| t.text.as_str());
            if !is(tokens, bracket, "[") || !matches!(name, "cfg" | "cfg_attr") {
                continue;
            }
            if name == "cfg_attr" {
                let inside = group(attribute, 2);
                let mut depth = 0_i32;
                let payload = inside.iter().position(|t| {
                    match t.text.as_str() {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth -= 1,
                        _ => {}
                    }
                    depth == 1 && t.text == ","
                });
                if let Some(comma) = payload
                    && inside[comma..]
                        .iter()
                        .any(|t| t.text == "path" || t.text == "cfg")
                {
                    found.push((
                        "a `cfg_attr` that sets a `path` or a `cfg`: the item would not be what its header shows"
                            .to_owned(),
                        line,
                    ));
                    continue;
                }
            }
            let (header, body) = if bracket > at + 1 {
                let end = bracket + attribute.len() - 1;
                (
                    tokens.get(end).map_or(line, |t| t.line),
                    sha256(text.as_bytes()),
                )
            } else {
                let end = item_header(tokens, bracket + attribute.len());
                let last = tokens.get(item_end(tokens, end)).map_or(line, |t| t.line);
                (
                    tokens.get(end).map_or(line, |t| t.line),
                    sha256(source_lines(text, line, last).as_bytes()),
                )
            };
            let lines = source_lines(text, line, header);
            let mut word = bracket + attribute.len();
            while is(tokens, word, "#") {
                word += 1 + group(tokens, word + 1).len();
            }
            while ["pub", "unsafe"].iter().any(|q| is(tokens, word, q)) {
                word += 1;
                if is(tokens, word, "(") {
                    word += group(tokens, word).len();
                }
            }
            let fixed = tokens
                .get(word)
                .is_some_and(|t| matches!(t.text.as_str(), "mod" | "use" | "impl" | "trait"));
            let pin = if negates_verus(attribute) && fixed {
                format!("{CFG} {lines}")
            } else {
                format!("{CFG} {lines} {body}")
            };
            pins.push((pin, line));
        } else if is(tokens, at, "cfg") && is(tokens, at + 1, "!") {
            let last = group(tokens, at + 2).last().map_or(line, |t| t.line);
            let (first, end) = enclosing_function(tokens, at);
            let body = sha256(source_lines(text, first, end).as_bytes());
            pins.push((
                format!("{CFG} {} {body}", source_lines(text, line, last)),
                line,
            ));
        } else if is(tokens, at, "macro_rules") && is(tokens, at + 1, "!") {
        } else if let Some(path) = macro_call_path(tokens, at) {
            pins.push((format!("{MACRO_CALL} {}!", path.join("::")), line));
        }
    }
    (found, pins)
}

/// The path of the macro that token `at` calls (`a::b!(..)` at `b`), from its first segment; `None` when `at` calls none.
fn macro_call_path(tokens: &[Token], at: usize) -> Option<Vec<&str>> {
    let call = is(tokens, at + 1, "!")
        && tokens
            .get(at + 2)
            .is_some_and(|t| matches!(t.text.as_str(), "(" | "[" | "{"))
        && tokens[at].text.starts_with(is_ident_start)
        && !KEYWORDS.contains(&tokens[at].text.as_str())
        && !matches!(tokens[at].text.as_str(), "cfg" | "macro_rules");
    if !call {
        return None;
    }
    let mut start = at;
    while start >= 2
        && is(tokens, start - 1, "::")
        && tokens[start - 2].text.starts_with(is_ident_start)
    {
        start -= 2;
    }
    Some(
        tokens[start..=at]
            .iter()
            .step_by(2)
            .map(|t| t.text.as_str())
            .collect(),
    )
}

/// The roots a macro of a file Verus reads may come from: Rust's own crates and Verus's, and the file's crate. Each
/// verified crate is one too, and so is each module the file declares, since the scan reads their sources.
const MACRO_ROOTS: &[&str] = &[
    "std",
    "core",
    "alloc",
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
    "crate",
    "self",
    "super",
];

/// The names the `use` tree at `at` binds after `prefix`, each with the path it names (ending in `*` for a glob).
/// Returns the index after the tree.
fn use_bindings(
    tokens: &[Token],
    at: usize,
    prefix: &[String],
    out: &mut Vec<(Vec<String>, String)>,
) -> usize {
    if is(tokens, at, "::") && prefix.is_empty() {
        return use_bindings(tokens, at + 1, prefix, out);
    }
    if is(tokens, at, "{") {
        let mut i = at + 1;
        while i < tokens.len() && !is(tokens, i, "}") {
            i = use_bindings(tokens, i, prefix, out);
            if is(tokens, i, ",") {
                i += 1;
            }
        }
        return i + 1;
    }
    let mut path = prefix.to_vec();
    if is(tokens, at, "*") {
        path.push("*".to_owned());
        out.push((path, "*".to_owned()));
        return at + 1;
    }
    let Some(name) = tokens
        .get(at)
        .filter(|t| t.text.starts_with(is_ident_start))
    else {
        return at + 1;
    };
    if is(tokens, at + 1, "::") {
        path.push(name.text.clone());
        return use_bindings(tokens, at + 2, &path, out);
    }
    let bound = if name.text == "self" {
        prefix.last().cloned().unwrap_or_default()
    } else {
        name.text.clone()
    };
    if name.text != "self" {
        path.push(name.text.clone());
    }
    if is(tokens, at + 1, "as") {
        let alias = tokens.get(at + 2).map_or(String::new(), |t| t.text.clone());
        out.push((path, alias));
        return at + 3;
    }
    out.push((path, bound));
    at + 1
}

/// The attributes a file Verus reads may name by one segment: Rust's built-in ones (`macro_use` is refused on its
/// own), Verus's, and those
/// `tokenized_state_machine!` reads. Any other is an attribute macro of some crate, which the scan does not read.
const ATTRIBUTES: &[&str] = &[
    "allow",
    "warn",
    "deny",
    "forbid",
    "expect",
    "cfg",
    "cfg_attr",
    "doc",
    "inline",
    "cold",
    "must_use",
    "track_caller",
    "repr",
    "path",
    "macro_export",
    "macro_use",
    "feature",
    "derive",
    "deprecated",
    "non_exhaustive",
    "test",
    "verus_verify",
    "verus_spec",
    "trigger",
    "auto",
    "inductive",
    "invariant",
    "sharding",
];

/// The derives a file Verus reads may name by one segment: Rust's built-in ones.
const DERIVES: &[&str] = &[
    "Clone",
    "Copy",
    "Debug",
    "Default",
    "PartialEq",
    "Eq",
    "Hash",
    "PartialOrd",
    "Ord",
];

/// The tool roots an attribute path of a file Verus reads may start with, beside the macro roots.
const ATTRIBUTE_TOOLS: &[&str] = &["verifier", "clippy", "rustfmt"];

/// The path at `at` (`a::b::c`) and the token after it.
fn path_at(tokens: &[Token], mut at: usize) -> (Vec<&str>, usize) {
    let mut path = Vec::new();
    while tokens
        .get(at)
        .is_some_and(|t| t.text.starts_with(is_ident_start))
    {
        path.push(tokens[at].text.as_str());
        if !is(tokens, at + 1, "::") {
            return (path, at + 1);
        }
        at += 2;
    }
    (path, at)
}

/// The token ranges between the top-level commas of the group that opens at `open`.
fn comma_parts(tokens: &[Token], open: usize) -> Vec<(usize, usize)> {
    let end = open + group(tokens, open).len() - 1;
    let (mut parts, mut from, mut depth) = (Vec::new(), open + 1, 0_i32);
    for (k, token) in tokens.iter().enumerate().take(end).skip(open + 1) {
        match token.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "," if depth == 0 => {
                parts.push((from, k));
                from = k + 1;
            }
            _ => {}
        }
    }
    if from < end {
        parts.push((from, end));
    }
    parts
}

/// The attributes, and separately the derives, the attribute at `at` (`#[..]` or `#![..]`) names, with those a
/// `cfg_attr` in it applies.
fn attribute_names<'a>(
    tokens: &'a [Token],
    at: usize,
    names: &mut Vec<Vec<&'a str>>,
    derives: &mut Vec<Vec<&'a str>>,
) {
    fn named<'a>(
        tokens: &'a [Token],
        at: usize,
        names: &mut Vec<Vec<&'a str>>,
        derives: &mut Vec<Vec<&'a str>>,
    ) {
        let (path, after) = path_at(tokens, at);
        if path.is_empty() {
            return;
        }
        let open = is(tokens, after, "(");
        if open && path == ["cfg_attr"] {
            for (from, _) in comma_parts(tokens, after).into_iter().skip(1) {
                named(tokens, from, names, derives);
            }
        } else if open && path == ["derive"] {
            derives.extend(
                comma_parts(tokens, after)
                    .into_iter()
                    .map(|(from, _)| path_at(tokens, from).0),
            );
        }
        names.push(path);
    }
    let open = if is(tokens, at + 1, "!") {
        at + 2
    } else {
        at + 1
    };
    if is(tokens, at, "#") && is(tokens, open, "[") {
        named(tokens, open + 1, names, derives);
    }
}

/// Where the macros of the files Verus reads come from, so none of them is a macro the scan does not read under a name
/// it trusts: each must be Rust's, Verus's, or one a verified crate defines (and the divergence scan pins). Refused in
/// those files: `#[macro_use]`; a `use` that binds a name some of them call as a macro under another name; a glob
/// import, a `use` of a name called as a macro, or a macro called by path, from any other root; and an attribute or a
/// derive by one segment that is not a built-in one (`ATTRIBUTES`, `DERIVES`), or by a path from any other root.
fn macro_origin_problems(files: &[(String, String)], verified: &[String]) -> Vec<String> {
    let read: Vec<(&String, Vec<Token>)> = files
        .iter()
        .filter(|(path, _)| {
            verified
                .iter()
                .any(|c| path.starts_with(&format!("{c}/src/")))
        })
        .map(|(path, text)| (path, tokens(text)))
        .collect();
    let mut called: BTreeSet<&str> = read
        .iter()
        .flat_map(|(_, tokens)| {
            (0..tokens.len()).filter_map(|at| macro_call_path(tokens, at)?.last().copied())
        })
        .collect();
    // An attribute or derive by one segment could be a macro a `use` brought in under that name.
    called.extend(ATTRIBUTES.iter().chain(DERIVES));
    let mut problems = Vec::new();
    for (path, tokens) in &read {
        let mut roots: BTreeSet<String> = MACRO_ROOTS.iter().map(|r| (*r).to_owned()).collect();
        roots.extend(verified.iter().map(|c| c.replace('-', "_")));
        roots.extend(
            (1..tokens.len())
                .filter(|k| is(tokens, k - 1, "mod"))
                .map(|k| tokens[k].text.clone()),
        );
        for at in 0..tokens.len() {
            let line = tokens[at].line;
            if is(tokens, at, "extern") && is(tokens, at + 1, "crate") && is(tokens, at + 3, "as") {
                problems.push(format!(
                    "{path}:{line}: an `extern crate` under another name"
                ));
            }
            if is(tokens, at, "#") && is(tokens, at + 1, "[") && is(tokens, at + 2, "macro_use") {
                problems.push(format!(
                    "{path}:{line}: `#[macro_use]` brings in macros the scan does not read"
                ));
            }
            if is(tokens, at, "use") && !is(tokens, at + 1, "<") {
                let mut bindings = Vec::new();
                use_bindings(tokens, at + 1, &[], &mut bindings);
                for (named, bound) in bindings {
                    let root = named.first().map_or("", String::as_str);
                    if roots.contains(&bound) && named != [bound.clone()] {
                        problems.push(format!(
                            "{path}:{line}: a `use` binds `{bound}`, a root macros may come from, to `{}`",
                            named.join("::")
                        ));
                        continue;
                    }
                    let renamed = named.last().is_some_and(|l| *l != bound) && bound != "*";
                    if renamed && called.contains(bound.as_str()) {
                        problems.push(format!(
                            "{path}:{line}: a `use` binds `{bound}`, a macro name, to `{}`",
                            named.join("::")
                        ));
                    } else if !roots.contains(root)
                        && (bound == "*" || called.contains(bound.as_str()))
                    {
                        problems.push(format!(
                            "{path}:{line}: `use {}` can bring a macro from `{root}`, which the scan does not read",
                            named.join("::")
                        ));
                    }
                }
            }
            let (mut names, mut derives) = (Vec::new(), Vec::new());
            attribute_names(tokens, at, &mut names, &mut derives);
            for (kind, paths, known) in [
                ("attribute", names, ATTRIBUTES),
                ("derive", derives, DERIVES),
            ] {
                for name in paths {
                    let fine = match name.as_slice() {
                        [one] => known.contains(one),
                        [root, ..] => roots.contains(*root) || ATTRIBUTE_TOOLS.contains(root),
                        [] => true,
                    };
                    if !fine {
                        problems.push(format!(
                            "{path}:{line}: the {kind} `{}` is a macro the scan does not read",
                            name.join("::")
                        ));
                    }
                }
            }
            if let Some(call) = macro_call_path(tokens, at)
                && call.len() > 1
                && !roots.contains(call[0])
            {
                problems.push(format!(
                    "{path}:{line}: `{}!` calls a macro from `{}`, which the scan does not read",
                    call.join("::"),
                    call[0]
                ));
            }
        }
    }
    problems
}

/// The crates Verus verifies: the members whose manifest has a `[package.metadata.verus]` table (which may only say
/// `verify = true`).
fn verified_crates(manifests: &[(String, String)]) -> Vec<String> {
    manifests
        .iter()
        .filter(|(_, text)| text.lines().any(|l| l.trim() == "[package.metadata.verus]"))
        .filter_map(|(path, _)| path.strip_suffix("/Cargo.toml").map(str::to_owned))
        .collect()
}

/// What in a verified crate's manifest would let the Verus build and the plain build differ by more than the cfgs the
/// scan pins: a build script (it can set any cfg) and a feature that the `verus` feature turns on (code gated on it
/// would look plain). It may turn on only optional dependencies (`dep:x`) and the `verus` feature of another verified
/// crate (`x/verus`), whose own sources this scan pins.
fn verified_manifest_problems(path: &str, text: &str, verified: &[String]) -> Vec<String> {
    let mut problems = Vec::new();
    let mut table = String::new();
    for (n, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim();
        let flat: String = line.chars().filter(|c| !c.is_whitespace()).collect();
        if flat.starts_with('[') {
            table = flat.trim_matches(|c| c == '[' || c == ']').to_owned();
            continue;
        }
        if table == "package" && (flat.starts_with("build=") || flat.starts_with("links=")) {
            problems.push(format!("{path}:{}: a build script setting `{line}`", n + 1));
        }
        if table == "features" && flat.starts_with("verus=") {
            let list = flat.trim_start_matches("verus=");
            let implied = list
                .trim_matches(|c| c == '[' || c == ']')
                .split(',')
                .filter(|f| !f.is_empty())
                .map(|f| f.trim_matches('"'))
                .any(|f| {
                    let dependency_verus = f
                        .strip_suffix("/verus")
                        .map(|x| x.trim_end_matches('?'))
                        .is_some_and(|x| verified.iter().any(|c| c == x));
                    !(f.starts_with("dep:") || dependency_verus)
                });
            if implied || !list.ends_with(']') {
                problems.push(format!(
                    "{path}:{}: the `verus` feature turns on more than optional dependencies: `{line}`",
                    n + 1
                ));
            }
        }
    }
    problems
}

/// The divergence allow-list over `files`: the problems, and the count of each header per (file, pattern), for the
/// files under `src/` of the `verified` crates (the files Verus reads) and the build script of each.
fn divergence_scan(
    files: &[(String, String)],
    verified: &[String],
) -> (Vec<String>, BTreeMap<(String, String), usize>) {
    let mut problems = Vec::new();
    let mut uses: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (path, text) in files {
        let Some(krate) = verified.iter().find(|c| path.starts_with(&format!("{c}/"))) else {
            continue;
        };
        if *path == format!("{krate}/build.rs") {
            problems.push(format!("{path}: a build script in a crate Verus verifies"));
            continue;
        }
        if !path.starts_with(&format!("{krate}/src/")) {
            continue;
        }
        let tokens = tokens(text);
        let (refused, pins) = divergence_pins(text, &tokens);
        for (what, line) in refused {
            problems.push(format!("{path}:{line}: {what}"));
        }
        for (header, _) in pins {
            *uses.entry((path.clone(), header)).or_default() += 1;
        }
    }
    (problems, uses)
}

// ---- The axioms of proven code (docs/verus/trust-checks.md): each accepts a short allowed set and refuses the rest.

/// The class a `[[crate]]` row may give: proven (every source file is proven), partly (the files `[[file]]` lists as
/// proven are), trusted (its code is taken as it is) or plain (no proof rests on it).
const CRATE_CLASSES: &[&str] = &["proven", "partly", "trusted", "plain"];

/// The class a `[[file]]` row may give: proven, or trusted (pinned by its SHA-256).
const FILE_CLASSES: &[&str] = &["proven", "trusted"];

/// The crates every crate names without a dependency.
const SYSROOT: &[&str] = &["std", "core", "alloc", "proc_macro", "test"];

/// A2: the crates a path in a proven file may start at, beside the proven crates: Rust's core and Verus's crates.
const PATH_ROOTS: &[&str] = &[
    "core",
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
];

/// A3: the macros a proven file may call, beside the `macro_rules!` of proven files: Verus's (with the clauses of
/// `tokenized_state_machine!`) and core's assertions.
const A3_MACROS: &[&str] = &[
    "verus",
    "proof",
    "proof_decl",
    "proof_with",
    "verus_exec_expr",
    "open_atomic_invariant",
    "open_atomic_invariant_in_proof",
    "open_local_invariant",
    "tokenized_state_machine",
    "verus_impl",
    "init",
    "transition",
    "property",
    "debug_assert",
    "unimplemented",
];

/// Verus's clause words, which `!` may follow in a clause (`ensures !x`) without calling a macro.
const CLAUSE_WORDS: &[&str] = &[
    "requires",
    "ensures",
    "recommends",
    "invariant",
    "invariant_except_break",
    "decreases",
    "returns",
    "via",
];

/// A3: the attributes a proven file may name by one segment: Rust's built-in ones that change no code, and Verus's.
const A3_ATTRIBUTES: &[&str] = &[
    "allow",
    "cfg",
    "cfg_attr",
    "derive",
    "doc",
    "inline",
    "macro_export",
    "feature",
    "verus_verify",
    "verus_spec",
    "trigger",
    "inductive",
    "invariant",
    "sharding",
];

/// A3: the `verifier::` attributes a proven file may name.
const A3_VERIFIER: &[&str] = &[
    "accept_recursive_types",
    "atomic",
    "ext_equal",
    "external",
    "external_body",
    "external_fn_specification",
    "external_trait_specification",
    "external_type_specification",
    "type_invariant",
];

/// A3: the derives a proven file may name.
const A3_DERIVES: &[&str] = &["Clone", "Copy"];

/// A4: the build conditions a proven file may test, as their tokens (a string's text is dropped): Verus's, a target's
/// atomics (the same for Verus and the release build) and `not(doc)` (set by neither).
const A4_PREDICATES: &[&str] = &[
    "verus_keep_ghost",
    "not ( verus_keep_ghost )",
    "not ( doc )",
    "target_has_atomic =",
    "target_has_atomic_primitive_alignment =",
];

/// A5: the macros that read a file or the environment.
const A5_MACROS: &[&str] = &[
    "include",
    "include_str",
    "include_bytes",
    "env",
    "option_env",
];

/// The macros whose items Verus verifies (A6).
const VERIFIED_MACROS: &[&str] = &["verus", "tokenized_state_machine"];

/// One `[[crate]]` or `[[file]]` row: the crate's name or the file's path, its class, the pinned SHA-256 of a trusted
/// file, and the reason.
#[derive(Debug, Default, Clone, PartialEq)]
struct Class {
    name: String,
    class: String,
    sha256: String,
    reason: String,
}

/// Where each file and crate stands: the crates by name with their class, the proven files, and the trusted files with
/// their pinned SHA-256.
struct Classes {
    crates: BTreeMap<String, String>,
    proven: BTreeSet<String>,
    trusted: BTreeMap<String, String>,
}

/// A Cargo manifest's table names with the `key = value` lines of each, comments dropped and a multi-line array joined.
fn toml_tables(text: &str) -> Vec<(String, Vec<String>)> {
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

/// The package name of a Cargo manifest.
fn package_name(text: &str) -> Option<String> {
    toml_tables(text)
        .into_iter()
        .find(|(table, _)| table == "package")?
        .1
        .iter()
        .find_map(|l| {
            let (key, value) = l.split_once('=')?;
            (key.trim() == "name").then(|| value.trim().trim_matches('"').to_owned())
        })
}

/// The dependencies a crate's library is built with, by name, with their specification: `[dependencies]` and each
/// `[target.<cfg>.dependencies]` (a dev-dependency is not in the library).
fn dependencies(text: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (table, lines) in toml_tables(text) {
        if table == "dependencies"
            || (table.starts_with("target.") && table.ends_with(".dependencies"))
        {
            for line in lines {
                if let Some((name, spec)) = line.split_once('=') {
                    found.push((name.trim().to_owned(), spec.trim().to_owned()));
                }
            }
        } else if let Some(name) = table.strip_prefix("dependencies.") {
            found.push((name.to_owned(), lines.join(",")));
        }
    }
    found
}

/// Whether a file holds code Verus verifies: `verus!`, `#[verus_verify]` or `#[verus_spec]`.
fn holds_verus_code(tokens: &[Token]) -> bool {
    (0..tokens.len()).any(|k| {
        (is(tokens, k, "verus") && is(tokens, k + 1, "!"))
            || is(tokens, k, "verus_verify")
            || is(tokens, k, "verus_spec")
    })
}

/// The member directory a workspace path is in.
fn member_of(path: &str) -> &str {
    path.split('/').next().unwrap_or("")
}

/// A1: the classes of the manifest's `[[crate]]` and `[[file]]` rows against the crates and files, with what is wrong:
/// a member or a dependency of a proven, partly or trusted crate with no row; a crate whose dependencies are not proven
/// or trusted; a build script; a feature beyond `verus`; an unknown manifest table; a crate holding Verus code that is
/// not proven or partly; a file holding Verus code that is not proven.
fn classify(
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

/// The inline modules (`mod x { .. }`) around token `at`, outermost first.
fn inline_modules(tokens: &[Token], at: usize) -> Vec<&str> {
    let mut around = Vec::new();
    for k in 1..at.min(tokens.len()) {
        if is(tokens, k - 1, "mod")
            && is(tokens, k + 1, "{")
            && k + 1 + group(tokens, k + 1).len() > at
        {
            around.push(tokens[k].text.as_str());
        }
    }
    around
}

/// Whether `tokens` declare `mod name;` outside any inline module.
fn declares_module(tokens: &[Token], name: &str) -> bool {
    (1..tokens.len()).any(|k| {
        is(tokens, k - 1, "mod")
            && tokens[k].text == name
            && is(tokens, k + 1, ";")
            && inline_modules(tokens, k).is_empty()
    })
}

/// Whether a file takes source from another (`#[path = ..]`, `include!`), so its modules are not where their names say.
fn moves_modules(tokens: &[Token]) -> bool {
    tokens.iter().any(|t| t.text.starts_with('"'))
}

/// The folder a file's child modules are in.
fn module_folder(file: &str) -> String {
    match file.rsplit_once('/') {
        Some((dir, "mod.rs" | "lib.rs" | "main.rs")) => dir.to_owned(),
        _ => file.trim_end_matches(".rs").to_owned(),
    }
}

/// The file of the module `name` that `file` declares, when it declares it plainly.
fn child_file(all: &BTreeMap<&str, Vec<Token>>, file: &str, name: &str) -> Option<String> {
    let tokens = all.get(file)?;
    if !declares_module(tokens, name) || moves_modules(tokens) {
        return None;
    }
    let folder = module_folder(file);
    [
        format!("{folder}/{name}.rs"),
        format!("{folder}/{name}/mod.rs"),
    ]
    .into_iter()
    .find(|f| all.contains_key(f.as_str()))
}

/// The file of the module that is the parent of `file`'s, when that file declares it plainly.
fn parent_file(all: &BTreeMap<&str, Vec<Token>>, file: &str) -> Option<String> {
    let (folder, name) = file.rsplit_once('/')?;
    let (folder, name) = if name == "mod.rs" {
        folder.rsplit_once('/')?
    } else {
        (folder, name.trim_end_matches(".rs"))
    };
    if name == "lib" || name == "main" {
        return None;
    }
    let parent = if folder.ends_with("/src") {
        format!("{folder}/lib.rs")
    } else {
        [format!("{folder}.rs"), format!("{folder}/mod.rs")]
            .into_iter()
            .find(|f| all.contains_key(f.as_str()))?
    };
    child_file(all, &parent, name)
        .filter(|child| child == file)
        .map(|_| parent)
}

/// The file a path from `crate`, `self` or `super` written at token `at` of `file` lands in: where its last module is
/// (an item, an inline module or an enum stays in its file). `None` when it cannot be followed from the source alone.
fn landing(
    all: &BTreeMap<&str, Vec<Token>>,
    file: &str,
    at: usize,
    path: &[&str],
) -> Option<String> {
    let tokens = all.get(file)?;
    let mut inline = inline_modules(tokens, at).len();
    let mut here = file.to_owned();
    let mut rest = path;
    match path.first().copied() {
        Some("crate") => {
            here = format!("{}/src/lib.rs", member_of(file));
            inline = 0;
            rest = &path[1..];
        }
        Some("self") => rest = &path[1..],
        Some("super") => {}
        _ => return None,
    }
    let mut supers = 0;
    while rest.first() == Some(&"super") {
        rest = &rest[1..];
        supers += 1;
    }
    for _ in 0..supers {
        if inline > 0 {
            inline -= 1;
        } else {
            here = parent_file(all, &here)?;
        }
    }
    for name in rest {
        let in_file = all.get(here.as_str())?;
        let declared = (1..in_file.len()).any(|k| {
            is(in_file, k - 1, "mod") && in_file[k].text == *name && is(in_file, k + 1, ";")
        });
        if inline == 0 && declared {
            here = child_file(all, &here, name)?;
        } else if declared {
            return None;
        } else {
            return Some(here);
        }
    }
    Some(here)
}

/// The use trees of a file: (first token after `use`, the index of its `;`).
fn use_trees(tokens: &[Token]) -> Vec<(usize, usize)> {
    (0..tokens.len())
        .filter(|k| {
            is(tokens, *k, "use")
                && !is(tokens, k + 1, "<")
                && !is(tokens, k.wrapping_sub(1), "broadcast")
        })
        .map(|k| {
            let end = (k..tokens.len())
                .find(|e| is(tokens, *e, ";"))
                .unwrap_or(tokens.len());
            (k + 1, end)
        })
        .collect()
}

/// A2: the paths of a proven file that do not start where proven code may: each `use` and each path from a crate root
/// starts at `crate`, `self` or `super` (and lands in a proven or trusted file), at an inline module of the file, at a
/// crate of `PATH_ROOTS` or at a proven crate; a path from another crate the file can name (Rust's, a workspace member,
/// a dependency) is refused, and so is `extern crate` and a `mod x;` whose file is not proven.
fn path_problems(
    all: &BTreeMap<&str, Vec<Token>>,
    file: &str,
    classes: &Classes,
    extern_names: &BTreeSet<String>,
    roots: &BTreeSet<String>,
) -> Lines {
    let tokens = &all[file];
    let mut found = Vec::new();
    let lands = |at: usize, path: &[&str]| -> Option<String> {
        let target = landing(all, file, at, path)?;
        (classes.proven.contains(&target) || classes.trusted.contains_key(&target))
            .then_some(target)
    };
    let inline: BTreeSet<&str> = (1..tokens.len())
        .filter(|k| is(tokens, k - 1, "mod") && is(tokens, k + 1, "{"))
        .map(|k| tokens[k].text.as_str())
        .collect();
    let trees = use_trees(tokens);
    for &(start, _) in &trees {
        let mut bindings = Vec::new();
        use_bindings(tokens, start, &[], &mut bindings);
        for (path, _) in bindings {
            let parts: Vec<&str> = path
                .iter()
                .map(String::as_str)
                .filter(|p| *p != "*")
                .collect();
            let root = parts.first().copied().unwrap_or("");
            let fine = match root {
                "crate" | "self" | "super" => lands(start, &parts).is_some(),
                _ => {
                    roots.contains(root)
                        || (inline.contains(root) && !declares_module(tokens, root))
                }
            };
            if !fine {
                found.push((
                    format!("A2: `use {}` does not start at a proven file, an inline module or a listed crate", path.join("::")),
                    tokens[start].line,
                ));
            }
        }
    }
    for k in 0..tokens.len() {
        let line = tokens[k].line;
        if is(tokens, k, "extern") && is(tokens, k + 1, "crate") {
            found.push(("A2: `extern crate`".to_owned(), line));
        }
        if is(tokens, k, "mod") && is(tokens, k + 2, ";") {
            let folder: String = inline_modules(tokens, k)
                .iter()
                .map(|m| format!("/{m}"))
                .collect();
            let name = &tokens[k + 1].text;
            let base = format!("{}{folder}", module_folder(file));
            let proven = [format!("{base}/{name}.rs"), format!("{base}/{name}/mod.rs")]
                .iter()
                .any(|f| classes.proven.contains(f) || classes.trusted.contains_key(f));
            if !proven || moves_modules(tokens) {
                found.push((
                    format!("A2: `mod {name};` is not a proven or trusted file"),
                    line,
                ));
            }
        }
        if !is(tokens, k, "::") || trees.iter().any(|(s, e)| (*s..*e).contains(&k)) {
            continue;
        }
        let before = k
            .checked_sub(1)
            .map(|b| tokens[b].text.as_str())
            .unwrap_or("");
        let starts = k < 2 || !is(tokens, k - 2, "::") && !is(tokens, k - 2, "$");
        if !before.starts_with(is_ident_start) && before != ">" {
            let name = tokens.get(k + 1).map_or("", |t| t.text.as_str());
            if !roots.contains(name) {
                found.push((format!("A2: `::{name}` is not a listed crate"), line));
            }
        } else if starts && matches!(before, "crate" | "self" | "super") {
            let (path, _) = path_at(tokens, k - 1);
            if lands(k, &path).is_none() {
                found.push((
                    format!(
                        "A2: `{}` does not land in a proven or trusted file",
                        path.join("::")
                    ),
                    line,
                ));
            }
        } else if starts && extern_names.contains(before) && !roots.contains(before) {
            found.push((
                format!("A2: a path from `{before}`, which is not a listed crate"),
                line,
            ));
        }
    }
    found
}

/// A3: the macros, attributes and derives of a proven file that are not on the lists, with `macro_rules!` names of the
/// proven files (`proven_macros`) allowed as macros.
fn name_problems(tokens: &[Token], proven_macros: &BTreeSet<String>) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if let Some(call) = macro_call_path(tokens, at).filter(|c| !CLAUSE_WORDS.contains(&c[0])) {
            let name = call.last().copied().unwrap_or("");
            if !A3_MACROS.contains(&name) && !proven_macros.contains(name) {
                found.push((
                    format!("A3: the macro `{}!` is not on the list", call.join("::")),
                    line,
                ));
            }
        }
        let (mut names, mut derives) = (Vec::new(), Vec::new());
        attribute_names(tokens, at, &mut names, &mut derives);
        for name in names {
            let fine = match name.as_slice() {
                [one] => A3_ATTRIBUTES.contains(one),
                ["verifier", one] => A3_VERIFIER.contains(one),
                _ => false,
            };
            if !fine {
                found.push((
                    format!("A3: the attribute `{}` is not on the list", name.join("::")),
                    line,
                ));
            }
        }
        for name in derives {
            if !matches!(name.as_slice(), [one] if A3_DERIVES.contains(one)) {
                found.push((
                    format!("A3: the derive `{}` is not on the list", name.join("::")),
                    line,
                ));
            }
        }
        if is(tokens, at, "verus_verify")
            && is(tokens, at + 1, "(")
            && is(tokens, at.wrapping_sub(1), "[")
        {
            found.push(("A3: `verus_verify` with arguments".to_owned(), line));
        }
    }
    found
}

/// A3 for every file of a crate with proven code: no `#[macro_use]`, and no `macro_rules!` outside the proven files
/// under a listed name or a proven file's macro name, so no macro in textual scope stands in for one.
fn textual_macro_problems(
    tokens: &[Token],
    proven: bool,
    proven_macros: &BTreeSet<String>,
) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        if is(tokens, at, "macro_use") {
            found.push(("A3: `#[macro_use]`".to_owned(), tokens[at].line));
        }
        if !proven && is(tokens, at, "macro_rules") && is(tokens, at + 1, "!") {
            let name = tokens.get(at + 2).map_or("", |t| t.text.as_str());
            if A3_MACROS.contains(&name)
                || A3_ATTRIBUTES.contains(&name)
                || proven_macros.contains(name)
            {
                found.push((
                    format!(
                        "A3: `macro_rules! {name}` outside the proven files takes a listed name"
                    ),
                    tokens[at].line,
                ));
            }
        }
    }
    found
}

/// The tokens after the attributes and visibility of the item at `at`.
fn after_attributes(tokens: &[Token], mut at: usize) -> usize {
    while is(tokens, at, "#") {
        at += 1 + usize::from(is(tokens, at + 1, "!"));
        at += group(tokens, at).len();
    }
    if is(tokens, at, "pub") {
        at += 1;
        if is(tokens, at, "(") {
            at += group(tokens, at).len();
        }
    }
    at
}

/// A4: the build conditions of a proven file that are not on the list (`A4_PREDICATES`), a `cfg!`, a `cfg_attr` that
/// sets a `path` or a `cfg`, and an item only Verus compiles that is not a `use`, a `mod x;`, a trait, a function, a
/// `const _` or an impl of `Objective` (a statement, a field or another item under Verus's cfg would let Verus prove
/// code the release build does not run).
fn condition_problems(tokens: &[Token]) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let line = tokens[at].line;
        if is(tokens, at, "cfg") && is(tokens, at + 1, "!") {
            found.push(("A4: `cfg!`".to_owned(), line));
        }
        if !is(tokens, at, "#") {
            continue;
        }
        let inner = is(tokens, at + 1, "!");
        let bracket = at + 1 + usize::from(inner);
        let attribute = group(tokens, bracket);
        let name = attribute.get(1).map_or("", |t| t.text.as_str());
        if !is(tokens, bracket, "[")
            || !matches!(name, "cfg" | "cfg_attr")
            || !is(attribute, 2, "(")
        {
            continue;
        }
        let parts = comma_parts(attribute, 2);
        let Some(&(from, to)) = parts.first() else {
            continue;
        };
        let predicate = attribute[from..to]
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        if !A4_PREDICATES.contains(&predicate.as_str()) {
            found.push((
                format!("A4: the build condition `{predicate}` is not on the list"),
                line,
            ));
            continue;
        }
        if name == "cfg_attr" {
            let sets = parts[1..]
                .iter()
                .any(|&(f, _)| matches!(attribute[f].text.as_str(), "path" | "cfg" | "cfg_attr"));
            if sets {
                found.push((
                    "A4: a `cfg_attr` that sets a `path` or a `cfg`".to_owned(),
                    line,
                ));
            }
            continue;
        }
        if inner {
            found.push(("A4: a `#![cfg]` on a whole file".to_owned(), line));
            continue;
        }
        if predicate != "verus_keep_ghost" {
            continue;
        }
        let word = after_attributes(tokens, bracket + attribute.len());
        let kinds = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
        let header_end = (word..tokens.len())
            .find(|e| matches!(tokens[*e].text.as_str(), "{" | ";"))
            .unwrap_or(tokens.len());
        let objective_impl = tokens[word..header_end]
            .iter()
            .any(|t| t.text == "Objective")
            && tokens[word..header_end].iter().any(|t| t.text == "for");
        let fine = match (kinds(word), kinds(word + 1)) {
            ("use" | "trait" | "fn", _) => true,
            ("unsafe", "trait") => true,
            ("mod", _) => is(tokens, word + 2, ";"),
            ("const", "_") => true,
            ("impl" | "unsafe", _) => objective_impl,
            _ => false,
        };
        if !fine {
            found.push((
                format!("A4: `{} {}` only Verus compiles, and it is not a use, a module file, a trait, a function, a `const _` or an `Objective` impl", kinds(word), kinds(word + 1)),
                line,
            ));
        }
    }
    found
}

/// A5: what in a proven file reads another file or the environment.
fn source_read_problems(tokens: &[Token]) -> Lines {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        let text = tokens[at].text.as_str();
        if let Some(target) = text.strip_prefix('"') {
            found.push((format!("A5: takes source from `{target}`"), tokens[at].line));
        }
        if A5_MACROS.contains(&text) && is(tokens, at + 1, "!") {
            found.push((format!("A5: `{text}!`"), tokens[at].line));
        }
    }
    found
}

/// The index of the last token of the item whose attributes start at `at`, within `to`.
fn item_last(tokens: &[Token], at: usize, to: usize) -> usize {
    let word = after_attributes(tokens, at);
    let kind = tokens.get(word).map_or("", |t| t.text.as_str());
    let mut callee = word;
    while is(tokens, callee + 1, "::") {
        callee += 2;
    }
    if is(tokens, callee + 1, "!") {
        let open = callee + 2 + usize::from(kind == "macro_rules");
        let close = open + group(tokens, open).len().max(1) - 1;
        return close + usize::from(is(tokens, close + 1, ";"));
    }
    if matches!(kind, "use" | "const" | "static" | "type") {
        let mut depth = 0_i32;
        return (word..to)
            .find(|e| {
                match tokens[*e].text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    _ => {}
                }
                depth == 0 && tokens[*e].text == ";"
            })
            .unwrap_or(to.saturating_sub(1));
    }
    item_end(tokens, item_header(tokens, at)).min(to.saturating_sub(1))
}

/// A6: the items of `tokens[from..to]` (a proven file, or an inline module's body) that Verus does not verify, each
/// pinned by its source lines through its header and the SHA-256 of the whole item, with the token range of each; and
/// inside what it verifies, each item marked `external` or `external_body`. Not pinned: a `use` and a `mod x;` (A2
/// checks them), a `macro_rules!` (pinned as one), a `verus!` or `tokenized_state_machine!` call and a
/// `#[verus_verify]` item, and an item only a plain build compiles (A7 fixes what it may hold).
fn item_pins(
    text: &str,
    tokens: &[Token],
    from: usize,
    to: usize,
    verified: bool,
    pins: &mut Lines,
) {
    let mut at = from;
    while at < to {
        if matches!(tokens[at].text.as_str(), ";" | "}" | ",") {
            at += 1;
            continue;
        }
        let word = after_attributes(tokens, at);
        let attributes = &tokens[at..word];
        let names = |n: &str| attributes.iter().any(|t| t.text == n);
        let external = names("external") || names("external_body");
        let plain_only = (at..word).any(|k| {
            is(tokens, k, "#") && is(tokens, k + 2, "cfg") && negates_verus(group(tokens, k + 1))
        });
        let kind = tokens.get(word).map_or("", |t| t.text.as_str());
        let last = item_last(tokens, at, to);
        let header = item_header(tokens, at).min(last);
        let macro_call = is(tokens, word + 1, "!") || is(tokens, word + 1, "::");
        let marked = names("verus_verify") || (macro_call && VERIFIED_MACROS.contains(&kind));
        let skipped = kind == "use"
            || kind == "macro_rules"
            || (kind == "mod" && is(tokens, word + 2, ";"))
            || plain_only;
        if (external || !(verified || marked))
            && !skipped
            && !(kind == "mod" && is(tokens, header, "{") && !external)
        {
            let line = tokens[at].line;
            let body = sha256(source_lines(text, line, tokens[last].line).as_bytes());
            pins.push((
                format!(
                    "{UNVERIFIED} {} {body}",
                    source_lines(text, line, tokens[header].line)
                ),
                line,
            ));
        } else if !skipped && is(tokens, header, "{") && !(verified || marked) {
            item_pins(text, tokens, header + 1, last, false, pins);
        } else if !skipped && (verified || marked) && kind != "fn" {
            let open = if macro_call && kind == "verus" {
                word + 2
            } else {
                header
            };
            if is(tokens, open, "{") {
                item_pins(
                    text,
                    tokens,
                    open + 1,
                    open + group(tokens, open).len() - 1,
                    true,
                    pins,
                );
            }
        }
        at = last + 1;
    }
}

/// Every axiom over the files: the problems, each naming its axiom, and the pins A6 asks the manifest to list.
fn axiom_scan(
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
    for (path, text) in files {
        let class = class_of(path);
        if !matches!(class, "proven" | "partly") {
            continue;
        }
        let tokens = &all[path.as_str()];
        let proven = classes.proven.contains(path);
        let mut found = textual_macro_problems(tokens, proven, &proven_macros);
        for token in tokens.iter().filter(|t| t.text.starts_with('"')) {
            let target = resolve(path, &token.text[1..]).unwrap_or_default();
            if classes.proven.contains(&target) || classes.trusted.contains_key(&target) {
                found.push((
                    format!(
                        "A5: `{}` takes source from the proven or trusted `{target}`",
                        path
                    ),
                    token.line,
                ));
            }
        }
        if proven {
            let manifest_text = manifests
                .iter()
                .find(|(p, _)| *p == format!("{}/Cargo.toml", member_of(path)));
            let mut extern_names: BTreeSet<String> =
                SYSROOT.iter().map(|s| (*s).to_owned()).collect();
            extern_names.extend(names.values().map(|n| underscored(n)));
            extern_names.extend(
                manifest_text
                    .into_iter()
                    .flat_map(|(_, t)| dependencies(t))
                    .map(|(n, _)| underscored(&n)),
            );
            found.extend(path_problems(&all, path, &classes, &extern_names, &roots));
            found.extend(name_problems(tokens, &proven_macros));
            found.extend(condition_problems(tokens));
            found.extend(source_read_problems(tokens));
            if !vendored.contains(path.as_str()) {
                let mut pins = Vec::new();
                item_pins(text, tokens, 0, tokens.len(), false, &mut pins);
                for at in 0..tokens.len() {
                    if is(tokens, at, "macro_rules") && is(tokens, at + 1, "!") {
                        let name = tokens.get(at + 2).map_or("", |t| t.text.as_str());
                        let last = group(tokens, at + 3)
                            .last()
                            .map_or(tokens[at].line, |t| t.line);
                        let body = sha256(source_lines(text, tokens[at].line, last).as_bytes());
                        pins.push((format!("{MACRO_RULES} {name} {body}"), tokens[at].line));
                    }
                }
                for (pin, _) in pins {
                    *uses.entry((path.clone(), pin)).or_default() += 1;
                }
            }
        }
        for (what, line) in found {
            problems.push(format!("{path}:{line}: {what}"));
        }
    }
    for (path, pinned) in &classes.trusted {
        let text = files
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, t)| t.replace("\r\n", "\n"))
            .unwrap_or_default();
        let actual = sha256(text.as_bytes());
        if actual != *pinned {
            problems.push(format!(
                "A6: {path}: the trusted file's hash is {actual} but the manifest pins {pinned}"
            ));
        }
    }
    (problems, uses)
}

/// Everything the scan finds in `files`: the problems, and the count of each trusted use per (file, pattern).
fn scan(files: &[(String, String)]) -> (Vec<String>, BTreeMap<(String, String), usize>) {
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
    problems.extend(divergence_scan(&files, &verified_crates(&manifests)).0);
    let verified = verified_crates(&manifests);
    problems.extend(macro_origin_problems(&files, &verified));
    for (path, text) in &manifests {
        if verified.iter().any(|c| *path == format!("{c}/Cargo.toml")) {
            problems.extend(verified_manifest_problems(path, text, &verified));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_manifest_lists_every_trusted_use_and_nothing_else() {
    let manifest = fs::read_to_string(workspace().join("tests/verus-trusted.toml")).unwrap();
    let manifest = parse_manifest(&manifest).unwrap();
    let files = sources();
    let (_, mut uses) = scan(&files);
    uses.extend(divergence_scan(&files, &verified_crates(&manifests())).1);
    uses.extend(axiom_scan(&manifest, &files, &manifests()).1);
    let mut problems = manifest_problems(&manifest.trusted, &uses);
    problems.extend(pin_problems(&manifest.vendored, &files));
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

fn one(path: &str, text: &str) -> Vec<(String, String)> {
    vec![(path.to_owned(), text.to_owned())]
}

#[test]
fn the_tokenizer_drops_comments_and_strings_and_keeps_lines() {
    let text = "// AtomicInvariant\n/* a /* nested */ atomic_ghost */\nlet s = \"AtomicInvariant\";\nlet r = r#\"a \"quote\" \
                atomic_ghost\"#;\nlet c = '\\'';\nfn f<'a>(x: &'a u8) {}\nlet real = AtomicInvariant;\n";
    let names: Vec<Token> = tokens(text)
        .into_iter()
        .filter(|t| t.text == "AtomicInvariant")
        .collect();
    assert_eq!(names.len(), 1, "{names:?}");
    assert_eq!(names[0].line, 7);
    assert!(tokens(text).iter().all(|t| t.text != "atomic_ghost"));
}

#[test]
fn each_banned_name_is_found_outside_the_layer_and_allowed_inside_it() {
    for text in [
        "use vstd::invariant::AtomicInvariant;",
        "atomic_with_ghost!(x => load());",
        "use vstd::atomic_ghost::*;",
        "use vstd::atomic::PermissionU64;",
        "use vstd::{rwlock::RwLock, atomic::PermissionPtr};",
        "use vstd::invariant as inv;",
        "let n = vstd::open_local_invariant!(i => g => {});",
        "use vstd;",
        "use vstd::prelude::*; use vstd::cell::invcell::*;",
        "pub struct Mine; impl Mine { pub proof fn inner(&self) {} }",
        "struct_with_invariants!{ struct S {} }",
        "open_atomic_invariant!(&i => g => {});",
        "open_atomic_invariant_in_proof!(c => &i => g => {});",
        "open_atomic_invariant_in_proof!(c.inner() => &i => g => {});",
        "let a: PAtomicU64;",
        "let a: PAtomicI32;",
        "let a: PAtomicBool;",
        "use vstd::rwlock::RwLock;",
        "unsafe impl Objective for T {}",
    ] {
        let (outside, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert!(!outside.is_empty(), "{text}: {outside:?}");
        let (inside, _) = scan(&one("euhedral-weak-memory/src/x.rs", text));
        assert!(inside.is_empty(), "{text}: {inside:?}");
    }
    let (fine, _) = scan(&one(
        "euhedral-data-structures/src/x.rs",
        "let a: PAtomicWeakU64; open_atomic_invariant!(self.inv.borrow().inner() => g => {});\n\
         open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => g => {});",
    ));
    assert!(fine.is_empty(), "{fine:?}");
}

#[test]
fn a_view_in_a_struct_enum_or_alias_is_found_and_a_view_argument_is_not() {
    for text in [
        "struct S { v: ViewSeen }",
        "struct S(Tracked<ReleaseViewSeen>);",
        "pub tracked struct S<T> where T: Copy { pub x: T, pub v: AcquireViewSeen }",
        "enum E { A(ViewSeen), B }",
        "type T = (u8, ViewSeen);",
    ] {
        let (problems, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert_eq!(problems.len(), 1, "{text}: {problems:?}");
    }
    for text in [
        "fn f(vs: Tracked<&mut ViewSeen>) {}",
        "struct S { n: u64 }\nfn f(v: ViewSeen) {}",
        "struct S;\nfn f(v: ViewSeen) {}",
    ] {
        let (problems, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert!(problems.is_empty(), "{text}: {problems:?}");
    }
}

#[test]
fn each_trusted_construct_is_counted_however_the_attribute_is_spelled() {
    let text = "#[verifier::external_body]\nfn a() {}\n#[verifier(external_body)]\nfn b() {}\n#[verifier::external]\nfn c() {}\n\
                #[verifier::external_type_specification]\nstruct D;\n#[verifier::external_fn_specification]\nfn e() {}\n\
                #[verifier::external_trait_specification]\ntrait F {}\n#[verifier::exec_allows_no_decreases_clause]\nfn g() {}\n\
                fn h() { assume(true); admit(); let t = Tracked::<u8>::assume_new(); let v = ViewSeen::new(); }\n\
                axiom fn i();\nunsafe impl Objective for T {}\n";
    let (_, uses) = scan(&one("euhedral-weak-memory/src/x.rs", text));
    let count = |p: &str| {
        uses.get(&("euhedral-weak-memory/src/x.rs".to_owned(), p.to_owned()))
            .copied()
            .unwrap_or(0)
    };
    assert_eq!(count("external_body"), 2);
    for p in [
        "external",
        "external_type_specification",
        "external_fn_specification",
        "external_trait_specification",
        "exec_allows_no_decreases_clause",
        "assume",
        "admit",
        "assume_new",
        "view_new",
        "axiom",
        "objective_impl",
    ] {
        assert_eq!(count(p), 1, "{p}");
    }
    let (_, none) = scan(&one(
        "a/src/x.rs",
        "// verifier::external_body assume(x)\nlet s = \"admit()\";\n",
    ));
    assert!(none.is_empty(), "{none:?}");
}

#[test]
fn the_manifest_check_works_in_both_directions() {
    let entry = |file: &str, pattern: &str, count: usize| Entry {
        file: file.to_owned(),
        pattern: pattern.to_owned(),
        count,
        items: "i".to_owned(),
        reason: "r".to_owned(),
        test: "t".to_owned(),
    };
    let uses: BTreeMap<(String, String), usize> = [(("a.rs".to_owned(), "assume".to_owned()), 2)]
        .into_iter()
        .collect();
    assert!(manifest_problems(&[entry("a.rs", "assume", 2)], &uses).is_empty());
    assert_eq!(manifest_problems(&[], &uses).len(), 1, "an unlisted use");
    assert_eq!(
        manifest_problems(&[entry("a.rs", "assume", 1)], &uses).len(),
        1,
        "a wrong count"
    );
    assert_eq!(
        manifest_problems(
            &[entry("a.rs", "assume", 2), entry("b.rs", "admit", 1)],
            &uses
        )
        .len(),
        1,
        "a stale entry"
    );
    let mut bare = entry("a.rs", "assume", 2);
    bare.reason.clear();
    assert_eq!(manifest_problems(&[bare], &uses).len(), 1, "no reason");
    assert_eq!(
        manifest_problems(&[entry("a.rs", "nonsense", 2)], &uses).len(),
        3,
        "unknown, unlisted and stale"
    );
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

#[test]
fn only_the_probe_cases_are_skipped_and_an_unreadable_directory_is_an_error() {
    assert!(is_skipped("euhedral-weak-memory/probes"));
    for dir in [
        "euhedral-data-structures/src/probes",
        "euhedral-data-structures/target",
        "euhedral-weak-memory/src/probes",
        "euhedral-weak-memory/probes2",
        "probes",
    ] {
        assert!(!is_skipped(dir), "{dir}");
    }
    let mut found = Vec::new();
    let missing = Path::new(env!("CARGO_MANIFEST_DIR")).join("no-such-directory");
    assert!(collect(&missing, "no-such-directory", &mut found).is_err());
}

#[test]
fn a_source_hidden_in_a_directory_named_probes_or_target_is_still_scanned() {
    for dir in ["probes", "target"] {
        let text = "use vstd::invariant::AtomicInvariant;\nfn f() { assume(false); admit(); }\n#[verifier::external_body] fn g() {}\n";
        let path = format!("euhedral-data-structures/src/{dir}/hidden.rs");
        let (problems, uses) = scan(&one(&path, text));
        assert!(!problems.is_empty(), "{dir}");
        assert_eq!(uses.len(), 3, "{dir}: {uses:?}");
    }
}

#[test]
fn the_other_trust_spellings_are_counted() {
    let text = "pub assume_specification[ core::mem::swap::<u8> ](a: &mut u8, b: &mut u8) ensures false;\n\
                #[verus_verify(external_body)]\nfn a() {}\n#[verus_verify(external)]\nfn b() {}\n\
                verus! { fn c(o: Ordering) -> bool { o == Ordering::Relaxed } }\n";
    let (_, uses) = scan(&one("euhedral-weak-memory/src/x.rs", text));
    let count = |p: &str| {
        uses.get(&("euhedral-weak-memory/src/x.rs".to_owned(), p.to_owned()))
            .copied()
            .unwrap_or(0)
    };
    for p in [
        "assume_specification",
        "external_body",
        "external",
        "relaxed_ordering",
    ] {
        assert_eq!(count(p), 1, "{p}: {uses:?}");
    }
    let (_, plain) = scan(&one(
        "euhedral-data-structures/src/x.rs",
        "fn c() { Ordering::Relaxed; }",
    ));
    assert!(
        plain.is_empty(),
        "a relaxed ordering in code the verifier does not read is not counted: {plain:?}"
    );
}

#[test]
fn the_pinned_hash_of_a_vendored_file_is_checked() {
    assert_eq!(
        sha256(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256(&[b'a'; 1000]),
        "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
    );
    let files = one("a.rs", "abc");
    let pin = |file: &str, sha256: &str| Pin {
        file: file.to_owned(),
        sha256: sha256.to_owned(),
    };
    let good = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert!(pin_problems(&[pin("a.rs", good)], &files).is_empty());
    assert_eq!(
        pin_problems(&[pin("a.rs", "00")], &files).len(),
        1,
        "a changed file"
    );
    assert_eq!(
        pin_problems(&[pin("b.rs", good)], &files).len(),
        1,
        "a missing file"
    );
}

#[test]
fn a_pinned_file_with_windows_line_endings_has_the_same_hash() {
    let pin = Pin {
        file: "a.rs".to_owned(),
        sha256: sha256(b"a\nb\n"),
    };
    let files = one("a.rs", "a\r\nb\r\n");
    assert!(pin_problems(&[pin], &files).is_empty());
}

#[test]
fn every_spelling_that_hid_a_trusted_use_is_counted() {
    let layer = "euhedral-weak-memory/src/x.rs";
    for (text, pattern) in [
        ("use vstd::prelude::*; fn a() { assume_(false); }", "assume"),
        ("use vstd::prelude::*; fn a() { (admit)(); }", "admit"),
        ("use vstd::prelude::*; fn a() { let f = admit; }", "admit"),
        (
            "use vstd::prelude::*; fn a() { assume_new::<u8>(); }",
            "assume_new",
        ),
        (
            "#[verus_verify(accept_recursive_types(T), external_body)]\nfn a() {}",
            "external_body",
        ),
        (
            "#[verus_verify(accept_recursive_types(T), external)]\nfn a() {}",
            "external",
        ),
        (
            "#[verifier::some_new_attribute]\nfn a() {}",
            "verifier_attribute",
        ),
        (
            "#[verifier(some_new_attribute)]\nfn a() {}",
            "verifier_attribute",
        ),
        (
            "use vstd::prelude::*; proof fn a() { let _ = ()..admit(); }",
            "admit",
        ),
        ("verus! { fn a(x: Foo) { x.assume(); } }", "assume"),
        (
            "use vstd::prelude::*; fn a() { let t = (conjure_entries)(i, n); }",
            "conjure_entries",
        ),
        (
            "use euhedral_weak_memory::thread_view::Objective as Obj;\nunsafe impl<T> Obj for Plain<T> {}",
            "objective_impl",
        ),
        (
            "use core::sync::atomic::Ordering;\n#[verus_verify]\nfn a() -> Ordering { Ordering::Relaxed }",
            "relaxed_ordering",
        ),
        (
            "#[verus_spec(r => ensures r == 0)]\nfn a() -> Ordering { Ordering::Relaxed }",
            "relaxed_ordering",
        ),
        (
            "use vstd::prelude::*; fn a() { let tracked v = <ViewSeen>::new(); }",
            "view_new",
        ),
    ] {
        let (_, uses) = scan(&one(layer, text));
        let n = uses.get(&(layer.to_owned(), pattern.to_owned()));
        assert_eq!(n, Some(&1), "{text}: {uses:?}");
    }
    let (_, harmless) = scan(&one(
        layer,
        "#[verifier::ext_equal]\nstruct S;\nfn admit(&self) {}\nfn conjure_entries() {}\nfn a(x: Q) { x.admit(); }",
    ));
    assert!(harmless.is_empty(), "{harmless:?}");
}

#[test]
fn a_file_taken_in_by_path_or_include_must_be_a_source_file_the_scan_reads() {
    let member = "euhedral-data-structures/src/";
    let known = |name: &str| (format!("{member}{name}"), String::new());
    for text in [
        "#[path = \"zz_hidden.inc\"] mod zz_hidden;",
        "#[path = r#\"zz_hidden.inc\"#] mod zz_hidden;",
        "#[path = \"missing.rs\"] mod missing;",
        "#[path = \"../../euhedral-weak-memory/probes/case.rs\"] mod case;",
        "#[path = \"../../../outside.rs\"] mod outside;",
        "include!(\"zz_hidden.inc\");",
        "include!(\"missing.rs\");",
    ] {
        let mut files = vec![known("a.rs")];
        files.push((format!("{member}x.rs"), text.to_owned()));
        let (problems, _) = scan(&files);
        assert!(
            problems.iter().any(|p| p.contains("takes source from")),
            "{text}: {problems:?}"
        );
    }
    for text in [
        "#[path = \"a.rs\"] mod a;",
        "#[path = \"../src/a.rs\"] mod a;",
        "#[doc = include_str!(\"../README.md\")] mod a;",
    ] {
        let mut files = vec![known("a.rs")];
        files.push((format!("{member}x.rs"), text.to_owned()));
        let (problems, _) = scan(&files);
        assert!(problems.is_empty(), "{text}: {problems:?}");
    }
}

#[test]
fn a_macro_that_expands_to_verus_in_another_file_does_not_hide_a_trusted_use() {
    let member = "euhedral-data-structures/src/";
    let defines = (
        format!("{member}a.rs"),
        "macro_rules! quietly { ($($t:tt)*) => { ::vstd::prelude::verus! { $($t)* } }; }\n\
         macro_rules! twice { ($($t:tt)*) => { quietly! { $($t)* } }; }\n\
         use twice as again;\n"
            .to_owned(),
    );
    for (text, pattern) in [
        ("quietly! { proof fn a() { assume(false); } }", "assume"),
        ("quietly! { proof fn a() { admit(); } }", "admit"),
        (
            "quietly! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
        (
            "twice! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
        (
            "again! { fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); } }",
            "relaxed_ordering",
        ),
    ] {
        let path = format!("{member}b.rs");
        let (_, uses) = scan(&[defines.clone(), (path.clone(), text.to_owned())]);
        let n = uses.get(&(path, pattern.to_owned()));
        assert_eq!(n, Some(&1), "{text}: {uses:?}");
    }
    let path = format!("{member}b.rs");
    let plain = "fn a(x: &AtomicU8) { x.load(Ordering::Relaxed); }";
    let (_, uses) = scan(&[defines, (path.clone(), plain.to_owned())]);
    assert!(
        !uses.contains_key(&(path, "relaxed_ordering".to_owned())),
        "{uses:?}"
    );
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
fn every_verus_cfg_is_counted_however_it_is_spelled() {
    let text = "#[cfg(verus_keep_ghost)]\nuse a::b;\n#[cfg_attr(feature = \"verus\", allow(x))]\nfn f() {}\n\
                #[cfg(all(not(verus_keep_ghost), feature = \"other\"))]\nuse c::d;\n";
    let (_, uses) = scan(&one("euhedral-data-structures/src/x.rs", text));
    assert_eq!(
        uses.get(&(
            "euhedral-data-structures/src/x.rs".to_owned(),
            "verus_cfg".to_owned()
        )),
        Some(&3),
        "{uses:?}"
    );
}

#[test]
fn a_plain_build_runs_no_function_verus_did_not_check() {
    let file = "euhedral-data-structures/src/atomics/closable_count.rs";
    let planted = "verus! { impl L {\n#[cfg(verus_keep_ghost)]\npub fn held(&self) -> u64 { self.held_proved() }\n\
                   #[cfg(not(verus_keep_ghost))]\npub fn held(&self) -> u64 { self.held_proved() ^ 1 }\n} }\n";
    let (problems, _) = scan(&one(file, planted));
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].contains(":4: ") && problems[0].contains("defines a function"),
        "{problems:?}"
    );
    // The verified twin in another file of the crate does not matter: a plain-only function is refused alone.
    let (problems, _) = scan(&[
        (
            file.to_owned(),
            "#[cfg(not(verus_keep_ghost))]\npub(crate) fn twin() -> u64 { 1 }\n".to_owned(),
        ),
        (
            "euhedral-data-structures/src/atomics/verus/closable_count.rs".to_owned(),
            "pub(crate) fn twin() -> u64 { 0 }\n".to_owned(),
        ),
    ]);
    assert_eq!(problems.len(), 1, "{problems:?}");
    for refused in [
        "#[cfg(not(verus_keep_ghost))]\nimpl L { fn extra(&self) {} }\n",
        "#[cfg(not(feature = \"verus\"))]\nmod plain { pub fn held() {} }\n",
        "#[cfg(not(verus_keep_ghost))]\nmod erased { pub type A = (); }\nmod other { pub type B = u8; }\n\
         #[cfg(not(verus_keep_ghost))]\nmod plain { pub type B = u8; }\n",
        "#[cfg(not(verus_keep_ghost))]\nm! { fn f() {} }\n",
        "fn held() {\n#[cfg(not(verus_keep_ghost))]\nlet x = 1;\n}\n",
        "fn held() -> bool { cfg!(not(verus_keep_ghost)) }\n",
        "#![cfg(not(verus_keep_ghost))]\nuse a::b;\n",
        "#[cfg_attr(not(verus_keep_ghost), inline(never))]\nfn held() {}\n",
        "#[cfg(not(verus_keep_ghost))]\nstatic N: u8 = 1;\n",
        "#[cfg(not(verus_keep_ghost))]\nimpl L { const N: u8 = 1; }\n",
        "#[cfg(not(verus_keep_ghost))]\nunsafe trait O { type A; }\n",
    ] {
        let (problems, _) = scan(&one(file, refused));
        assert_eq!(problems.len(), 1, "{refused}: {problems:?}");
    }
}

#[test]
fn each_item_only_a_plain_build_compiles_is_counted_by_its_header() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = "#[cfg(not(verus_keep_ghost))]\n#[allow(x)]\nmod erased {\npub(crate) mod M { pub type A = (); }\n\
                pub(crate) type K = ();\n}\n#[cfg(not(verus_keep_ghost))]\nuse erased::*;\n\
                #[cfg(not(verus_keep_ghost))]\nm!(pub(crate));\n#[cfg(not(verus_keep_ghost))]\n\
                unsafe impl<T> O for T {}\n#[cfg(not(feature = \"verus\"))]\nm!(pub(crate));\n";
    let (problems, uses) = scan(&one(file, text));
    assert!(problems.is_empty(), "{problems:?}");
    let plain: Vec<(&str, usize)> = uses
        .iter()
        .filter(|((_, pattern), _)| pattern.starts_with(PLAIN_ONLY))
        .map(|((_, pattern), count)| (&pattern[PLAIN_ONLY.len() + 1..], *count))
        .collect();
    assert_eq!(
        plain,
        [
            ("m ! ( pub ( crate ) )", 2),
            ("mod erased", 1),
            ("unsafe impl < T > O for T", 1),
            ("use erased :: *", 1),
        ],
        "{uses:?}"
    );
    let manifest = "[[plain_only]]\nfile = \"euhedral-data-structures/src/x.rs\"\nitem = \"mod erased\"\ncount = 1\n\
                    reason = \"r\"\n";
    let entries = parse_manifest(manifest).unwrap().trusted;
    let problems = manifest_problems(&entries, &uses);
    assert_eq!(
        problems.iter().filter(|p| p.contains(PLAIN_ONLY)).count(),
        3,
        "each unlisted header is reported, the listed one is not: {problems:?}"
    );
}

#[test]
fn each_objective_impl_is_counted_by_the_type_it_is_for() {
    let file = "euhedral-weak-memory/src/x.rs";
    let listed = "unsafe impl<T> Objective for Plain<T> {}\nimpl !Objective for View {}\n";
    let manifest = "[[objective_for]]\nfile = \"euhedral-weak-memory/src/x.rs\"\nitem = \"Plain < T >\"\ncount = 1\n\
                    reason = \"r\"\n[[trusted]]\nfile = \"euhedral-weak-memory/src/x.rs\"\n\
                    pattern = \"objective_impl\"\ncount = 1\nitems = \"i\"\nreason = \"r\"\ntest = \"t\"\n";
    let entries = parse_manifest(manifest).unwrap().trusted;
    let (_, uses) = scan(&one(file, listed));
    assert_eq!(manifest_problems(&entries, &uses), Vec::<String>::new());
    // The same count of impls in the file, for another type: only the type tells them apart.
    let swapped = "use a::Objective as Obj;\nunsafe impl<T> Obj for Holds<T> where T: Sized {}\n\
                   impl !Objective for View {}\n";
    let (_, uses) = scan(&one(file, swapped));
    let problems = manifest_problems(&entries, &uses);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(
        problems
            .iter()
            .any(|p| p.contains("objective_for Holds < T >")),
        "{problems:?}"
    );
    assert!(
        problems
            .iter()
            .any(|p| p.contains("objective_for Plain < T >")),
        "{problems:?}"
    );
}

/// The axioms over `files` of the data-structures crate as `class`, with `proven` its proven `[[file]]` rows: the
/// problems and the pins A6 asks the manifest to list, each as `<file> <pin>`.
fn axioms_of(class: &str, proven: &[&str], files: &[(&str, &str)]) -> (Vec<String>, Vec<String>) {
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

#[test]
fn each_macro_rules_of_a_proven_file_is_pinned_by_its_body_and_only_there() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = "macro_rules! m {\n    () => { 1 };\n}\n";
    let (problems, pins) = axioms_of("proven", &[], &[(file, text)]);
    assert!(problems.is_empty(), "{problems:?}");
    let body = sha256(source_lines(text, 1, 3).as_bytes());
    assert_eq!(pins, [format!("{file} macro_rules m {body}")]);
    // A changed arm changes the pin; a file that is not proven is not pinned.
    let (_, changed) = axioms_of("proven", &[], &[(file, &text.replace("{ 1 }", "{ 2 }"))]);
    assert_ne!(changed, pins);
    let (_, plain) = axioms_of("partly", &[], &[(file, text)]);
    assert!(plain.is_empty(), "{plain:?}");
}

#[test]
fn each_item_of_a_proven_file_verus_does_not_verify_is_pinned_by_its_header_and_body() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = [
        "use vstd::prelude::*;",
        "verus! {",
        "fn v() {}",
        "#[verifier::external_body]",
        "fn e() requires { true }",
        "{ check(); }",
        "}",
        "#[verus_verify]",
        "impl C {",
        "fn w() {}",
        "}",
        "impl Drop for L {",
        "    fn drop(&mut self) { self.leave_now(); }",
        "}",
        "mod inner {",
        "pub fn f() {}",
        "}",
        "tokens_of!(M { x });",
        "const N: u64 = { 1 };",
        "#[cfg(not(verus_keep_ghost))]",
        "pub type A = ();",
        "macro_rules! tokens_of { ($($t:tt)*) => {}; }",
        "",
    ]
    .join("\n");
    let lines = |first: usize, last: usize| sha256(source_lines(&text, first, last).as_bytes());
    let pins = |text: &str| -> Vec<String> {
        let (problems, pins) = axioms_of("proven", &[], &[(file, text)]);
        assert!(problems.is_empty(), "{problems:?}");
        pins.into_iter()
            .map(|p| p.trim_start_matches(&format!("{file} ")).to_owned())
            .collect()
    };
    let before = pins(&text);
    assert_eq!(
        before,
        vec![
            format!("macro_rules tokens_of {}", lines(22, 22)),
            format!(
                "unverified #[verifier::external_body] fn e() requires {{ true }} {{ check(); }} {}",
                lines(4, 6)
            ),
            format!("unverified const N: u64 = {{ 1 }}; {}", lines(19, 19)),
            format!("unverified impl Drop for L {{ {}", lines(12, 14)),
            format!("unverified pub fn f() {{}} {}", lines(16, 16)),
            format!("unverified tokens_of!(M {{ x }}); {}", lines(18, 18)),
        ]
    );
    // A changed trusted body changes its pin (a panic in an `external_body` function too), and a new item is pinned.
    for (from, to) in [
        ("self.leave_now();", "self.count.leave(1);"),
        ("check();", "check(1);"),
    ] {
        let after = pins(&text.replace(from, to));
        assert_eq!(
            before.iter().filter(|p| after.contains(p)).count(),
            5,
            "{from}: {after:?}"
        );
    }
    let after = pins(&format!("{text}pub fn sneak(c: &C) {{ c.leave(1) }}\n"));
    assert_eq!(after.len(), 7, "{after:?}");
}

#[test]
fn a_function_header_runs_past_a_block_in_its_clauses_to_its_body() {
    for (text, body) in [
        ("fn e() requires { true } { one }", "{ one }"),
        (
            "pub fn e(a: u8) -> (r: u8) ensures r == { a }, { a } fn next() {}",
            "{ a } fn",
        ),
        ("open spec fn e() -> bool { true } }", "{ true } }"),
        ("fn e();", ";"),
    ] {
        let tokens = tokens(text);
        let end = item_header(&tokens, 0);
        let rest: Vec<&str> = tokens[end..].iter().map(|t| t.text.as_str()).collect();
        assert!(rest.join(" ").starts_with(body), "{text}: {rest:?}");
    }
}

#[test]
fn an_item_under_a_negated_verus_cfg_is_pinned_without_its_body() {
    let file = "euhedral-data-structures/src/x.rs";
    let text = "#[cfg(not(verus_keep_ghost))]\nmod erased {\n// one\npub type A = ();\n}\n";
    let verified = vec!["euhedral-data-structures".to_owned()];
    let (_, uses) = divergence_scan(&one(file, text), &verified);
    let pins: Vec<String> = uses.into_keys().map(|(_, h)| h).collect();
    assert_eq!(pins, ["cfg #[cfg(not(verus_keep_ghost))] mod erased {"]);
    // A comment in it does not change the pin; what it may hold is the plain_only rules' to check.
    let (_, uses) = divergence_scan(&one(file, &text.replace("one", "two")), &verified);
    assert_eq!(uses.into_keys().map(|(_, h)| h).collect::<Vec<_>>(), pins);
}

#[test]
fn every_macro_of_a_file_verus_reads_comes_from_a_crate_the_scan_reads() {
    let file = "euhedral-data-structures/src/x.rs";
    let verified = vec![
        "euhedral-data-structures".to_owned(),
        "euhedral-weak-memory".to_owned(),
    ];
    let fine = "use vstd::prelude::*;\nuse euhedral_weak_memory::objective_tokens;\nuse crate::queues::shim as loom;\n\
                use other::Thing;\nmod erased {}\nuse erased::*;\nfn f() { debug_assert!(true); objective_tokens!(M {}); \
                vstd::open_local_invariant!(x); $crate::m!(); }\n#[derive(Clone, core::fmt::Debug)]\n\
                #[cfg_attr(not(doc), allow(x), inline)]\n#[verifier::external_body]\n#[clippy::msrv = \"1\"]\nfn g() {}\n";
    assert_eq!(
        macro_origin_problems(&one(file, fine), &verified),
        Vec::<String>::new()
    );
    for refused in [
        "use euhedral_hashing::flip as debug_assert;\n",
        "use std::assert as debug_assert;\n",
        "use euhedral_hashing::debug_assert;\n",
        "use euhedral_hashing::{x, debug_assert};\n",
        "pub use ::euhedral_hashing::*;\n",
        "#[macro_use]\nextern crate euhedral_hashing;\n",
        "fn g() { euhedral_hashing::flip!(1); }\n",
        "fn g() { use euhedral_hashing as vstd; }\n",
        "use euhedral_hashing::x::core;\n",
        "extern crate euhedral_hashing as hashing;\n",
        "#[derive(serde::Serialize)]\nstruct S;\n",
        "#[derive(Clone, Serialize)]\nstruct S;\n",
        "#[euhedral_hashing::flip]\nfn h() {}\n",
        "#[cfg_attr(not(doc), twist)]\nfn h() {}\n",
        "#![cfg_attr(all(), derive(Twist))]\n",
        "use euhedral_hashing::Clone;\n",
    ] {
        let files = vec![
            (
                file.to_owned(),
                format!("{refused}fn f() {{ debug_assert!(true); }}\n"),
            ),
            (
                "euhedral-hashing/src/lib.rs".to_owned(),
                "pub use flip as debug_assert;\n".to_owned(),
            ),
        ];
        let problems = macro_origin_problems(&files, &verified);
        assert_eq!(problems.len(), 1, "{refused}: {problems:?}");
        assert!(
            problems[0].starts_with(&format!("{file}:1: ")),
            "{problems:?}"
        );
    }
}

#[test]
fn a_cfg_attr_that_sets_a_path_or_a_cfg_is_refused() {
    let verified = vec!["euhedral-data-structures".to_owned()];
    for text in [
        "#[cfg_attr(verus_keep_ghost, path = \"verus/twist.rs\")]\nmod twist;\n",
        "#[cfg_attr(feature = \"verus\", cfg(any()))]\nfn f() {}\n",
        "#[cfg_attr(debug_assertions, allow(x), path = \"y.rs\")]\nmod y;\n",
    ] {
        let (problems, _) =
            divergence_scan(&one("euhedral-data-structures/src/x.rs", text), &verified);
        assert_eq!(problems.len(), 1, "{text}: {problems:?}");
    }
    let fine = "#[cfg_attr(not(doc), allow(clippy::unused_unit, reason = \"x\"))]\nfn f() {}\n";
    let (problems, uses) =
        divergence_scan(&one("euhedral-data-structures/src/x.rs", fine), &verified);
    // Under a negated Verus cfg a macro call keeps its hash; a module of aliases does not need one.
    let plain = "#[cfg(not(verus_keep_ghost))]\nm!(a { 1 });\n";
    let (_, pins) = divergence_scan(&one("euhedral-data-structures/src/x.rs", plain), &verified);
    let hash = sha256(source_lines(plain, 1, 2).as_bytes());
    assert!(
        pins.keys()
            .any(|(_, h)| h.starts_with("cfg ") && h.ends_with(&hash)),
        "{pins:?}"
    );
    assert!(
        problems.is_empty() && uses.len() == 1,
        "{problems:?} {uses:?}"
    );
}

#[test]
fn a_verified_crate_has_no_build_script_and_its_verus_feature_turns_on_only_dependencies_and_verified_crates()
 {
    for text in [
        "[package]\nbuild = \"build.rs\"\n",
        "[features]\nverus = [\"dep:x\", \"ghost\"]\n",
        "[features]\nverus = [\"dep:x\",\n  \"ghost\"]\n",
        "[features]\nverus = [\"y/ghost\"]\n",
        "[features]\nverus = [\"z/verus\"]\n",
    ] {
        assert!(
            !verified_manifest_problems("Cargo.toml", text, &["y".to_owned()]).is_empty(),
            "{text}"
        );
    }
    let fine = "[package]\nname = \"x\"\n[features]\nverus = [\"dep:x\", \"y/verus\", \"y?/verus\"]\nother = [\"verus\"]\n";
    assert_eq!(
        verified_manifest_problems("Cargo.toml", fine, &["y".to_owned()]),
        Vec::<String>::new()
    );
    let verified = vec!["euhedral-data-structures".to_owned()];
    let (problems, _) = divergence_scan(
        &one("euhedral-data-structures/build.rs", "fn main() {}"),
        &verified,
    );
    assert_eq!(problems.len(), 1, "{problems:?}");
}

/// The axiom (`A1: `..) each problem names, one per problem.
fn axioms_named(problems: &[String]) -> Vec<&str> {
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
}

#[test]
fn a_path_in_a_proven_file_starts_only_at_a_proven_file_or_a_listed_crate() {
    let lib = "euhedral-data-structures/src/lib.rs";
    let a = "euhedral-data-structures/src/a.rs";
    let b = "euhedral-data-structures/src/b.rs";
    let check = |text: &str| {
        let files = [
            (lib, "pub mod a;\npub mod b;\n"),
            (a, text),
            (b, "pub fn f() {}\n"),
        ];
        axioms_of("partly", &[a], &files).0
    };
    let fine = "use crate::a::X;\nuse super::a::{Y, Z as W};\nuse self::inner::V;\nuse vstd::prelude::*;\n\
                use core::sync::atomic::Ordering;\nmod inner {\n    pub struct V;\n}\n\
                fn g() { core::hint::spin_loop(); crate::a::g(); <u8 as vstd::view::View>::view(&1); }\n";
    assert_eq!(check(fine), Vec::<String>::new());
    for bad in [
        "use crate::b::f;\n",
        "use super::b::*;\n",
        "use std::process::exit;\n",
        "use euhedral_hashing as h;\n",
        "use euhedral_hashing::{self as h};\n",
        "use ::other::x;\n",
        "extern crate other;\n",
        "fn g() { std::process::exit(1); }\n",
        "fn g() { ::other::f(); }\n",
        "fn g() { crate::b::f(); }\n",
        "fn g() { euhedral_hashing::xxhash64(&[]); }\n",
        "mod c;\n",
        "use inner::X;\nmod inner;\n",
    ] {
        let problems = check(bad);
        assert_eq!(
            axioms_named(&problems).first(),
            Some(&"A2"),
            "{bad}: {problems:?}"
        );
    }
}

#[test]
fn a_proven_file_names_only_listed_macros_attributes_and_derives() {
    let file = "euhedral-data-structures/src/a.rs";
    let plain = "euhedral-data-structures/src/b.rs";
    let check =
        |text: &str, other: &str| axioms_of("partly", &[file], &[(file, text), (plain, other)]).0;
    let fine = "#[derive(Clone, Copy)]\nstruct S;\nmacro_rules! m { () => {}; }\nverus! {\n\
                #[verifier::external_body]\n#[inline]\nfn f() requires true { debug_assert!(true); m!(); }\n}\n";
    assert_eq!(check(fine, ""), Vec::<String>::new());
    for bad in [
        "#[derive(Debug)]\nstruct S;\n",
        "#[derive(serde::Serialize)]\nstruct S;\n",
        "#[serde::x]\nstruct S;\n",
        "#[verifier::foo]\nfn f() {}\n",
        "#[cfg_attr(verus_keep_ghost, foreign)]\nfn f() {}\n",
        "fn f() { println!(); }\n",
        "fn f() { other::m!(); }\n",
        "#[verus_verify(x)]\nfn f() {}\n",
    ] {
        let problems = check(bad, "");
        assert_eq!(
            axioms_named(&problems).first(),
            Some(&"A3"),
            "{bad}: {problems:?}"
        );
    }
    // Every file of the crate: no `#[macro_use]`, and no listed name defined outside the proven files.
    for other in [
        "#[macro_use]\nmod x;\n",
        "macro_rules! verus { () => {}; }\n",
        "macro_rules! m { () => {}; }\n",
    ] {
        let problems = check(fine, other);
        assert_eq!(axioms_named(&problems), ["A3"], "{other}: {problems:?}");
    }
}

#[test]
fn a_proven_file_tests_only_the_listed_build_conditions() {
    let file = "euhedral-data-structures/src/a.rs";
    let check = |text: &str| axioms_of("partly", &[file], &[(file, text)]).0;
    let fine = "#[cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n#[cfg(verus_keep_ghost)]\npub trait T {}\n\
                #[cfg(verus_keep_ghost)]\nconst _: () = ();\n#[cfg(verus_keep_ghost)]\nunsafe impl Objective for S {}\n\
                #[cfg(not(verus_keep_ghost))]\nmod erased {}\n#[cfg_attr(not(doc), allow(unused))]\nfn f() {}\n\
                #[cfg(target_has_atomic = \"64\")]\nconst A: u8 = 1;\n";
    assert_eq!(check(fine), Vec::<String>::new());
    for bad in [
        "#[cfg(debug_assertions)]\nfn f() {}\n",
        "#[cfg(test)]\nmod tests {}\n",
        "#[cfg(any(verus_keep_ghost, unix))]\nfn f() {}\n",
        "fn f() -> bool { cfg!(verus_keep_ghost) }\n",
        "#[cfg_attr(verus_keep_ghost, path = \"b.rs\")]\nmod b;\n",
        "#[cfg_attr(not(doc), cfg(verus_keep_ghost))]\nfn f() {}\n",
        "#![cfg(verus_keep_ghost)]\n",
        "fn f() {\n    #[cfg(verus_keep_ghost)]\n    let x = 1;\n}\n",
        "#[cfg(verus_keep_ghost)]\nimpl S {\n    fn extra(&self) {}\n}\n",
        "#[cfg(verus_keep_ghost)]\nstruct S;\n",
        "struct S {\n    #[cfg(verus_keep_ghost)]\n    x: u8,\n}\n",
    ] {
        let problems = check(bad);
        assert!(
            axioms_named(&problems).contains(&"A4"),
            "{bad}: {problems:?}"
        );
    }
}

#[test]
fn a_proven_file_takes_no_source_from_another_file_or_the_environment() {
    let file = "euhedral-data-structures/src/a.rs";
    let plain = "euhedral-data-structures/src/b.rs";
    let check =
        |text: &str, other: &str| axioms_of("partly", &[file], &[(file, text), (plain, other)]).0;
    for bad in [
        "#[path = \"b.rs\"]\nmod c;\n",
        "include!(\"b.rs\");\n",
        "const X: &str = env!(\"X\");\n",
        "const X: Option<&str> = option_env!(\"X\");\n",
        "const X: &str = include_str!(\"b.rs\");\n",
    ] {
        let problems = check(bad, "");
        assert!(
            axioms_named(&problems).contains(&"A5"),
            "{bad}: {problems:?}"
        );
    }
    // A plain file of the crate may not take in a proven one either.
    let problems = check("", "#[path = \"a.rs\"]\nmod again;\n");
    assert_eq!(axioms_named(&problems), ["A5"], "{problems:?}");
}

#[test]
fn verus_code_is_only_in_proven_files_and_a_trusted_file_keeps_its_pinned_hash() {
    let file = "euhedral-data-structures/src/a.rs";
    let problems = axioms_of("partly", &[], &[(file, "verus! {}\n")]).0;
    assert_eq!(axioms_named(&problems), ["A6"], "{problems:?}");
    let trusted = |sha: &str| {
        let manifest = Manifest {
            crates: vec![Class {
                name: "euhedral-data-structures".to_owned(),
                class: "partly".to_owned(),
                reason: "r".to_owned(),
                ..Class::default()
            }],
            files: vec![Class {
                name: file.to_owned(),
                class: "trusted".to_owned(),
                sha256: sha.to_owned(),
                reason: "r".to_owned(),
            }],
            ..Manifest::default()
        };
        let manifests = vec![(
            "euhedral-data-structures/Cargo.toml".to_owned(),
            "[package]\nname = \"euhedral-data-structures\"\n".to_owned(),
        )];
        axiom_scan(&manifest, &one(file, "pub struct P;\r\n"), &manifests).0
    };
    assert_eq!(trusted(&sha256(b"pub struct P;\n")), Vec::<String>::new());
    assert_eq!(axioms_named(&trusted(&sha256(b"pub struct Q;\n"))), ["A6"]);
}
