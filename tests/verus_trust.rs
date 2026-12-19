//! The Verus proofs rest on a few trusted items. This scan keeps them few and listed: it reads every source file of every
//! workspace member as tokens (comments and strings dropped) and checks, outside `euhedral-weak-memory/src`, that
//!
//! 1. no `Objective` impl is written by hand (the `objective_tokens!` macro checks one before it writes it),
//! 2. nothing names vstd's sequentially consistent atomics or its unbounded `AtomicInvariant` (the weak-memory atomics
//!    and `ObjectiveInvariant` are the way in),
//! 3. no struct, enum or type alias holds a thread's view (`ViewSeen`, `ReleaseViewSeen`, `AcquireViewSeen`): a view
//!    moves through function arguments only.
//!
//! In every member, including that crate, each use of a trust-adding construct (an `external` attribute, an assumption,
//! an axiom, a made-up view or token) is listed in `euhedral-weak-memory/tests/verus-trusted.toml` with its count, the items, the reason and the
//! test that covers it, and every listed entry is still present. So a new trusted item shows up in the manifest diff,
//! which the owner sees.
//!
//! The scan reads unexpanded source: it catches mistakes and is not a defence against someone who hides a use behind a
//! macro or a rename. The checks that stop that are the owner's merge approval for these crates and the manifest diff.

use std::collections::BTreeMap;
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
                    i += hashes;
                    break;
                }
            }
        } else if c == '"' || (c == 'b' && chars.get(i + 1) == Some(&'"')) {
            i += if c == 'b' { 2 } else { 1 };
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    i += 1;
                }
                line += usize::from(chars.get(i) == Some(&'\n'));
                i += 1;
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
];

/// Every use of a trust-adding construct in the tokens: (pattern, line).
fn trust_uses(tokens: &[Token]) -> Vec<(&'static str, usize)> {
    let mut found = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let line = token.line;
        let word = token.text.as_str();
        // `verifier::name` and `verifier(name)`, whichever attribute wraps them.
        if word == "verifier" && (is(tokens, i + 1, "::") || is(tokens, i + 1, "(")) {
            let name = tokens.get(i + 2).map_or("", |t| t.text.as_str());
            if let Some(pattern) = TRUST_PATTERNS[..6].iter().find(|p| **p == name) {
                found.push((*pattern, line));
            }
        }
        // vstd's `assume(..)`, `admit()` and `Tracked::assume_new()`, not a method of the same name.
        let method = i > 0 && is(tokens, i - 1, ".");
        let call = match word {
            "assume" | "assume_new" => is(tokens, i + 1, "("),
            "admit" => is(tokens, i + 1, "(") && is(tokens, i + 2, ")"),
            _ => false,
        };
        if call && !method {
            found.push((
                TRUST_PATTERNS
                    .iter()
                    .find(|p| **p == word)
                    .copied()
                    .unwrap_or(""),
                line,
            ));
        }
        if word == "axiom" && is(tokens, i + 1, "fn") {
            found.push(("axiom", line));
        }
        if matches!(word, "ViewSeen" | "ReleaseViewSeen" | "AcquireViewSeen")
            && is(tokens, i + 1, "::")
            && is(tokens, i + 2, "new")
        {
            found.push(("view_new", line));
        }
        if word == "Objective" && is(tokens, i + 1, "for") && !(i > 0 && is(tokens, i - 1, "!")) {
            found.push(("objective_impl", line));
        }
    }
    found
}

/// The names that only `euhedral-weak-memory` may use or write. (`vstd::atomic` has the sequentially consistent atomics.)
const BANNED_NAMES: &[&str] = &[
    "AtomicInvariant",
    "atomic_ghost",
    "atomic_with_ghost",
    "struct_with_invariants",
];

/// vstd's macros that open an invariant. Outside the weak-memory crate they may open only an objective one, whose
/// invariant is reached through `inner()`.
const OPENERS: &[&str] = &["open_atomic_invariant", "open_atomic_invariant_in_proof"];

/// Whether the invariant opened by the macro call at `at` is written `<expr>.inner() => ..`.
fn opens_through_inner(tokens: &[Token], at: usize) -> bool {
    if !(is(tokens, at + 1, "!") && is(tokens, at + 2, "(")) {
        return false;
    }
    let Some(arrow) =
        (at + 3..tokens.len()).find(|i| is(tokens, *i, "=") && is(tokens, i + 1, ">"))
    else {
        return false;
    };
    arrow >= 4
        && is(tokens, arrow - 1, ")")
        && is(tokens, arrow - 2, "(")
        && is(tokens, arrow - 3, "inner")
        && is(tokens, arrow - 4, ".")
}

fn is_vstd_atomic_path(tokens: &[Token], at: usize) -> bool {
    is(tokens, at, "vstd")
        && is(tokens, at + 1, "::")
        && (is(tokens, at + 2, "atomic") || is(tokens, at + 2, "rwlock"))
}

/// A problem found outside the weak-memory crate: (what, line).
fn outside_problems(tokens: &[Token]) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let word = token.text.as_str();
        let line = token.line;
        if BANNED_NAMES.contains(&word) || is_vstd_atomic_path(tokens, i) {
            found.push((format!("uses the banned name `{word}`"), line));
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

/// One entry of `euhedral-weak-memory/tests/verus-trusted.toml`.
#[derive(Debug, Default, Clone, PartialEq)]
struct Entry {
    file: String,
    pattern: String,
    count: usize,
    items: String,
    reason: String,
    test: String,
}

/// Reads the manifest: `[[trusted]]` tables of `key = "text"` and `count = N` lines, and nothing else.
fn parse_manifest(text: &str) -> Result<Vec<Entry>, String> {
    let mut entries: Vec<Entry> = Vec::new();
    for (number, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "[[trusted]]" {
            entries.push(Entry::default());
            continue;
        }
        let at = format!("verus-trusted.toml:{}", number + 1);
        let entry = entries
            .last_mut()
            .ok_or(format!("{at}: a line before the first `[[trusted]]`"))?;
        let (key, value) = line
            .split_once('=')
            .ok_or(format!("{at}: not `key = value`"))?;
        let (key, value) = (key.trim(), value.trim());
        if key == "count" {
            entry.count = value
                .parse()
                .map_err(|_| format!("{at}: `count` is not a number"))?;
            continue;
        }
        let text = value
            .strip_prefix('"')
            .and_then(|v| v.strip_suffix('"'))
            .ok_or(format!("{at}: `{key}` is not a quoted string"))?;
        let field = match key {
            "file" => &mut entry.file,
            "pattern" => &mut entry.pattern,
            "items" => &mut entry.items,
            "reason" => &mut entry.reason,
            "test" => &mut entry.test,
            _ => return Err(format!("{at}: unknown key `{key}`")),
        };
        *field = text.to_owned();
    }
    Ok(entries)
}

/// What is wrong with the manifest against the uses found: (file, pattern) -> count.
fn manifest_problems(entries: &[Entry], uses: &BTreeMap<(String, String), usize>) -> Vec<String> {
    let mut problems = Vec::new();
    let mut listed: BTreeMap<(String, String), usize> = BTreeMap::new();
    for e in entries {
        let key = (e.file.clone(), e.pattern.clone());
        if !TRUST_PATTERNS.contains(&e.pattern.as_str()) {
            problems.push(format!("{}: unknown pattern `{}`", e.file, e.pattern));
        }
        for (name, value) in [
            ("items", &e.items),
            ("reason", &e.reason),
            ("test", &e.test),
        ] {
            if value.trim().is_empty() {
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
        match listed.get(&(file.clone(), pattern.clone())) {
            None => problems.push(format!(
                "{file}: {count} use(s) of `{pattern}` are not in euhedral-weak-memory/tests/verus-trusted.toml"
            )),
            Some(n) if n != count => {
                problems.push(format!(
                    "{file}: `{pattern}` is used {count} time(s) but listed {n}"
                ));
            }
            Some(_) => {}
        }
    }
    for (file, pattern) in listed.keys() {
        if !uses.contains_key(&(file.clone(), pattern.clone())) {
            problems.push(format!("{file}: `{pattern}` is listed but no longer used"));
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

fn collect(dir: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            // The probes are cases Verus must reject, and `target` holds build output.
            if !matches!(
                path.file_name().and_then(|n| n.to_str()),
                Some("probes" | "target")
            ) {
                collect(&path, found);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            found.push(path);
        }
    }
}

const LAYER: &str = "euhedral-weak-memory/src/";

/// Every source file of every member: (path relative to the workspace, text).
fn sources() -> Vec<(String, String)> {
    let root = workspace();
    let mut out = Vec::new();
    for member in members() {
        let mut files = Vec::new();
        collect(&root.join(&member), &mut files);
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

/// Everything the scan finds in `files`: the problems, and the count of each trusted use per (file, pattern).
fn scan(files: &[(String, String)]) -> (Vec<String>, BTreeMap<(String, String), usize>) {
    let mut problems = Vec::new();
    let mut uses: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (path, text) in files {
        let tokens = tokens(text);
        if !path.starts_with(LAYER) {
            for (what, line) in outside_problems(&tokens) {
                problems.push(format!("{path}:{line}: {what}"));
            }
        }
        for (pattern, _) in trust_uses(&tokens) {
            *uses.entry((path.clone(), pattern.to_owned())).or_default() += 1;
        }
    }
    (problems, uses)
}

#[test]
fn nothing_outside_the_layer_breaks_the_rules() {
    let (problems, _) = scan(&sources());
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_manifest_lists_every_trusted_use_and_nothing_else() {
    let manifest =
        fs::read_to_string(workspace().join("euhedral-weak-memory/tests/verus-trusted.toml"))
            .unwrap();
    let entries = parse_manifest(&manifest).unwrap();
    let (_, uses) = scan(&sources());
    let problems = manifest_problems(&entries, &uses);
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
        "struct_with_invariants!{ struct S {} }",
        "open_atomic_invariant!(&i => g => {});",
        "let a: PAtomicU64;",
        "let a: PAtomicI32;",
        "let a: PAtomicBool;",
        "use vstd::rwlock::RwLock;",
        "unsafe impl Objective for T {}",
    ] {
        let (outside, _) = scan(&one("euhedral-data-structures/src/x.rs", text));
        assert_eq!(outside.len(), 1, "{text}: {outside:?}");
        let (inside, _) = scan(&one("euhedral-weak-memory/src/x.rs", text));
        assert!(inside.is_empty(), "{text}: {inside:?}");
    }
    let (fine, _) = scan(&one(
        "euhedral-data-structures/src/x.rs",
        "let a: PAtomicWeakU64; open_atomic_invariant!(self.inv.borrow().inner() => g => {});",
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
    let entries = parse_manifest(text).unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].count, 2);
    assert!(parse_manifest("file = \"a\"\n").is_err());
    assert!(parse_manifest("[[trusted]]\nfile = a\n").is_err());
    assert!(parse_manifest("[[trusted]]\nbogus = \"a\"\n").is_err());
    assert!(parse_manifest("[[trusted]]\ncount = many\n").is_err());
}
