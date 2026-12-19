//! The rules a file's label sets, read from its tokens (comments and strings dropped), with no name resolution:
//!
//! - proven: no attribute or name that makes Verus take code unchecked (only the `verifier::` attributes in
//!   `ALLOWED_VERIFIER`), no `assume` or `admit`, no build switch but `#[cfg(verus_keep_ghost)]` (and the lint-only
//!   `#[cfg_attr(not(doc), allow(..))]`), no `#[path]` or `include!`, and code only Verus compiles is spec or proof;
//! - plain: nothing of Verus at all (no `verus!`, `vstd`, `verifier::` or `#[verifier(..)]`, `verus_keep_ghost`, nor
//!   Verus's attribute macros).
//!
//! A trusted file may hold anything.

use super::tokens::Token;

/// The `verifier::` attributes a proven file may use: none of them switches checking off.
const ALLOWED_VERIFIER: &[&str] = &[
    "accept_recursive_types",
    "reject_recursive_types",
    "type_invariant",
    "opaque",
    "rlimit",
    "spinoff_prover",
    "loop_isolation",
];

/// Names with which Verus takes code without checking it.
const UNCHECKED: &[&str] = &[
    "axiom",
    "external",
    "external_body",
    "external_fn_specification",
    "external_type_specification",
    "external_trait_specification",
    "external_trait_extension",
];

/// Names that only Verus code uses: a plain file names none of them, nor `verus!` or a `verifier` path or attribute.
const VERUS_NAMES: &[&str] = &[
    "vstd",
    "verus_keep_ghost",
    "verus_verify",
    "verus_spec",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
];

/// The keywords that may stand before `fn` in a function's head.
const FN_HEAD: &[&str] = &[
    "pub",
    "(",
    ")",
    "crate",
    "super",
    "self",
    "in",
    "::",
    "open",
    "closed",
    "spec",
    "proof",
    "uninterp",
    "broadcast",
    "tracked",
    "exec",
    "const",
    "unsafe",
    "async",
    "extern",
    "default",
];

/// The problems of a proven file, each with its line. `ghost_only`: only Verus compiles the file (it sits in a `verus/`
/// folder or is mounted under `#[cfg(verus_keep_ghost)]`), so all of it is held to the Verus-only rule.
pub(super) fn proven_problems(tokens: &[Token], ghost_only: bool) -> Vec<(usize, String)> {
    let text = |at: usize| tokens.get(at).map_or("", |t| t.text.as_str());
    let before = |at: usize, back: usize| at.checked_sub(back).map_or("", text);
    let machine = machine_ranges(tokens);
    let mut problems = Vec::new();
    let mut add = |at: usize, rule: &str, what: String| {
        problems.push((tokens[at].line, format!("{rule}: {what}")));
    };
    for (at, token) in tokens.iter().enumerate() {
        let name = token.text.as_str();
        if name == "verifier" {
            let attribute = if text(at + 1) == "::" || text(at + 1) == "(" {
                text(at + 2)
            } else {
                ""
            };
            if !ALLOWED_VERIFIER.contains(&attribute) {
                add(
                    at,
                    "unchecked code",
                    format!(
                        "`verifier::{attribute}` is not one of the attributes a proven file may use ({}); code Verus \
                     does not check belongs in a trusted file",
                        ALLOWED_VERIFIER.join(", ")
                    ),
                );
            }
        } else if UNCHECKED.contains(&name) {
            add(
                at,
                "unchecked code",
                format!("`{name}` makes Verus take code unchecked; it belongs in a trusted file"),
            );
        } else if name.starts_with("assume") || name.starts_with("admit") {
            add(
                at,
                "assumption",
                format!(
                    "`{name}` takes a fact without proof; write it as a named axiom in a trusted file"
                ),
            );
        } else if name == "cfg" {
            let keep_ghost = before(at, 1) == "["
                && text(at + 1) == "("
                && text(at + 2) == "verus_keep_ghost"
                && text(at + 3) == ")";
            if !keep_ghost {
                add(
                    at,
                    "build switch",
                    "only `#[cfg(verus_keep_ghost)]` may switch code in a proven file".to_owned(),
                );
            }
        } else if name == "cfg_attr" {
            let lint_only = ["(", "not", "(", "doc", ")", ",", "allow", "("]
                .iter()
                .enumerate()
                .all(|(k, want)| text(at + 1 + k) == *want);
            if !lint_only {
                add(
                    at,
                    "build switch",
                    "only `#[cfg_attr(not(doc), allow(..))]`, which changes a lint, may use \
                     `cfg_attr` in a proven file"
                        .to_owned(),
                );
            }
        } else if name == "verus_keep_ghost" {
            if before(at, 1) != "(" || before(at, 2) != "cfg" {
                add(
                    at,
                    "build switch",
                    "`verus_keep_ghost` only in `#[cfg(verus_keep_ghost)]`".to_owned(),
                );
            }
        } else if (name == "path" && before(at, 1) == "[" && text(at + 1) == "=")
            || (name.starts_with("include") && text(at + 1) == "!")
        {
            add(
                at,
                "other source",
                format!("`{name}` takes code from a file that carries no label of its own"),
            );
        }
    }
    for (at, what) in ghost_only_problems(tokens, ghost_only, &machine) {
        problems.push((tokens[at].line, format!("Verus-only code: {what}")));
    }
    problems
}

/// The problems of a plain file: any name of Verus, or `verus!`.
pub(super) fn plain_problems(tokens: &[Token]) -> Vec<(usize, String)> {
    tokens
        .iter()
        .enumerate()
        .filter(|(at, token)| {
            let next = tokens.get(at + 1).map_or("", |t| t.text.as_str());
            let previous = at.checked_sub(1).map_or("", |k| tokens[k].text.as_str());
            match token.text.as_str() {
                // A plain name elsewhere (a TLS certificate `verifier`); Verus's is a path or an attribute.
                "verifier" => next == "::" || previous == "[",
                "verus" => next == "!",
                name => VERUS_NAMES.contains(&name),
            }
        })
        .map(|(_, token)| {
            (
                token.line,
                format!(
                    "Verus in a plain file: `{}`; label the file `proven` or `trusted`, or remove it",
                    token.text
                ),
            )
        })
        .collect()
}

/// The `#[cfg(verus_keep_ghost)] mod name;` declarations of a file: the modules only Verus compiles.
pub(super) fn ghost_mounts(tokens: &[Token]) -> Vec<String> {
    let mut found = Vec::new();
    for at in 0..tokens.len() {
        if !is_keep_ghost_attribute(tokens, at) {
            continue;
        }
        let item = skip_attributes_and_visibility(tokens, at + 7);
        let text = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
        if text(item) == "mod" && text(item + 2) == ";" {
            found.push(text(item + 1).to_owned());
        }
    }
    found
}

/// Whether `#[cfg(verus_keep_ghost)]` starts at `at` (7 tokens).
fn is_keep_ghost_attribute(tokens: &[Token], at: usize) -> bool {
    ["#", "[", "cfg", "(", "verus_keep_ghost", ")", "]"]
        .iter()
        .enumerate()
        .all(|(k, want)| tokens.get(at + k).is_some_and(|t| t.text == *want))
}

/// The index of the item's keyword after `at`: past attributes (`#[..]`) and a visibility (`pub`, `pub(..)`).
fn skip_attributes_and_visibility(tokens: &[Token], mut at: usize) -> usize {
    let text = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
    loop {
        let opens =
            (text(at) == "#" && text(at + 1) == "[") || (text(at) == "pub" && text(at + 1) == "(");
        if opens {
            at = close_of(tokens, at + 1) + 1;
        } else if text(at) == "pub" {
            at += 1;
        } else {
            return at;
        }
    }
}

/// The index of the bracket that closes the one at `open`, or the last token.
fn close_of(tokens: &[Token], open: usize) -> usize {
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().skip(open) {
        match token.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return at;
                }
            }
            _ => {}
        }
    }
    tokens.len().saturating_sub(1)
}

/// The token ranges inside `tokenized_state_machine!(..)`, whose transitions the macro turns into proof code.
fn machine_ranges(tokens: &[Token]) -> Vec<(usize, usize)> {
    (0..tokens.len())
        .filter(|&at| {
            tokens[at].text == "tokenized_state_machine"
                && tokens.get(at + 1).is_some_and(|t| t.text == "!")
        })
        .map(|at| (at + 2, close_of(tokens, at + 2)))
        .collect()
}

/// Whether the function whose `fn` is at `at` is spec or proof code, from the keywords of its head.
fn is_ghost_fn(tokens: &[Token], at: usize) -> bool {
    tokens[..at]
        .iter()
        .rev()
        .take_while(|t| FN_HEAD.contains(&t.text.as_str()))
        .any(|t| t.text == "spec" || t.text == "proof")
}

/// Verus-only code that is not spec or proof: in a `ghost_only` file, any function, `const` or `static` that is not
/// (outside a state machine); elsewhere, an item under `#[cfg(verus_keep_ghost)]` that is not a `use`, a `mod` or a
/// spec or proof function.
fn ghost_only_problems(
    tokens: &[Token],
    ghost_only: bool,
    machine: &[(usize, usize)],
) -> Vec<(usize, String)> {
    let text = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
    let in_machine = |at: usize| machine.iter().any(|&(open, close)| open < at && at < close);
    let mut problems = Vec::new();
    if ghost_only {
        for at in 0..tokens.len() {
            if in_machine(at) {
                continue;
            }
            let defines_fn = text(at) == "fn" && tokens.get(at + 1).is_some_and(|t| t.text != "(");
            if defines_fn && !is_ghost_fn(tokens, at) {
                problems.push((
                    at,
                    format!(
                        "`fn {}` runs; only Verus compiles this file, so it holds spec and \
                                            proof code only",
                        text(at + 1)
                    ),
                ));
            }
            let generic = at > 0 && (text(at - 1) == "<" || text(at - 1) == ",");
            let value = (text(at) == "const"
                && text(at + 1) != "fn"
                && !generic
                && (at == 0 || text(at - 1) != "spec"))
                || text(at) == "static";
            if value {
                problems.push((
                    at,
                    format!(
                        "`{}` is a value the program holds; only Verus compiles this file, so \
                                            it holds spec and proof code only",
                        text(at)
                    ),
                ));
            }
        }
        return problems;
    }
    for at in 0..tokens.len() {
        if !is_keep_ghost_attribute(tokens, at) {
            continue;
        }
        let item = skip_attributes_and_visibility(tokens, at + 7);
        if text(item) == "use" || text(item) == "mod" {
            continue;
        }
        let head_end = (item..tokens.len())
            .find(|&k| matches!(text(k), "{" | ";" | "="))
            .unwrap_or(tokens.len());
        let ghost_fn = (item..head_end)
            .find(|&k| text(k) == "fn")
            .is_some_and(|k| is_ghost_fn(tokens, k));
        if !ghost_fn {
            problems.push((
                item,
                "an item under `#[cfg(verus_keep_ghost)]` in a proven file must be a `use`, a \
                                  `mod` or a spec or proof function"
                    .to_owned(),
            ));
        }
    }
    problems
}
