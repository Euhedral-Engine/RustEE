//! Path helpers over tokens: `use` trees and the names they bind, the path at a token, macro call paths and attribute
//! names.

use super::items::comma_parts;
use super::tokens::{Token, is, is_ident_start};

/// Reads the path tree that follows `prefix::` from `at` (an identifier, a `*` or a `{..}` group), pushing every full
/// path it names. Returns the index after it.
pub(super) fn path_tree(tokens: &[Token], at: usize, prefix: &str, out: &mut Vec<String>) -> usize {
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

/// Words that can stand before `!` without calling a macro (`if !(..)`).
pub(super) const KEYWORDS: &[&str] = &[
    "if", "while", "match", "return", "in", "let", "else", "break", "yield", "as", "mut", "move",
];

/// The path of the macro that token `at` calls (`a::b!(..)` at `b`), from its first segment; `None` when `at` calls none.
pub(super) fn macro_call_path(tokens: &[Token], at: usize) -> Option<Vec<&str>> {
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

/// The names the `use` tree at `at` binds after `prefix`, each with the path it names (ending in `*` for a glob).
/// Returns the index after the tree.
pub(super) fn use_bindings(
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

/// The path at `at` (`a::b::c`) and the token after it.
pub(super) fn path_at(tokens: &[Token], mut at: usize) -> (Vec<&str>, usize) {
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

/// The attributes, and separately the derives, the attribute at `at` (`#[..]` or `#![..]`) names, with those a
/// `cfg_attr` in it applies.
pub(super) fn attribute_names<'a>(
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

/// The use trees of a file: (first token after `use`, the index of its `;`).
pub(super) fn use_trees(tokens: &[Token]) -> Vec<(usize, usize)> {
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
