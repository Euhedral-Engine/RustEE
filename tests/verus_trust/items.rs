//! Item helpers over tokens: brace groups, item headers, bodies and ends, and the source lines an item spans.

use super::tokens::{Token, is, is_ident_start, tokens};

/// The tokens of the body of the `struct`, `enum` or `type` at `at`: what follows the name up to the closing brace or
/// parenthesis, or to the `;` of an alias.
pub(super) fn item_body(tokens: &[Token], at: usize) -> Option<&[Token]> {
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

/// The tokens from the bracket at `at` to its matching close; to the end when it has none, so an unbalanced body is
/// read whole.
pub(super) fn group(tokens: &[Token], at: usize) -> &[Token] {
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

/// The source lines `first..=last` (from 1), with each run of whitespace made one space.
pub(super) fn source_lines(text: &str, first: usize, last: usize) -> String {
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
pub(super) const ITEM_WORDS: &[&str] = &[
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
pub(super) const FN_WORDS: &[&str] = &[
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
pub(super) fn item_header(tokens: &[Token], at: usize) -> usize {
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
pub(super) fn function_body(tokens: &[Token], at: usize) -> usize {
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
pub(super) fn item_end(tokens: &[Token], end: usize) -> usize {
    if is(tokens, end, "{") {
        end + group(tokens, end).len().max(1) - 1
    } else {
        end
    }
}

/// The token ranges between the top-level commas of the group that opens at `open`.
pub(super) fn comma_parts(tokens: &[Token], open: usize) -> Vec<(usize, usize)> {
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

/// The tokens after the attributes and visibility of the item at `at`.
pub(super) fn after_attributes(tokens: &[Token], mut at: usize) -> usize {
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

/// The index of the last token of the item whose attributes start at `at`, within `to`.
pub(super) fn item_last(tokens: &[Token], at: usize, to: usize) -> usize {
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
