//! The rules a file's label sets, read from its tokens (comments and strings dropped), with no name resolution:
//!
//! - proven: no attribute or name that makes Verus take code unchecked (only the `verifier::` attributes in
//!   `ALLOWED_VERIFIER`), no `assume` or `admit`, no build switch but `#[cfg(verus_keep_ghost)]` (and the lint-only
//!   `#[cfg_attr(not(doc), allow(..))]`), no `#[path]` or `include!`, code only Verus compiles is spec or proof and an
//!   item under `#[cfg(verus_keep_ghost)]` is no inline module; outside the exempt folder, a `vstd` path is one on
//!   `ALLOWED_VSTD`, written whole, and vstd's invariant macros are not used;
//! - plain: nothing of Verus at all (no `verus!`, `vstd`, `verifier::` or `#[verifier(..)]`, `verus_keep_ghost`, nor
//!   Verus's attribute macros).
//!
//! A trusted file may hold anything.

use super::tokens::{Token, is_ident_start};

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

/// The `vstd` paths a proven file outside the exempt folder may name, each written whole (no brace group or glob but
/// `prelude::*`): vstd's sequentially consistent atomics and its raw invariants are not among them.
const ALLOWED_VSTD: &[&str] = &[
    "vstd::arithmetic::div_mod::lemma_add_mod_noop_right",
    "vstd::arithmetic::div_mod::lemma_small_div_converse",
    "vstd::arithmetic::div_mod::lemma_small_mod",
    "vstd::arithmetic::power2::lemma_pow2_adds",
    "vstd::arithmetic::power2::lemma_pow2_pos",
    "vstd::arithmetic::power2::lemma_pow2_strictly_increases",
    "vstd::arithmetic::power2::lemma_pow2_unfold",
    "vstd::arithmetic::power2::pow2",
    "vstd::arithmetic::power::pow",
    "vstd::bits::lemma_u128_shr_is_div",
    "vstd::bits::lemma_u64_low_bits_mask_is_mod",
    "vstd::bits::lemma_u64_pow2_no_overflow",
    "vstd::bits::lemma_u64_shl_is_mul",
    "vstd::bits::lemma_u64_shr_is_div",
    "vstd::bits::low_bits_mask",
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
    "vstd::resource::frac::FracGhost",
    "vstd::resource::ghost_var::GhostVar",
    "vstd::seq_lib::lemma_seq_contains_after_push",
    "vstd::seq_lib::lemma_seq_take_contains",
    "vstd::seq_lib::lemma_seq_take_index",
    "vstd::seq_lib::lemma_seq_take_len",
    "vstd::set_lib::range_set_properties",
    "vstd::std_specs::bits::axiom_u64_leading_zeros",
    "vstd::std_specs::bits::u64_leading_zeros",
    "vstd::std_specs::cmp::PartialEqSpecImpl",
    "vstd::std_specs::iter::DoubleEndedIteratorSpecImpl",
    "vstd::std_specs::iter::ExactSizeIteratorSpecImpl",
    "vstd::std_specs::iter::IteratorSpec",
    "vstd::std_specs::iter::IteratorSpecImpl",
    "vstd::std_specs::vec::axiom_spec_len",
    "vstd::tokens::InstanceId",
    "vstd::wrapping::i64_specs::wrapping_add",
    "vstd::wrapping::i64_specs::wrapping_sub",
];

/// vstd's prelude macros that build an invariant directly; a proven file outside the exempt folder uses neither.
const INVARIANT_MACROS: &[&str] = &["struct_with_invariants", "atomic_with_ghost"];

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
/// folder or is mounted under `#[cfg(verus_keep_ghost)]`), so all of it is held to the Verus-only rule. `listed_vstd`:
/// the file is outside the exempt folder, so it names only the `vstd` paths on `ALLOWED_VSTD`.
pub(super) fn proven_problems(
    path: &str,
    tokens: &[Token],
    ghost_only: bool,
    listed_vstd: bool,
    unit_test_mount: Option<usize>,
) -> Vec<(usize, String)> {
    let text = |at: usize| tokens.get(at).map_or("", |t| t.text.as_str());
    let before = |at: usize, back: usize| at.checked_sub(back).map_or("", text);
    let machine = machine_ranges(tokens);
    let mut problems = Vec::new();
    if path == "euhedral-data-structures/src/sync/waiters/registrations.rs"
        && !single_wake_entry(tokens)
    {
        problems.push((
            1,
            "waiter wake entry: wake_all must acquire and consume exactly one list lease"
                .to_owned(),
        ));
    }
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
            let waiter_loop = attribute == "exec_allows_no_decreases_clause"
                && at
                    .checked_sub(13)
                    .is_some_and(|start| allows_waiter_loop(path, tokens, start));
            let prophetic = attribute == "prophetic"
                && at.checked_sub(2).is_some_and(|start| {
                    allows_owned_write_transition(path, tokens, start)
                        || allows_collection_prophecy(path, tokens, start)
                });
            if !ALLOWED_VERIFIER.contains(&attribute) && !waiter_loop && !prophetic {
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
            if !keep_ghost && unit_test_mount != Some(token.line) {
                add(
                    at,
                    "build switch",
                    "only `#[cfg(verus_keep_ghost)]` and the paired unit-test module may switch code in a proven file".to_owned(),
                );
            }
        } else if name == "cfg_attr" {
            let lint_only = ["(", "not", "(", "doc", ")", ",", "allow", "("]
                .iter()
                .enumerate()
                .all(|(k, want)| text(at + 1 + k) == *want);
            if !lint_only
                && !at
                    .checked_sub(2)
                    .is_some_and(|start| allows_waiter_loop(path, tokens, start))
            {
                add(
                    at,
                    "build switch",
                    "only `#[cfg_attr(not(doc), allow(..))]`, which changes a lint, may use \
                     `cfg_attr` in a proven file"
                        .to_owned(),
                );
            }
        } else if name == "verus_keep_ghost" {
            let keep_ghost = before(at, 1) == "(" && before(at, 2) == "cfg";
            if !keep_ghost
                && !at
                    .checked_sub(4)
                    .is_some_and(|start| allows_waiter_loop(path, tokens, start))
            {
                add(
                    at,
                    "build switch",
                    "`verus_keep_ghost` only in `#[cfg(verus_keep_ghost)]`".to_owned(),
                );
            }
        } else if listed_vstd && name == "vstd" {
            let path = vstd_path(tokens, at);
            if !ALLOWED_VSTD.contains(&path.as_str()) {
                add(
                    at,
                    "vstd name",
                    format!(
                        "`{path}` is not on `ALLOWED_VSTD` (verus_trust/rules.rs); name each allowed path whole, \
                         with no brace group or glob but `prelude::*`"
                    ),
                );
            }
        } else if listed_vstd && INVARIANT_MACROS.contains(&name) {
            add(
                at,
                "vstd name",
                format!("`{name}` builds a vstd invariant directly; only the exempt folder may"),
            );
        } else if (name == "path"
            && before(at, 1) == "["
            && text(at + 1) == "="
            && unit_test_mount.map(|line| line + 1) != Some(token.line))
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

/// A public wake has one checked acquisition and one consuming transition.
fn single_wake_entry(tokens: &[Token]) -> bool {
    let expected = super::tokens::tokens(
        "pub fn wake_all(&self) { let _wake = LockedList::acquire(self).wake_all(); proof_with! { |= _wake } () }",
    );
    let mut entries = tokens.windows(3).enumerate().filter(|(_, window)| {
        window
            .iter()
            .map(|token| token.text.as_str())
            .eq(["pub", "fn", "wake_all"])
    });
    let Some((start, _)) = entries.next() else {
        return false;
    };
    entries.next().is_none()
        && implementation_item(tokens, start, &["impl", "Waiters", "{"])
        && tokens[start..]
            .iter()
            .take(expected.len())
            .map(|token| &token.text)
            .eq(expected.iter().map(|token| &token.text))
}

/// The two parks can wait indefinitely. Every other verified executable loop needs a bound.
fn allows_waiter_loop(path: &str, tokens: &[Token], start: usize) -> bool {
    if path != "euhedral-data-structures/src/sync/waiters/wait.rs" {
        return false;
    }
    let token = |at: usize| tokens.get(at).map_or("", |t| t.text.as_str());
    let prefix = [
        "#",
        "[",
        "cfg_attr",
        "(",
        "verus_keep_ghost",
        ",",
        "verifier",
        "::",
        "loop_isolation",
        "(",
        "false",
        ")",
        ",",
        "verifier",
        "::",
        "exec_allows_no_decreases_clause",
        ")",
        "]",
        "pub",
        "fn",
    ];
    if !prefix
        .iter()
        .enumerate()
        .all(|(offset, want)| token(start + offset) == *want)
        || !matches!(
            token(start + prefix.len()),
            "park_until" | "park_until_deadline"
        )
    {
        return false;
    }
    implementation_item(tokens, start, &["impl", "Waiters", "{"])
}

/// The callback contract names the final state of its mutable argument.
fn allows_owned_write_transition(path: &str, tokens: &[Token], start: usize) -> bool {
    const DECLARATION: &[&str] = &[
        "#",
        "[",
        "verifier",
        "::",
        "prophetic",
        "]",
        "pub",
        "open",
        "spec",
        "fn",
        "write_transition",
        "<",
        "R",
        ",",
        "F",
        ":",
        "FnOnce",
        "(",
        "&",
        "mut",
        "T",
        ")",
        "-",
        ">",
        "R",
        ">",
        "(",
        "f",
        ":",
        "F",
        ",",
        "before",
        ":",
        "T",
        ",",
        "after",
        ":",
        "T",
        ",",
        "result",
        ":",
        "R",
        ")",
        "-",
        ">",
        "bool",
        "{",
    ];
    path == "euhedral-data-structures/src/sync/owned.rs"
        && tokens[start..]
            .iter()
            .take(DECLARATION.len())
            .map(|token| token.text.as_str())
            .eq(DECLARATION.iter().copied())
        && implementation_item(
            tokens,
            start,
            &["impl", "<", "T", ">", "Owned", "<", "T", ">", "{"],
        )
}

/// Collection iterator and callback specs describe values observed at a later step.
fn allows_collection_prophecy(path: &str, tokens: &[Token], start: usize) -> bool {
    let Some(relative) = path.strip_prefix("euhedral-data-structures/src/") else {
        return false;
    };
    let names: &[&str] = match relative {
        "collections/indexed_heap.rs" => &[
            "clones_preserve_key_order",
            "inner_remaining",
            "remaining_pairs",
        ],
        "collections/intrusive_list.rs" => &["reliable"],
        "collections/slab/iter_mut.rs" => &["slots_later", "keeps_slot_links", "future_values"],
        "collections/verus/intrusive_list.rs" => &["selects", "reads"],
        "collections/verus/indexed_heap.rs"
        | "collections/verus/slab.rs"
        | "collections/verus/u32_slot_map.rs" => &["remaining", "produces", "peek"],
        "queues/partition_traversal.rs" => &["future_partitions", "ready"],
        "queues/partitioned/drains.rs" => &["future_partitions", "ready", "callbacks_ready"],
        "queues/plain_queue.rs" => &["delivered_prefix", "observed_drain"],
        "queues/plain_queue/callbacks.rs" => &["ready"],
        "queues/plain_queue/callbacks/invocation.rs" => {
            &["consume_ready", "stop_ready", "stop_observation"]
        }
        _ => return false,
    };
    let names_at = |at: usize, want: &[&str]| {
        tokens[at..]
            .iter()
            .take(want.len())
            .map(|token| token.text.as_str())
            .eq(want.iter().copied())
    };
    if !names_at(start, &["#", "[", "verifier", "::", "prophetic", "]"]) {
        return false;
    }
    let start = start + 6;
    let start = if names_at(start, &["#", "[", "verifier", "::", "opaque", "]"]) {
        start + 6
    } else {
        start
    };
    let modifiers = ["pub", "(", ")", "super", "open", "closed"];
    let modifiers_len = tokens[start..]
        .iter()
        .take_while(|token| modifiers.contains(&token.text.as_str()))
        .count();
    let head = start + modifiers_len;
    names_at(head, &["spec", "fn"])
        && tokens
            .get(head + 2)
            .is_some_and(|name| names.contains(&name.text.as_str()))
}

fn implementation_item(tokens: &[Token], start: usize, header: &[&str]) -> bool {
    let Some(owner) = tokens[..start].windows(header.len()).rposition(|window| {
        window
            .iter()
            .map(|token| token.text.as_str())
            .eq(header.iter().copied())
    }) else {
        return false;
    };
    let body = owner + header.len();
    close_of(tokens, body - 1) > start
        && tokens[body..start]
            .iter()
            .map(|t| match t.text.as_str() {
                "{" => 1,
                "}" => -1,
                _ => 0,
            })
            .sum::<i32>()
            == 0
}

/// The path that starts at the `vstd` token at `at`: its names joined by `::`, up to and including the first token
/// after a `::` that is not a name (`vstd::prelude::*`, `vstd::invariant::{`).
fn vstd_path(tokens: &[Token], at: usize) -> String {
    let text = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
    let mut path = "vstd".to_owned();
    let mut next = at + 1;
    while text(next) == "::" {
        let part = text(next + 1);
        path.push_str("::");
        path.push_str(part);
        if !part.starts_with(is_ident_start) {
            break;
        }
        next += 2;
    }
    path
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

/// FnMut specifications describe a call's effects but do not count calls.
/// Keep the executable parts of the two trace-writing helpers to one call each.
pub(super) fn callback_invocation_problems(tokens: &[Token]) -> Vec<(usize, String)> {
    let mut problems = Vec::new();
    for (index, pair) in tokens.windows(2).enumerate() {
        if pair[0].text == "fn"
            && !matches!(pair[1].text.as_str(), "invoke_stop" | "invoke_consumer")
            && !index
                .checked_sub(1)
                .is_some_and(|prior| matches!(tokens[prior].text.as_str(), "spec" | "proof"))
        {
            problems.push((
                pair[0].line,
                format!(
                    "callback invocation: unexpected executable helper `{}`",
                    pair[1].text
                ),
            ));
        }
    }
    for (name, expected) in [
        ("invoke_stop", "let stopped = callback ( value ) ; stopped"),
        ("invoke_consumer", "callback ( item ) ;"),
    ] {
        let mut definitions = tokens
            .windows(2)
            .enumerate()
            .filter(|(_, pair)| pair[0].text == "fn" && pair[1].text == name);
        let definition = definitions.next().map(|(index, _)| index);
        let body = definition.and_then(|index| {
            let open = index + tokens[index..].iter().position(|token| token.text == "{")?;
            tokens.get(open + 1..close_of(tokens, open))
        });
        let valid = body
            .and_then(executable_callback_body)
            .is_some_and(|body| body.into_iter().eq(expected.split_whitespace()));
        if !valid || definitions.next().is_some() {
            problems.push((
                definition.map_or(1, |at| tokens[at].line),
                format!("callback invocation: `{name}` must execute exactly its one callback call"),
            ));
        }
    }
    problems
}

/// Removes Verus proof blocks and ghost-local declarations, leaving executable tokens in order.
fn executable_callback_body(tokens: &[Token]) -> Option<Vec<&str>> {
    let mut executable = Vec::new();
    let mut rest = tokens;
    while let Some(token) = rest.first() {
        let next = rest.get(1).map(|token| token.text.as_str());
        let count = match (token.text.as_str(), next) {
            ("proof", Some("{")) => close_of(rest, 1) + 1,
            ("let", Some("ghost")) => rest.iter().position(|token| token.text == ";")? + 1,
            (text, _) => {
                executable.push(text);
                1
            }
        };
        rest = rest.get(count..)?;
    }
    Some(executable)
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
/// (outside a state machine); elsewhere, an item under `#[cfg(verus_keep_ghost)]` that is not a `use`, a `mod name;`
/// or a spec or proof function.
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
        if text(item) == "use" || (text(item) == "mod" && text(item + 2) == ";") {
            continue;
        }
        if text(item) == "mod" {
            problems.push((
                item,
                format!(
                    "`mod {}` is an inline module; declare it `mod {0};` so its file carries a label of its own",
                    text(item + 1)
                ),
            ));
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
                                  `mod name;` or a spec or proof function"
                    .to_owned(),
            ));
        }
    }
    problems
}
