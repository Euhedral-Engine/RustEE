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
    "prophetic",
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
    "vstd::arithmetic::div_mod::lemma_fundamental_div_mod",
    "vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod",
    "vstd::arithmetic::div_mod::rust_rem",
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
    "vstd::float::FloatBitsProperties",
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
    "vstd::set_lib::range_set_properties",
    "vstd::std_specs::bits::axiom_u64_leading_zeros",
    "vstd::std_specs::bits::u64_leading_zeros",
    "vstd::std_specs::iter::ExactSizeIteratorSpecImpl",
    "vstd::std_specs::iter::IteratorSpec",
    "vstd::std_specs::iter::IteratorSpecImpl",
    "vstd::std_specs::vec::axiom_spec_len",
    "vstd::tokens::InstanceId",
    "vstd::wrapping::i64_specs::wrapping_add",
    "vstd::wrapping::u64_specs::wrapping_mul",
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
    let mut problems = atomic_effect_problems(path, tokens);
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
            let cas_retry = attribute == "exec_allows_no_decreases_clause"
                && at
                    .checked_sub(2)
                    .is_some_and(|start| allows_atomic_cas_retry(path, tokens, start));
            if !ALLOWED_VERIFIER.contains(&attribute) && !cas_retry {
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

/// A view is a lower bound on observations, so an extra load can leave it unchanged. Check that
/// these loops call only the reviewed primitive sites with the view named by their trace.
pub(super) fn atomic_effect_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let Some(file) = path.strip_prefix("euhedral-data-structures/src/atomics/") else {
        return Vec::new();
    };
    if file == "thread_random.rs" {
        let expected = super::tokens::tokens(
            "let (state, _receipt) = advance();
             let first = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
             let second = (first ^ (first >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
             proof_with! { |= _receipt }
             second ^ (second >> 31)",
        );
        let valid = method_body(tokens, "next_u64").is_some_and(|body| {
            body.iter()
                .map(|token| &token.text)
                .eq(expected.iter().map(|token| &token.text))
        });
        return if valid {
            Vec::new()
        } else {
            vec![(
                1,
                "atomic effects: next_u64 must advance the TLS stream once and mix that state"
                    .to_owned(),
            )]
        };
    }

    const LOAD_STRIPE: &str = "let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view));";
    const LOAD_FLOAT_STRIPE: &str = "let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view));";
    const INTEGER_LOAD: &str =
        "let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view));";
    const FLOAT_LOAD: &str =
        "let (word, Ghost(load)) = self.bits.load(load_order, Tracked(&mut *view));";
    const TRANSFORM: &str = "let next = callable(previous);";
    const COMBINE: &str = "let next = callable(previous, value);";
    const INTEGER_EXCHANGE: &str = "let (outcome, Ghost(exchange)) = self.compare_exchange::<WEAK>(previous, next, Ordering::SeqCst, failure_order, Tracked(&mut *view),);";
    const FLOAT_EXCHANGE: &str = "let (outcome, Ghost(exchange)) = self.bits.compare_exchange::<WEAK>(word, next.to_bits(), Ordering::SeqCst, Ordering::SeqCst, Tracked(&mut *view),);";
    let methods: &[(&str, &[&str])] = match file {
        "atomic_long.rs" => &[
            ("transform", &[INTEGER_LOAD, TRANSFORM, INTEGER_EXCHANGE]),
            ("combine", &[INTEGER_LOAD, COMBINE, INTEGER_EXCHANGE]),
        ],
        "atomic_double.rs" => &[
            ("transform", &[FLOAT_LOAD, TRANSFORM, FLOAT_EXCHANGE]),
            ("combine", &[FLOAT_LOAD, COMBINE, FLOAT_EXCHANGE]),
        ],
        "padded_atomic_long_array.rs" => &[(
            "fill_with",
            &[
                "let Ghost(receipt) = self.logical_slot(idx).store(value, order, Tracked(&mut *view));",
            ],
        )],
        "padded_atomic_double_array.rs" => &[(
            "fill_with",
            &[
                "let Ghost(receipt) = self.logical_slot(idx).store_with(value, order, Tracked(&mut *view));",
            ],
        )],
        "padded_long_adder.rs" => &[
            ("min", &[LOAD_STRIPE]),
            ("max", &[LOAD_STRIPE]),
            ("sum", &[LOAD_STRIPE]),
            ("mean", &[LOAD_STRIPE]),
            (
                "sum_and_reset",
                &[
                    "let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap(0, Ordering::SeqCst, Tracked(&mut *view));",
                ],
            ),
        ],
        "padded_double_adder.rs" => &[
            ("min", &[LOAD_FLOAT_STRIPE]),
            ("max", &[LOAD_FLOAT_STRIPE]),
            ("sum", &[LOAD_FLOAT_STRIPE]),
            ("mean", &[LOAD_FLOAT_STRIPE]),
            (
                "sum_and_reset",
                &[
                    "let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap_with(0.0, Ordering::SeqCst, Tracked(&mut *view));",
                ],
            ),
        ],
        _ => return Vec::new(),
    };
    methods
        .iter()
        .filter(|(method, effects)| {
            !method_body(tokens, method).is_some_and(|body| exact_effect_sites(body, effects))
        })
        .map(|(method, _)| {
            (
                1,
                format!("atomic effects: {method} must use the recorded primitive sites in order"),
            )
        })
        .collect()
}

fn method_body<'a>(tokens: &'a [Token], method: &str) -> Option<&'a [Token]> {
    let mut declarations = tokens
        .windows(2)
        .enumerate()
        .filter(|(_, pair)| pair[0].text == "fn" && pair[1].text == method);
    let (head, _) = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    let open = (head + 2..tokens.len()).find(|&at| tokens[at].text == "{")?;
    let end = close_of(tokens, open);
    tokens.get(open + 1..end)
}

fn exact_effect_sites(body: &[Token], effects: &[&str]) -> bool {
    const EFFECT_NAMES: &[&str] = &[
        "Tracked",
        "ViewSeen",
        "advance",
        "add_with",
        "callable",
        "compare_exchange",
        "compare_exchange_weak",
        "fetch_add",
        "fetch_add_wrapping",
        "get",
        "get_acquire",
        "get_and_set",
        "load",
        "load_with",
        "logical_slot",
        "next_u64",
        "raw_slot",
        "set",
        "set_release",
        "slot",
        "store",
        "store_with",
        "swap",
        "swap_with",
    ];
    let count_calls = |tokens: &[Token]| {
        tokens
            .windows(2)
            .filter(|pair| {
                EFFECT_NAMES.contains(&pair[0].text.as_str())
                    && matches!(pair[1].text.as_str(), "(" | "::")
            })
            .count()
    };
    let mut loops = body
        .iter()
        .enumerate()
        .filter(|(_, token)| matches!(token.text.as_str(), "loop" | "while" | "for"));
    let Some((head, keyword)) = loops.next() else {
        return false;
    };
    if loops.next().is_some() || keyword.text == "for" {
        return false;
    }
    let mut opening = body.iter().enumerate().skip(head + 1);
    if keyword.text == "while" && !opening.any(|(_, token)| token.text == "decreases") {
        return false;
    }
    let Some((open, _)) = opening.find(|(_, token)| token.text == "{") else {
        return false;
    };
    let mut rest = &body[open + 1..close_of(body, open)];
    let mut covered = 0;
    for site in effects {
        let expected = super::tokens::tokens(site);
        let Some(start) = rest.windows(expected.len()).position(|window| {
            window
                .iter()
                .map(|t| &t.text)
                .eq(expected.iter().map(|t| &t.text))
        }) else {
            return false;
        };
        let braces = rest[..start]
            .iter()
            .fold(0, |depth, token| match token.text.as_str() {
                "{" => depth + 1,
                "}" => depth - 1,
                _ => depth,
            });
        if braces != 0 {
            return false;
        }
        covered += count_calls(&expected);
        rest = &rest[start + expected.len()..];
    }
    count_calls(body) == covered
}

/// Each CAS retry can lose to another writer or fail spuriously.
fn allows_atomic_cas_retry(path: &str, tokens: &[Token], start: usize) -> bool {
    const ATTRIBUTE: &[&str] = &[
        "#",
        "[",
        "verifier",
        "::",
        "exec_allows_no_decreases_clause",
        "]",
    ];
    let Some(head) = tokens.get(start..start + ATTRIBUTE.len()) else {
        return false;
    };
    if !head
        .iter()
        .map(|token| token.text.as_str())
        .eq(ATTRIBUTE.iter().copied())
    {
        return false;
    }
    let tail = &tokens[start + ATTRIBUTE.len()..];
    let is_declared = |prefix: &[&str]| {
        tail.iter()
            .take(prefix.len())
            .map(|token| token.text.as_str())
            .eq(prefix.iter().copied())
    };
    let name = |after: usize| tail.get(after).map(|token| token.text.as_str());
    match path {
        "euhedral-data-structures/src/atomics/atomic_long.rs" => {
            is_declared(&["pub", "fn"])
                && matches!(name(2), Some("transform" | "combine"))
                && implementation_item(tokens, start, &["impl", "AtomicLong", "{"])
        }
        "euhedral-data-structures/src/atomics/atomic_double.rs" => {
            is_declared(&["pub", "(", "crate", ")", "fn"])
                && matches!(name(5), Some("add_with" | "transform" | "combine"))
                && implementation_item(tokens, start, &["impl", "AtomicDouble", "{"])
        }
        _ => false,
    }
}

/// Whether an item is declared directly inside the named implementation.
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
