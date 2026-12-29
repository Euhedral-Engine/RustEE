//! The rules a file's label sets, read from its tokens (comments and strings dropped), with no name resolution:
//!
//! - proven: the general attributes and build switches follow `ALLOWED_VERIFIER`, `#[cfg(verus_keep_ghost)]`,
//!   and the lint-only `#[cfg_attr(not(doc), allow(..))]`. The trust guide lists the scoped exceptions for prophetic
//!   specs, waiter and CAS retry loop bounds, and test mounts. No unchecked bodies, assumptions, or `include!` are allowed.
//!   Code only Verus compiles is spec or proof, and a Verus-only module keeps its own label. Outside the exempt
//!   folder, each `vstd` path is written whole and belongs to `ALLOWED_VSTD`.
//! - plain: nothing of Verus at all (no `verus!`, `vstd`, `verifier::` or `#[verifier(..)]`, `verus_keep_ghost`, nor
//!   Verus's attribute macros).
//!
//! A trusted file may hold anything.

use super::sha256::sha256;
use super::tokens::{Token, is_ident_start};

/// The `verifier::` attributes allowed in every proven file.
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
    "vstd::arithmetic::div_mod::lemma_fundamental_div_mod",
    "vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod",
    "vstd::arithmetic::div_mod::lemma_small_div_converse",
    "vstd::arithmetic::div_mod::lemma_small_mod",
    "vstd::arithmetic::div_mod::rust_rem",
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
    "vstd::invariant::create_open_invariant_credit",
    "vstd::modes::tracked_swap",
    "vstd::multiset::Multiset",
    "vstd::multiset::group_multiset_axioms",
    "vstd::open_atomic_invariant",
    "vstd::open_atomic_invariant_in_proof",
    "vstd::predicate::Predicate",
    "vstd::prelude::*",
    "vstd::raw_ptr::Provenance",
    "vstd::raw_ptr::ptrs_mut_eq_sized",
    "vstd::resource::Loc",
    "vstd::resource::frac::FracGhost",
    "vstd::resource::ghost_var::GhostVar",
    "vstd::resource::ghost_var::GhostVarAuth",
    "vstd::seq_lib::group_seq_properties",
    "vstd::seq_lib::lemma_seq_contains_after_push",
    "vstd::seq_lib::lemma_seq_take_contains",
    "vstd::seq_lib::lemma_seq_take_index",
    "vstd::seq_lib::lemma_seq_take_len",
    "vstd::set_lib::range_set_properties",
    "vstd::shared::Shared",
    "vstd::std_specs::bits::axiom_u64_leading_zeros",
    "vstd::std_specs::bits::u64_leading_zeros",
    "vstd::std_specs::cmp::PartialEqSpecImpl",
    "vstd::std_specs::iter::DoubleEndedIteratorSpecImpl",
    "vstd::std_specs::iter::ExactSizeIteratorSpecImpl",
    "vstd::std_specs::iter::IteratorSpec",
    "vstd::std_specs::iter::IteratorSpecImpl",
    "vstd::std_specs::vec::axiom_spec_len",
    "vstd::thread::IsThread",
    "vstd::tokens::ElementToken",
    "vstd::tokens::UniqueElementToken",
    "vstd::tokens::UniqueValueToken",
    "vstd::tokens::ValueToken",
    "vstd::tokens::InstanceId",
    "vstd::tokens::UniqueElementToken",
    "vstd::wrapping::i64_specs::wrapping_add",
    "vstd::wrapping::i64_specs::wrapping_sub",
    "vstd::wrapping::u64_specs::wrapping_mul",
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
            let cas_retry = attribute == "exec_allows_no_decreases_clause"
                && at
                    .checked_sub(2)
                    .is_some_and(|start| allows_atomic_cas_retry(path, tokens, start));
            let guarded_retry = attribute == "exec_allows_no_decreases_clause"
                && at
                    .checked_sub(6)
                    .is_some_and(|start| allows_pool_retry_attribute(path, tokens, start));
            let prophetic = attribute == "prophetic"
                && at.checked_sub(2).is_some_and(|start| {
                    allows_owned_write_transition(path, tokens, start)
                        || allows_collection_prophecy(path, tokens, start)
                });
            if !ALLOWED_VERIFIER.contains(&attribute)
                && !waiter_loop
                && !cas_retry
                && !guarded_retry
                && !prophetic
            {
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
                && !at.checked_sub(2).is_some_and(|start| {
                    allows_waiter_loop(path, tokens, start)
                        || allows_pool_retry_attribute(path, tokens, start)
                        || allows_pool_loop_invariant(path, tokens, start)
                })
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
                && !at.checked_sub(4).is_some_and(|start| {
                    allows_waiter_loop(path, tokens, start)
                        || allows_pool_retry_attribute(path, tokens, start)
                        || allows_pool_loop_invariant(path, tokens, start)
                })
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
    if matches!(file, "atomic_long.rs" | "atomic_double.rs") {
        return atomic_callback_problems(tokens, file == "atomic_double.rs");
    }

    let methods: &[(&str, &[&str])] = match file {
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

fn atomic_callback_problems(tokens: &[Token], float: bool) -> Vec<(usize, String)> {
    let (load, exchange, witness) = if float {
        (
            "let (word, Ghost(load)) = self.bits.load(load_order, Tracked(&mut *view));
             let previous = f64::from_bits(word);",
            "self.bits.compare_exchange::<WEAK>(word, next.to_bits(), Ordering::SeqCst,
                Ordering::SeqCst, Tracked(&mut *view),)",
            "FloatCallbackWitness",
        )
    } else {
        (
            "let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view));",
            "self.compare_exchange::<WEAK>(previous, next, Ordering::SeqCst,
                failure_order, Tracked(&mut *view),)",
            "CallbackWitness",
        )
    };

    [("transform", "previous"), ("combine", "previous, value")]
        .into_iter()
        .filter_map(|(method, arguments)| {
            let expected = super::tokens::tokens(&format!(
                "{load}
                let next = callable({arguments});
                let (outcome, Ghost(exchange)) = {exchange};
                if outcome.is_ok() {{
                    return (previous, next, Ghost({witness} {{
                        attempts, load, before_exchange, callback, previous, next, exchange,
                    }}));
                }}"
            ));
            let valid = method_body(tokens, method)
                .is_some_and(|body| exact_atomic_callback_loop(body, &expected));
            (!valid).then(|| {
                (
                    1,
                    format!("atomic effects: {method} must execute one callback per CAS attempt"),
                )
            })
        })
        .collect()
}

fn exact_atomic_callback_loop(body: &[Token], expected: &[Token]) -> bool {
    let Some(head) = body.iter().position(|token| token.text == "loop") else {
        return false;
    };
    let prefix = super::tokens::tokens("let mut callable = update;");
    if !executable_callback_body(&body[..head]).is_some_and(|body| {
        body.into_iter()
            .eq(prefix.iter().map(|token| token.text.as_str()))
    }) {
        return false;
    }
    let Some((open, _)) = body
        .iter()
        .enumerate()
        .skip(head + 1)
        .find(|(_, token)| token.text == "{")
    else {
        return false;
    };
    let end = close_of(body, open);
    end + 1 == body.len()
        && executable_callback_body(&body[open + 1..end]).is_some_and(|body| {
            body.into_iter()
                .eq(expected.iter().map(|token| token.text.as_str()))
        })
}

/// Verus contracts can contain braces before the final no_unwind clause.
fn method_bounds(
    tokens: &[Token],
    method: &str,
    before_brace: Option<&str>,
) -> Option<(usize, usize, usize)> {
    let mut declarations = tokens
        .windows(2)
        .enumerate()
        .filter(|(_, pair)| pair[0].text == "fn" && pair[1].text == method);
    let (head, _) = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    let open = (head + 2..tokens.len()).find(|&at| {
        tokens[at].text == "{" && before_brace.is_none_or(|before| tokens[at - 1].text == before)
    })?;
    Some((head, open, close_of(tokens, open)))
}

pub(super) fn method_sha(
    lines: &[&str],
    tokens: &[Token],
    method: &str,
    before_brace: Option<&str>,
) -> Option<String> {
    let (head, _, end) = method_bounds(tokens, method, before_brace)?;
    let source = lines
        .get(tokens[head].line - 1..tokens[end].line)?
        .join("\n");
    Some(sha256(source.as_bytes()))
}

fn method_body<'a>(tokens: &'a [Token], method: &str) -> Option<&'a [Token]> {
    let (_, open, end) = method_bounds(tokens, method, None)?;
    tokens.get(open + 1..end)
}

fn exact_effect_sites(body: &[Token], effects: &[&str]) -> bool {
    const EFFECT_NAMES: &[&str] = &[
        "Tracked",
        "ViewSeen",
        "advance",
        "add_with",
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

/// Check the native destructor dispatch and the pool's narrow cleanup and queue call sites.
pub(super) fn pool_effect_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let Some(file) = path.strip_prefix("euhedral-data-structures/src/pool/") else {
        return Vec::new();
    };
    if file == "mod.rs" {
        let drops = [
            (
                "ReturnOwner",
                "impl<T> Drop for ReturnOwner<T> {",
                "fn drop(&mut self) { self.close(); } }",
            ),
            (
                "CheckoutBuffer",
                "impl<T> Drop for CheckoutBuffer<T> {",
                "fn drop(&mut self) { self.discard(); } }",
            ),
            (
                "Pooled",
                "impl<T> Drop for Pooled<T> {",
                "fn drop(&mut self) { self.return_on_drop(); } }",
            ),
        ];
        let delegates = [
            ("Pooled::deref", "impl<T> Deref for Pooled<T> {",
                "type Target = T; #[inline] fn deref(&self) -> &Self::Target { self.value_ref() } }"),
            ("Pooled::deref_mut", "impl<T> DerefMut for Pooled<T> {",
                "#[inline] fn deref_mut(&mut self) -> &mut Self::Target { self.value_mut() } }"),
            ("Pooled::as_ref", "impl<T> AsRef<T> for Pooled<T> {",
                "#[inline] fn as_ref(&self) -> &T { self } }"),
            ("Pooled::as_mut", "impl<T> AsMut<T> for Pooled<T> {",
                "#[inline] fn as_mut(&mut self) -> &mut T { self } }"),
            ("SinglePool::recycle", "impl<T> SinglePool<T> {",
                "#[inline] pub fn recycle(&self, item: T) -> bool { recycle_outcome(self.try_recycle(item)) } }"),
            ("SharedPool::recycle", "impl<T> SharedPool<T> {",
                "#[inline] pub fn recycle(&self, item: T) -> bool { recycle_outcome(self.try_recycle(item)) } }"),
            ("PoolRecycler::recycle", "impl<T> PoolRecycler<T> {",
                "#[inline] pub fn recycle(&self, item: T) -> bool { recycle_outcome(self.try_recycle(item)) } }"),
            ("Pooled::new", "impl<T> Pooled<T> {",
                "#[inline] pub fn new(value: Box<T>, recycler: PoolRecycler<Box<T>>, reset: fn(&mut T)) -> Self {
                    Self::with_reset(value, recycler, Reset(reset))
                } }"),
            ("SinglePool boxed entries", "impl<T> SinglePool<Box<T>> {",
                "#[inline] pub fn take_pooled(&mut self, reset: fn(&mut T)) -> Option<Pooled<T>> { self.take_with_reset(Reset(reset)) }
                 #[inline] pub fn get_or_create_pooled(&mut self, init: impl FnOnce() -> T, reset: fn(&mut T),) -> Pooled<T> {
                     self.get_or_create_with_reset(init, Reset(reset))
                 } }"),
            ("SharedPool boxed entries", "impl<T> SharedPool<Box<T>> {",
                "#[inline] pub fn take_pooled(&self, reset: fn(&mut T)) -> Option<Pooled<T>> { self.take_with_reset(Reset(reset)) }
                 #[inline] pub fn get_or_create_pooled(&self, init: impl FnOnce() -> T, reset: fn(&mut T)) -> Pooled<T> {
                     self.get_or_create_with_reset(init, Reset(reset))
                 } }"),
        ];
        let drop_problems = drops
            .iter()
            .filter(|(_, head, body)| !unconditional_module_item(tokens, head, body))
            .map(|(name, _, _)| {
                (
                    1,
                    format!("object pool effects: {name} must always run its cleanup on drop"),
                )
            });
        let delegate_problems = delegates.iter()
            .filter(|(_, head, body)| !one_pool_item(tokens, head, body))
            .map(|(name, _, _)| (1, format!("object pool effects: {name} must delegate exactly once to the checked operation")));
        return drop_problems.chain(delegate_problems).collect();
    }

    let methods: &[(&str, &str)] = match file {
        "queue_boundary.rs" => &[
            (
                "bounded_native",
                "let queue = Queue::<T, Multi, C>::bounded(capacity); (queue.consumer(), queue.producer())",
            ),
            (
                "bounded_pair",
                "let (consumer, producer) = bounded_native::<T, C>(capacity);
                let tracked (authority, fresh) = QueueAuthority::new(producer_id(producer), capacity, namespace);
                let tracked shared = Shared::new(authority);
                (consumer, producer, QueueAccess { #[cfg(verus_keep_ghost)] shared: Tracked(shared), _item: PhantomData, }, Tracked(fresh))",
            ),
            (
                "refill",
                "consumer.drain(|item| vec_push_reserved(buffer, item), limit as u64); (Ghost::assume_new(), Tracked::assume_new())",
            ),
            (
                "poll",
                "let item = consumer.poll(); (item, Ghost::assume_new(), Tracked::assume_new())",
            ),
            (
                "clear_single",
                "consumer.clear(); Ghost::assume_new()",
            ),
            (
                "clear_shared_batch",
                "let (cleared, observed) = clear_shared(consumer); (cleared, observed, Ghost::assume_new())",
            ),
            (
                "clear_shared",
                "let (cleared, Ghost(claims)) = consumer.clear_single_observed();
                (cleared, Ghost(SharedClear { queue: consumer_id(*consumer), attempts: claims.0,
                    discarded: claims.1, released: claims.2, }))",
            ),
        ],
        "recycler/native.rs" => &[
            ("downgrade", "WeakReturn(Arc::downgrade(strong))"),
            ("clone_weak", "WeakReturn(Weak::clone(&weak.0))"),
            ("upgrade", "weak.0.upgrade()"),
            (
                "offer",
                "let result = producer.offer(item); (result, Ghost::assume_new(), Tracked::assume_new())",
            ),
        ],
        "return_drop/native.rs" => &[
            (
                "catch_reset",
                "let ghost input = *value;
                let result = catch_unwind(AssertUnwindSafe(|| (reset.0)(value))).map_err(PanicPayload);
                let ghost failure = match result { Err(payload) => Some(payload), Ok(()) => None };
                let ghost observed = ResetCall { callback: *reset, input, output: *value, failure };
                (result, Ghost(observed))",
            ),
            ("unwinding", "panicking()"),
        ],
        "return_drop.rs" => &[
            ("recycle_outcome", "finish_return(result, false).0"),
            (
                "finish_return",
                "match result {
                    Ok(()) => (true, Ghost(ReturnDisposition::Accepted)),
                    Err(rejected) => {
                        if automatic || unwinding() {
                            let Ghost(dropped) = drop_and_record(rejected);
                            (false, Ghost(ReturnDisposition::DiscardedQuietly(dropped)))
                        } else {
                            let ghost item = rejected;
                            let Tracked(dropped) = drop_value(rejected);
                            (false, Ghost(ReturnDisposition::Discarded(item, dropped)))
                        }
                    }
                }",
            ),
        ],
        "recycler.rs" => &[
            ("close", "if let Some(live) = replace(&mut self.live, None) {
                live.queue.gate.close(); ()
            } else { () }"),
            ("offer", "let queue = self.live_queue();
                let (result, _observed, _remaining) = verus_exec_expr!(offer(
                    &queue.producer, item, &queue.access, Tracked(shared), Tracked(owned)
                ));
                result"),
            ("try_recycle", "match upgrade(&self.producer) {
                Some(producer) => {
                    let result = { self.try_recycle_with_producer(producer, item) };
                    result
                }
                None => { Err(item) }
            }"),
            ("try_recycle_with_producer", "let accepted = { producer.gate.accepts_return() };
                if accepted {
                    let (result, _offered, _remaining) = verus_exec_expr!(offer(
                        &producer.producer, item, &producer.access, Tracked(credential), Tracked(owned)
                    ));
                    result
                } else { Err(item) }"),
        ],
        "object.rs" => {
            let mut problems = required_effects(tokens, &[("discard", "discard_vec(&mut self.0);")], "object pool effects");
            let factory = ("get_or_create",
                "let item = { self.take() };
                 let value = match item { Some(item) => item, None => init(), };
                 value");
            let single_header = "#[verus_verify] impl<T> SinglePool<T> {";
            let single = unique_item_body(tokens, single_header).unwrap_or(&[]);
            problems.extend(required_effects(single, &[
                factory,
                ("close", "let Self { mut producer, consumer: _consumer, buffer: _buffer, .. } = self; producer.close(); ()"),
                ("take", "match vec_pop_reserved(&mut self.buffer.0) {
                    Some(item) => { Some(item) }
                    None => { let item = { self.refill_and_pop() }; item }
                }"),
                ("refill_and_pop", "let (_batch, _owned) =
                    verus_exec_expr!(refill(&mut self.consumer, &mut self.buffer.0, self.batch, &self.access, Tracked(read),));
                    let result = vec_pop_reserved(&mut self.buffer.0);
                    result"),
                ("clear", "clear_vec(&mut self.buffer.0);
                    let _observed = verus_exec_expr!(clear_single(&mut self.consumer, &self.access, Tracked(read)));
                    ()"),
            ], single_header));
            let shared_header = "#[verus_verify] impl<T> SharedPool<T> {";
            let shared = unique_item_body(tokens, shared_header).unwrap_or(&[]);
            problems.extend(required_effects(shared, &[
                factory,
                ("close", "let Self { mut producer, consumer: _consumer, .. } = self; producer.close(); ()"),
                ("take", "let (item, _observed, _owned) =
                    verus_exec_expr!(poll(&self.consumer, &self.access, Tracked(read))); item"),
                ("clear", "let (cleared, _claims, _batch) =
                    verus_exec_expr!(clear_shared_batch(&self.consumer, &self.access, Tracked(read)));
                    cleared"),
            ], shared_header));
            let boxed_entries = [
                ("take_with_reset",
                 "let item = { self.take() };
                  let result = match item {
                      Some(boxed) => {
                          let recycler = self.recycler();
                          let guard = { Pooled::with_occurrence(boxed, recycler, reset) };
                          Some(guard)
                      }
                      None => None,
                  };
                  result"),
                ("get_or_create_with_reset",
                 "let item = { self.take() };
                  let boxed = match item { Some(boxed) => boxed, None => Box::new(init()), };
                  let recycler = self.recycler();
                  let guard = { Pooled::with_occurrence(boxed, recycler, reset) };
                  guard"),
            ];
            for header in [
                "#[verus_verify] impl<T> SinglePool<Box<T>> {",
                "#[verus_verify] impl<T> SharedPool<Box<T>> {",
            ] {
                let pool = unique_item_body(tokens, header).unwrap_or(&[]);
                problems.extend(required_effects(pool, &boxed_entries, header));
            }
            return problems;
        }
        "pooled.rs" => &[
            (
                "with_occurrence",
                "verus_exec_expr!(Self { value: Some(CheckedBox { boxed: value, owned: Tracked(owned), }), recycler, reset, shared: Tracked(credential), })",
            ),
            (
                "take_box",
                "self.value.take().expect(\"Pooled holds a value until consumed or dropped\")",
            ),
            (
                "into_box",
                "let checked = self.take_box(); checked.boxed",
            ),
            (
                "value_ref",
                "match &self.value {
                    Some(value) => &value.boxed,
                    None => panic!(\"Pooled holds a value until consumed or dropped\"),
                }",
            ),
            (
                "value_mut",
                "&mut self.value.as_mut().expect(\"Pooled holds a value until consumed or dropped\").boxed",
            ),
            (
                "return_on_drop",
                "if let Some(boxed) = self.value.take() {
                    let _returned = { self.return_box(boxed, true) }; ()
                } else { () }",
            ),
            (
                "recycle",
                "let boxed = self.take_box(); let returned = { self.return_box(boxed, false) }; returned",
            ),
            (
                "return_box",
                "let mut boxed = checked.boxed;
                let (result, _reset) = catch_reset(&mut *boxed, &self.reset);
                match result {
                Ok(()) => {
                    let offer = { self.recycler.try_recycle(boxed) };
                    let (returned, _disposal) = finish_return(offer, automatic);
                    returned
                }
                Err(panic) => {
                    let _dirty_box = drop_and_record(boxed);
                    if unwinding() {
                        let _disposal = discard_panic_and_record(panic);
                        false
                    } else { resume(panic) }
                }
            }",
            ),
        ],
        _ => return Vec::new(),
    };
    required_effects(tokens, methods, "object pool effects")
}

pub(super) fn cleanup_effect_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let Some(file) = path.strip_prefix("euhedral-data-structures/src/") else {
        return Vec::new();
    };
    let implementations: &[(&str, &str)] = match file {
        "queues/chunk.rs" => &[
            ("impl<T, S: SlotStorage<T>> Drop for Chunk<T, S> {",
                "fn drop(&mut self) { for slot in self.slots.iter_mut() {
                    unsafe { slot.drop_if_full() };
                } } }"),
            ("impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S> {",
                "fn drop(&mut self) {
                    let ring = &mut *self.ring;
                    let (head, tail) = (ring.head.load(Ordering::Relaxed), ring.tail.load(Ordering::Relaxed),);
                    let mut at = head;
                    while at != tail {
                        let chunk = ring.cells[at & self.ring_mask].load(Ordering::Relaxed);
                        drop(unsafe { Box::from_raw(chunk) });
                        at = at.wrapping_add(1);
                    }
                } }"),
        ],
        "queues/core.rs" => &[("impl<T, S: SlotStorage<T>> Drop for Core<T, S> {",
            "fn drop(&mut self) {
                let mut chunk = *self.consumer.head_chunk.get_mut();
                while !chunk.is_null() {
                    let boxed = unsafe { Box::from_raw(chunk) };
                    chunk = boxed.next.load(Ordering::Relaxed);
                }
            } }")],
        "queues/plain_queue/std_glue.rs" => &[
            ("impl<T> Drop for PlainQueue<T> {", "fn drop(&mut self) { self.clear_items(true); } }"),
            ("impl<T> Drop for ClearGuard<'_, T> {",
                "fn drop(&mut self) { if let Some(queue) = &mut self.queue { queue.clear_items(true); } } }"),
        ],
        "sync/claim_cell.rs" => &[("impl<T> Drop for ClaimGuard<'_, T> {",
            "#[inline]
            fn drop(&mut self) {
                #[cfg(not(loom))]
                {
                    let mut order = LocalOrder::begin();
                    let view = self.use_view();
                    guard::release_parts(
                        self.cell,
                        &mut self.token,
                        &mut self.occupancy,
                        view,
                        &mut order,
                    );
                }
                #[cfg(loom)]
                self.cell.claimed.store(false, Ordering::Release);
            } }")],
        "sync/mailbox.rs" => &[("impl<T> Drop for Mailbox<T> {",
            "fn drop(&mut self) {
                let ready = self.head.prepare_drop();
                checked::destroy(&mut self.head, ready);
            } }")],
        "sync/take_all/raw.rs" => &[("impl<N> Drop for Access<'_, N> {",
            "#[inline(always)]
            fn drop(&mut self) {
                self.close();
            } }")],
        "sync/waiters.rs" => &[("impl Drop for WaiterGuard<'_> {",
            "fn drop(&mut self) {
                self.release_registration();
            } }")],
        _ => &[],
    };
    let mut problems: Vec<_> = implementations
        .iter()
        .filter(|(head, body)| !unconditional_module_item(tokens, head, body))
        .map(|(head, _)| {
            (
                1,
                format!("cleanup effects: {head} must clean up every item"),
            )
        })
        .collect();
    if file == "queues/chunk.rs" {
        for (head, expected) in [
            (
                "impl<T> SlotStorage<T> for TaggedSlot<T> {",
                "if *self.state.get_mut() == FULL {
                *self.state.get_mut() = EMPTY;
                run_quietly(|| unsafe { self.value.get_mut().assume_init_drop() });
            }",
            ),
            (
                "impl<T: CompactPointer> SlotStorage<T> for PointerSlot<T> {",
                "let raw = *self.ptr.get_mut();
            if !raw.is_null() && raw != LINK_PTR {
                *self.ptr.get_mut() = ptr::null_mut();
                run_quietly(|| drop(unsafe { T::from_raw(raw) }));
            }",
            ),
        ] {
            let implementation = unique_item_body(tokens, head).unwrap_or(&[]);
            problems.extend(required_effects(
                implementation,
                &[("drop_if_full", expected)],
                head,
            ));
        }
    }
    let methods: &[(&str, &str)] = match file {
        "cleanup.rs" => &[
            (
                "drop_and_record",
                "let ghost original = value;
                let (result, Tracked(dropped)) = catch_drop(value);
                match result {
                    Ok(()) => Ghost(QuietDrop { value: original, caught: None, disposal: None, dropped }),
                    Err(payload) => {
                        let ghost caught = payload;
                        let Ghost(disposal) = discard_panic_and_record(payload);
                        Ghost(QuietDrop { value: original, caught: Some(caught), disposal: Some(disposal), dropped })
                    }
                }",
            ),
            (
                "discard_panic",
                "let _forgotten = discard_panic_and_record(payload);",
            ),
            (
                "discard_panic_and_record",
                "let ghost input = payload;
                let (result, Tracked(dropped)) = catch_drop(payload);
                if let Err(secondary) = result {
                    let ghost forgotten = secondary;
                    forget_secondary(secondary);
                    Ghost(PanicDisposal { input, secondary: Some(forgotten), dropped })
                } else { Ghost(PanicDisposal { input, secondary: None, dropped }) }",
            ),
            (
                "discard_vec",
                "let mut drain = take_vec_slots(values); discard_remaining(&mut drain);",
            ),
            (
                "clear_vec",
                "let mut drain = take_vec_slots(values); clear_remaining(&mut drain);",
            ),
            (
                "clear_remaining",
                "loop decreases remaining(*drain).len(), {
                    let (dropped, result) = drop_vec_next(drain);
                    if let Err(panic) = result { discard_remaining(drain); resume_cleared(drain, panic); }
                    if !dropped { return; }
                }",
            ),
            ("resume_cleared", "resume(panic)"),
            (
                "discard_remaining",
                "loop decreases remaining(*drain).len(), {
                    let (dropped, result) = drop_vec_next(drain);
                    if let Err(panic) = result { discard_panic(panic); }
                    if !dropped { return; }
                }",
            ),
        ],
        "cleanup/native.rs" => &[
            ("take_vec_slots", "let data = values.as_mut_ptr(); let len = values.len();
                unsafe { values.set_len(0) };
                VecDropRange { data, next: 0, len, _borrow: PhantomData }"),
            ("drop_vec_next", "if range.next == range.len { return (false, Ok(())); }
                let index = range.next; range.next += 1;
                let result = catch_unwind(AssertUnwindSafe(|| unsafe { range.data.add(index).drop_in_place() }));
                (true, result.map_err(PanicPayload))"),
            ("catch_slot_drop", "let data = slots.as_mut_ptr();
                let result = catch_unwind(AssertUnwindSafe(|| unsafe { data.add(occupied).drop_in_place() }));
                unsafe { ptr::copy_nonoverlapping(data.add(vacant), data.add(occupied), 1) };
                result.map_err(PanicPayload)"),
            (
                "catch_drop",
                "let result = catch_unwind(AssertUnwindSafe(move || drop(value))).map_err(PanicPayload);
                (result, Tracked::assume_new())",
            ),
            ("drop_value", "drop(value); Tracked::assume_new()"),
            ("resume", "resume_unwind(payload.0)"),
            ("forget_secondary", "forget(payload);"),
            (
                "run_quietly",
                "if let Err(payload) = catch_unwind(AssertUnwindSafe(cleanup)) {
                super::discard_panic(PanicPayload(payload));
            }",
            ),
        ],
        "queues/plain_queue.rs" => &[
            (
                "clear",
                "let mut guard = ClearGuard { queue: Some(self) };
                let queue = guard.queue.as_mut().expect(\"clear guard owns the queue\");
                queue.clear_items(false);
                let _empty = guard.queue.take();",
            ),
            (
                "clear_items",
                "proof { use_type_invariant(&*self); }
                let ghost capacity = self.limit();
                while !self.is_empty()
                    invariant self.well_formed(), self.limit() == capacity == old(self).limit(),
                        self.ring_slots() == old(self).ring_slots(),
                    decreases self.contents().len(),
                {
                    if let Err(payload) = self.items.discard_front() {
                        if quietly { discard_panic(payload); } else { resume(payload); }
                    }
                }",
            ),
        ],
        "queues/plain_queue/ring.rs" => &[("discard_front", "let ghost before = *self;
            let head = self.head; let tail = self.tail;
            let result = catch_slot_drop(&mut self.slots, head, tail);
            self.advance_past_vacant_head(Ghost(before)); result")],
        _ => &[],
    };
    problems.extend(required_effects(tokens, methods, "cleanup effects"));
    problems
}

/// Pins trusted synchronization boundaries: `unsafe impl` counts across `src/sync/` and the
/// `CompletionHook` forwarding adapter over the proven generic `Hook`.
pub(super) fn sync_trust_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let Some(file) = path.strip_prefix("euhedral-data-structures/src/sync/") else {
        return Vec::new();
    };
    let mut problems = Vec::new();
    let expected_unsafe_impls = match file {
        "claim_cell.rs" => 3,
        "mailbox.rs" => 2,
        "owned/trusted.rs" => 1,
        "take_all.rs" => 2,
        _ => 0,
    };
    let actual_unsafe_impls = tokens
        .windows(2)
        .filter(|pair| pair[0].text == "unsafe" && pair[1].text == "impl")
        .count();
    if actual_unsafe_impls != expected_unsafe_impls {
        problems.push((
            1,
            format!(
                "sync unsafe impls: {file} must declare exactly {expected_unsafe_impls} `unsafe impl` blocks (found {actual_unsafe_impls})"
            ),
        ));
    }
    if file == "completion_hook.rs" {
        problems.extend(completion_hook_forwarding_problems(tokens));
    }
    problems
}

fn completion_hook_forwarding_problems(tokens: &[Token]) -> Vec<(usize, String)> {
    let mut problems = Vec::new();
    let assume_new_count = tokens
        .iter()
        .filter(|token| token.text == "assume_new")
        .count();
    if assume_new_count != 1 {
        problems.push((
            1,
            format!(
                "completion hook forwarding: completion_hook.rs must contain exactly 1 `assume_new` (found {assume_new_count})"
            ),
        ));
    }
    if !unconditional_module_item(
        tokens,
        "impl Default for CompletionHook {",
        "fn default() -> Self { Self::new() } }",
    ) {
        problems.push((
            1,
            "completion hook forwarding: `impl Default for CompletionHook` must delegate to `Self::new()`"
                .to_owned(),
        ));
    }
    if !completion_hook_struct_fields_pinned(tokens) {
        problems.push((
            1,
            "completion hook forwarding: `pub struct CompletionHook` must store only `protocol: registration::Hook<Callback>` under `not(loom)`"
                .to_owned(),
        ));
    }
    if !completion_hook_methods_pinned(tokens) {
        problems.push((
            1,
            "completion hook forwarding: `impl CompletionHook` under `not(loom)` must only forward `new`, `register`, and `fire` to `registration::Hook`"
                .to_owned(),
        ));
    }
    problems
}

fn token_prefix_eq(tokens: &[Token], expected: &[Token]) -> bool {
    tokens.len() >= expected.len()
        && tokens
            .iter()
            .take(expected.len())
            .map(|token| &token.text)
            .eq(expected.iter().map(|token| &token.text))
}

fn completion_hook_struct_fields_pinned(tokens: &[Token]) -> bool {
    let head = super::tokens::tokens("pub struct CompletionHook {");
    let Some(start) = unconditional_item_start(tokens, &head) else {
        return false;
    };
    let open = start + head.len() - 1;
    let body = &tokens[open + 1..close_of(tokens, open)];
    let loom_attr = super::tokens::tokens("#[cfg(loom)]");
    let protocol_field =
        super::tokens::tokens("#[cfg(not(loom))] protocol: registration::Hook<Callback>,");
    let mut at = 0;
    let mut saw_protocol = false;
    while at < body.len() {
        let rest = &body[at..];
        if token_prefix_eq(rest, &protocol_field) {
            if saw_protocol {
                return false;
            }
            saw_protocol = true;
            at += protocol_field.len();
        } else if token_prefix_eq(rest, &loom_attr) {
            at += loom_attr.len();
            while at < body.len() && body[at].text != "," {
                at = if matches!(body[at].text.as_str(), "(" | "[" | "{") {
                    close_of(body, at) + 1
                } else {
                    at + 1
                };
            }
            if at >= body.len() {
                return false;
            }
            at += 1;
        } else {
            return false;
        }
    }
    saw_protocol
}

fn completion_hook_methods_pinned(tokens: &[Token]) -> bool {
    let head = super::tokens::tokens("impl CompletionHook {");
    let Some(start) = unconditional_item_start(tokens, &head) else {
        return false;
    };
    let open = start + head.len() - 1;
    let body = &tokens[open + 1..close_of(tokens, open)];
    let loom_attr = super::tokens::tokens("#[cfg(loom)]");
    let new_item = super::tokens::tokens(
        "#[cfg(not(loom))] pub const fn new() -> Self { Self { protocol: registration::Hook::new(Ghost::assume_new()), } }",
    );
    let register_head = super::tokens::tokens(
        "pub fn register(&self, callback: Callback) -> Result<(), Callback> {",
    );
    let register_native = super::tokens::tokens(
        "#[cfg(not(loom))] { self.protocol.register(callback, |callback| callback()).0 }",
    );
    let fire_head = super::tokens::tokens("pub fn fire(&self) -> bool {");
    let fire_native = super::tokens::tokens(
        "#[cfg(not(loom))] { self.protocol.fire(|callback| callback(), verus_exec_expr! { Tracked(None) }).0 }",
    );
    let mut at = 0;
    let mut saw_new = false;
    let mut saw_register = false;
    let mut saw_fire = false;
    while at < body.len() {
        let rest = &body[at..];
        if token_prefix_eq(rest, &new_item) {
            if saw_new {
                return false;
            }
            saw_new = true;
            at += new_item.len();
        } else if token_prefix_eq(rest, &register_head) {
            if saw_register {
                return false;
            }
            let fn_open = at + register_head.len() - 1;
            let fn_close = close_of(body, fn_open);
            if !native_then_loom_body(&body[fn_open + 1..fn_close], &register_native, &loom_attr) {
                return false;
            }
            saw_register = true;
            at = fn_close + 1;
        } else if token_prefix_eq(rest, &fire_head) {
            if saw_fire {
                return false;
            }
            let fn_open = at + fire_head.len() - 1;
            let fn_close = close_of(body, fn_open);
            if !native_then_loom_body(&body[fn_open + 1..fn_close], &fire_native, &loom_attr) {
                return false;
            }
            saw_fire = true;
            at = fn_close + 1;
        } else {
            let mut scan = at;
            let mut has_loom = false;
            while scan + 1 < body.len() && body[scan].text == "#" && body[scan + 1].text == "[" {
                if token_prefix_eq(&body[scan..], &loom_attr) {
                    has_loom = true;
                }
                scan = close_of(body, scan + 1) + 1;
            }
            if !has_loom {
                return false;
            }
            while scan < body.len() && body[scan].text != "{" {
                scan = if matches!(body[scan].text.as_str(), "(" | "[") {
                    close_of(body, scan) + 1
                } else {
                    scan + 1
                };
            }
            if scan >= body.len() {
                return false;
            }
            at = close_of(body, scan) + 1;
        }
    }
    saw_new && saw_register && saw_fire
}

fn native_then_loom_body(fn_body: &[Token], native_arm: &[Token], loom_attr: &[Token]) -> bool {
    if !token_prefix_eq(fn_body, native_arm) {
        return false;
    }
    let after_native = &fn_body[native_arm.len()..];
    if !token_prefix_eq(after_native, loom_attr) {
        return false;
    }
    let loom_block = loom_attr.len();
    after_native
        .get(loom_block)
        .is_some_and(|token| token.text == "{")
        && close_of(after_native, loom_block) + 1 == after_native.len()
}

fn required_effects(
    tokens: &[Token],
    methods: &[(&str, &str)],
    subject: &str,
) -> Vec<(usize, String)> {
    methods
        .iter()
        .filter(|(name, expected)| {
            let expected = super::tokens::tokens(expected);
            !method_body(tokens, name).is_some_and(|body| {
                executable_pool_tokens(body).eq(expected.iter().map(|token| token.text.as_str()))
            })
        })
        .map(|(name, _)| {
            (
                1,
                format!("{subject}: {name} must execute the recorded operations"),
            )
        })
        .collect()
}

fn executable_pool_tokens(tokens: &[Token]) -> impl Iterator<Item = &str> {
    let mut at = 0;
    std::iter::from_fn(move || {
        while let Some(token) = tokens.get(at) {
            if matches!(token.text.as_str(), "proof_decl" | "proof_with")
                && tokens.get(at + 1).is_some_and(|token| token.text == "!")
                && tokens.get(at + 2).is_some_and(|token| token.text == "{")
            {
                at = close_of(tokens, at + 2) + 1;
            } else {
                at += 1;
                return Some(token.text.as_str());
            }
        }
        None
    })
}

fn one_pool_item(tokens: &[Token], head: &str, body: &str) -> bool {
    let head = super::tokens::tokens(head);
    unique_item_start(tokens, &head)
        .is_some_and(|start| item_body_matches(tokens, start + head.len() - 1, body))
}

fn item_body_matches(tokens: &[Token], open: usize, expected: &str) -> bool {
    let expected = super::tokens::tokens(expected);
    tokens
        .get(open + 1..=close_of(tokens, open))
        .is_some_and(|actual| {
            actual
                .iter()
                .map(|token| &token.text)
                .eq(expected.iter().map(|token| &token.text))
        })
}

fn unconditional_module_item(tokens: &[Token], head: &str, body: &str) -> bool {
    let head = super::tokens::tokens(head);
    let Some(start) = unique_item_start(tokens, &head) else {
        return false;
    };
    let mut at = 0;
    let mut attributed = false;
    while at < start {
        let rest = &tokens[at..];
        let matches = |prefix: &[&str]| {
            rest.iter()
                .take(prefix.len())
                .map(|token| token.text.as_str())
                .eq(prefix.iter().copied())
        };
        if matches(&["#", "!", "["]) {
            if rest
                .get(3)
                .is_some_and(|name| matches!(name.text.as_str(), "cfg" | "cfg_attr"))
            {
                return false;
            }
            at = close_of(tokens, at + 2) + 1;
        } else if matches(&["#", "["]) {
            attributed = true;
            at = close_of(tokens, at + 1) + 1;
        } else {
            attributed = false;
            at = if matches!(tokens[at].text.as_str(), "(" | "[" | "{") {
                close_of(tokens, at) + 1
            } else {
                at + 1
            };
        }
    }
    at == start && !attributed && item_body_matches(tokens, start + head.len() - 1, body)
}

fn unconditional_item_start(tokens: &[Token], head: &[Token]) -> Option<usize> {
    let start = unique_item_start(tokens, head)?;
    let mut at = 0;
    let mut attributed = false;
    while at < start {
        let rest = &tokens[at..];
        let matches = |prefix: &[&str]| {
            rest.iter()
                .take(prefix.len())
                .map(|token| token.text.as_str())
                .eq(prefix.iter().copied())
        };
        if matches(&["#", "!", "["]) {
            if rest
                .get(3)
                .is_some_and(|name| matches!(name.text.as_str(), "cfg" | "cfg_attr"))
            {
                return None;
            }
            at = close_of(tokens, at + 2) + 1;
        } else if matches(&["#", "["]) {
            attributed = true;
            at = close_of(tokens, at + 1) + 1;
        } else {
            attributed = false;
            at = if matches!(tokens[at].text.as_str(), "(" | "[" | "{") {
                close_of(tokens, at) + 1
            } else {
                at + 1
            };
        }
    }
    (at == start && !attributed).then_some(start)
}

fn unique_item_body<'a>(tokens: &'a [Token], head: &str) -> Option<&'a [Token]> {
    let head = super::tokens::tokens(head);
    let start = unique_item_start(tokens, &head)?;
    let open = start + head.len() - 1;
    tokens.get(open + 1..=close_of(tokens, open))
}

fn unique_item_start(tokens: &[Token], head: &[Token]) -> Option<usize> {
    let mut declarations = tokens
        .windows(head.len())
        .enumerate()
        .filter(|(_, window)| {
            window
                .iter()
                .map(|token| &token.text)
                .eq(head.iter().map(|token| &token.text))
        });
    let (start, _) = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    Some(start)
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
        "euhedral-data-structures/src/sync/take_all/checked.rs" => {
            (is_declared(&["pub", "(", "super", ")", "unsafe", "fn"]) && name(6) == Some("push"))
                || (is_declared(&["pub", "(", "super", ")", "fn"]) && name(5) == Some("seal"))
        }
        "euhedral-data-structures/src/pool/size_class_pool/available_slots/credits.rs" => {
            is_declared(&["pub", "(", "super", ")", "fn"])
                && name(5) == Some("reserve_with_progress")
                && implementation_item(tokens, start, &["impl", "Credits", "{"])
        }
        "euhedral-data-structures/src/pool/size_class_pool/available_slots.rs" => {
            is_declared(&["fn"])
                && matches!(name(1), Some("scan_after_miss" | "claim_from_word"))
                && implementation_item(tokens, start, &["impl", "AvailableSlots", "{"])
        }
        _ => false,
    }
}

const TAGGED_RETRIES: &[&str] = &[
    "current_tagged",
    "guard_current",
    "detach_tagged",
    "pop_tagged",
    "push_tagged",
];

const DETACHED_POP: &str = "euhedral-data-structures/src/pool/banked_lifo/cohort_detached/pop.rs";
const SIZE_CLASS_SETTLE: &str = "euhedral-data-structures/src/pool/size_class_pool/settle.rs";
const RECORD_PIN: &str = "euhedral-data-structures/src/pool/banked_lifo/pin.rs";
const METADATA_BITMAP: &str = "euhedral-data-structures/src/pool/banked_lifo/free_ids.rs";
pub(super) const EPOCH_ALLOCATION: &str =
    "euhedral-data-structures/src/pool/banked_lifo/epoch_allocate.rs";

/// Only the native allocation retry may omit a termination bound. Keep the inner scan bounded.
fn epoch_retry(tokens: &[Token]) -> Option<(usize, std::ops::Range<usize>)> {
    let implementation = super::tokens::tokens("#[verus_verify] impl BankedLifo {");
    let owner = unconditional_item_start(tokens, &implementation)? + implementation.len() - 1;
    let head = super::tokens::tokens(
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(super) fn new_epoch(&self) -> usize {",
    );
    let attribute = unique_item_start(tokens, &head)?;
    let (_, open, end) = method_bounds(tokens, "new_epoch", None)?;
    let body = tokens.get(open + 1..end)?;
    let retry = super::tokens::tokens(
        "held = reservation; floor = Some(revision); misses = misses.push(progress@); } }",
    );
    let resume = unique_item_start(body, &retry)?;
    (resume + retry.len() == body.len()
        && owner < attribute
        && end < close_of(tokens, owner)
        && open == attribute + head.len() - 1
        && !body
            .iter()
            .any(|token| matches!(token.text.as_str(), "continue" | "while"))
        && unique_item_start(body, &super::tokens::tokens("self.try_allocate_epoch()")).is_some()
        && unique_item_start(body, &super::tokens::tokens("self.resume_epoch_scan(")).is_some()
        && implementation_item(tokens, attribute, &["impl", "BankedLifo", "{"])
        && body.iter().filter(|token| token.text == "cfg_attr").count() == 1
        && body.iter().filter(|token| token.text == "loop").count() == 1)
        .then_some((attribute, open + 1..end))
}

pub(super) const COHORT_PUSH: &str =
    "euhedral-data-structures/src/pool/banked_lifo/cohort_push/retry.rs";

pub(super) const COHORT_POP: &str =
    "euhedral-data-structures/src/pool/banked_lifo/cohort_remove/retry.rs";

pub(super) const COHORT_DETACH: &str =
    "euhedral-data-structures/src/pool/banked_lifo/cohort_detach/retry.rs";

/// The cohort caller retries exactly one checked attempt with its returned slot custody.
fn push_retry(tokens: &[Token]) -> Option<(usize, std::ops::Range<usize>)> {
    let implementation = super::tokens::tokens("#[verus_verify] impl BankedLifo {");
    let owner = unconditional_item_start(tokens, &implementation)? + implementation.len() - 1;
    let head = super::tokens::tokens(
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::pool::banked_lifo) fn push_cohort<'a>(&'a self, head: &LifoHead, slot: u32) {",
    );
    let attribute = unique_item_start(tokens, &head)?;
    let (_, open, end) = method_bounds(tokens, "push_cohort", None)?;
    let body = tokens.get(open + 1..end)?;
    let resume = super::tokens::tokens(
        "retries = retries.push((before, prior, attempt)); held = attempt.retry.tracked_unwrap(); } }",
    );
    (owner < attribute
        && end < close_of(tokens, owner)
        && open == attribute + head.len() - 1
        && implementation_item(tokens, attribute, &["impl", "BankedLifo", "{"])
        && unique_item_start(body, &resume)? + resume.len() == body.len()
        && unique_item_start(
            body,
            &super::tokens::tokens("self.try_push_cohort(head, node, slot)"),
        )
        .is_some()
        && !body
            .iter()
            .any(|token| matches!(token.text.as_str(), "continue" | "while"))
        && body.iter().filter(|token| token.text == "cfg_attr").count() == 1
        && body.iter().filter(|token| token.text == "loop").count() == 1)
        .then_some((attribute, open + 1..end))
}

/// The cohort pop retries admission and detached fallback through checked single-step helpers.
fn pop_retry(tokens: &[Token]) -> Option<(usize, std::ops::Range<usize>)> {
    let implementation = super::tokens::tokens("#[verus_verify] impl BankedLifo {");
    let owner = unconditional_item_start(tokens, &implementation)? + implementation.len() - 1;
    let head = super::tokens::tokens(
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::pool::banked_lifo) fn pop_cohort(&self, head: &LifoHead) -> Option<u32> {",
    );
    let attribute = unique_item_start(tokens, &head)?;
    let (_, open, end) = method_bounds(tokens, "pop_cohort", None)?;
    let body = tokens.get(open + 1..end)?;
    let tail = super::tokens::tokens("proof_with! { |= Tracked(outcome) } Some(slot)");
    (owner < attribute
        && end < close_of(tokens, owner)
        && open == attribute + head.len() - 1
        && implementation_item(tokens, attribute, &["impl", "BankedLifo", "{"])
        && unique_item_start(body, &tail)? + tail.len() == body.len()
        && unique_item_start(body, &super::tokens::tokens("self.try_admit_pop(head)")).is_some()
        && unique_item_start(
            body,
            &super::tokens::tokens("self.try_retry_pop(head, epoch_id)"),
        )
        .is_some()
        && unique_item_start(
            body,
            &super::tokens::tokens("self.finish_detached_pop(head, epoch_id)"),
        )
        .is_some()
        && !body
            .iter()
            .any(|token| matches!(token.text.as_str(), "continue" | "while"))
        && body.iter().filter(|token| token.text == "cfg_attr").count() == 2
        && body.iter().filter(|token| token.text == "loop").count() == 2)
        .then_some((attribute, open + 1..end))
}

/// The cohort detach retries only through its checked single-step attempt.
fn detach_retry(tokens: &[Token]) -> Option<(usize, std::ops::Range<usize>)> {
    let implementation = super::tokens::tokens("#[verus_verify] impl BankedLifo {");
    let owner = unconditional_item_start(tokens, &implementation)? + implementation.len() - 1;
    let head = super::tokens::tokens(
        "#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::pool::banked_lifo) fn detach_cohort(&self, head: &LifoHead) -> u32 {",
    );
    let attribute = unique_item_start(tokens, &head)?;
    let (_, open, end) = method_bounds(tokens, "detach_cohort", None)?;
    let body = tokens.get(open + 1..end)?;
    let tail = super::tokens::tokens("proof_with! { |= Tracked(outcome) } first }; } } }");
    (owner < attribute
        && end < close_of(tokens, owner)
        && open == attribute + head.len() - 1
        && implementation_item(tokens, attribute, &["impl", "BankedLifo", "{"])
        && unique_item_start(body, &tail)? + tail.len() == body.len()
        && unique_item_start(body, &super::tokens::tokens("self.try_detach_cohort(head)"))
            .is_some()
        && !body
            .iter()
            .any(|token| matches!(token.text.as_str(), "continue" | "while"))
        && body.iter().filter(|token| token.text == "cfg_attr").count() == 1
        && body.iter().filter(|token| token.text == "loop").count() == 1)
        .then_some((attribute, open + 1..end))
}

fn allows_pool_retry_attribute(path: &str, tokens: &[Token], start: usize) -> bool {
    if path == COHORT_PUSH {
        return push_retry(tokens).is_some_and(|(attribute, _)| start == attribute);
    }
    if path == COHORT_POP {
        return pop_retry(tokens).is_some_and(|(attribute, _)| start == attribute);
    }
    if path == COHORT_DETACH {
        return detach_retry(tokens).is_some_and(|(attribute, _)| start == attribute);
    }
    if path == EPOCH_ALLOCATION {
        return epoch_retry(tokens).is_some_and(|(attribute, _)| start == attribute);
    }
    let owner = match path {
        "euhedral-data-structures/src/pool/banked_lifo/banks.rs" => "FastHead",
        METADATA_BITMAP => "FreeIds",
        RECORD_PIN => "BankedLifo",
        _ => return false,
    };
    let prefix = [
        "#",
        "[",
        "cfg_attr",
        "(",
        "verus_keep_ghost",
        ",",
        "verifier",
        "::",
        "exec_allows_no_decreases_clause",
        ")",
        "]",
    ];
    let Some(head) = tokens.get(start..start + prefix.len()) else {
        return false;
    };
    if !head.iter().map(|token| token.text.as_str()).eq(prefix)
        || !implementation_item(tokens, start, &["impl", owner, "{"])
    {
        return false;
    }
    let declaration: Vec<_> = tokens[start + prefix.len()..]
        .iter()
        .take(6)
        .map(|token| token.text.as_str())
        .collect();
    if path == METADATA_BITMAP {
        return declaration.starts_with(&["fn", "claim_word"]);
    }
    if path == RECORD_PIN {
        return declaration == ["pub", "(", "super", ")", "fn", "try_pin_record"];
    }
    declaration.starts_with(&["fn", "current_tagged"])
        || matches!(declaration.as_slice(),
            ["pub", "(", "super", ")", "fn", method] if *method != "current_tagged" && TAGGED_RETRIES.contains(method))
}

/// These attributes attach invariants to the checked loops without changing their Rust bodies.
fn allows_pool_loop_invariant(path: &str, tokens: &[Token], start: usize) -> bool {
    let prefix = [
        "#",
        "[",
        "cfg_attr",
        "(",
        "verus_keep_ghost",
        ",",
        "verus_spec",
        "(",
        "invariant",
    ];
    let Some(head) = tokens.get(start..start + prefix.len()) else {
        return false;
    };
    if !head.iter().map(|token| token.text.as_str()).eq(prefix) {
        return false;
    }
    let spec_end = close_of(tokens, start + prefix.len() - 2);
    if path == DETACHED_POP {
        return allows_detached_pop_loop(tokens, start, start + prefix.len(), spec_end);
    }
    let suffix = tokens.get(spec_end..).unwrap_or_default();
    let suffix: Vec<_> = suffix
        .iter()
        .take(10)
        .map(|token| token.text.as_str())
        .collect();
    if path == COHORT_PUSH {
        return suffix.starts_with(&[")", ")", "]", "loop", "{"])
            && push_retry(tokens).is_some_and(|(_, body)| body.contains(&start));
    }
    if path == COHORT_POP {
        return suffix.starts_with(&[")", ")", "]", "loop", "{"])
            && pop_retry(tokens).is_some_and(|(_, body)| body.contains(&start));
    }
    if path == COHORT_DETACH {
        return suffix.starts_with(&[")", ")", "]", "loop", "{"])
            && detach_retry(tokens).is_some_and(|(_, body)| body.contains(&start));
    }
    if path == EPOCH_ALLOCATION {
        return suffix.starts_with(&[")", ")", "]", "loop", "{"])
            && epoch_retry(tokens).is_some_and(|(_, body)| body.contains(&start));
    }
    let methods: &[&str] = match path {
        "euhedral-data-structures/src/pool/banked_lifo/banks.rs"
            if suffix.starts_with(&[")", ")", "]", "loop", "{"])
                || suffix.starts_with(&[")", ")", "]", "attempt", ":", "loop", "{"]) =>
        {
            TAGGED_RETRIES
        }
        "euhedral-data-structures/src/pool/banked_lifo/link.rs"
            if suffix.starts_with(&[")", ")", "]", "while", "index", "<", "capacity"]) =>
        {
            &["allocate"]
        }
        "euhedral-data-structures/src/pool/banked_lifo/link.rs"
            if suffix.starts_with(&[")", ")", "]", "while", "index", "<", "bound"]) =>
        {
            &["chain_length"]
        }
        "euhedral-data-structures/src/pool/banked_lifo/epoch.rs"
            if suffix.starts_with(&[")", ")", "]", "while", "index", "<", "count"])
                && tokens[start + prefix.len()..spec_end]
                    .windows(4)
                    .any(|part| {
                        part.iter().map(|token| token.text.as_str()).eq([
                            "decreases",
                            "count",
                            "-",
                            "index",
                        ])
                    }) =>
        {
            &["allocate"]
        }
        "euhedral-data-structures/src/pool/banked_lifo/record.rs"
            if suffix.starts_with(&[")", ")", "]", "while", "index", "<", "count"]) =>
        {
            &["allocate"]
        }
        METADATA_BITMAP if suffix.starts_with(&[")", ")", "]", "loop", "{"]) => &["claim_word"],
        RECORD_PIN if suffix.starts_with(&[")", ")", "]", "loop", "{"]) => &["try_pin_record"],
        METADATA_BITMAP
            if suffix.starts_with(&[")", ")", "]", "while", "index", "<", "length"]) =>
        {
            &["new", "take_below"]
        }
        SIZE_CLASS_SETTLE
            if suffix.starts_with(&[
                ")",
                ")",
                "]",
                "while",
                "*",
                "next",
                "!",
                "=",
                "EMPTY_INDEX",
                "{",
            ]) =>
        {
            &["drain_walk", "unwind_walk"]
        }
        _ => return false,
    };
    methods.iter().any(|method| {
        method_body(tokens, method)
            .is_some_and(|body| body.iter().any(|token| std::ptr::eq(token, &tokens[start])))
    })
}

fn allows_detached_pop_loop(
    tokens: &[Token],
    start: usize,
    invariant: usize,
    spec_end: usize,
) -> bool {
    let Some(declaration) = tokens
        .windows(2)
        .position(|tokens| tokens[0].text == "fn" && tokens[1].text == "pop_detached")
    else {
        return false;
    };
    if !implementation_item(tokens, declaration, &["impl", "BankedLifo", "{"]) {
        return false;
    }
    let Some(method) = method_body(tokens, "pop_detached") else {
        return false;
    };
    let Some(before_attribute) = start.checked_sub(1).and_then(|at| tokens.get(at)) else {
        return false;
    };
    if before_attribute.text == "]"
        || !method
            .iter()
            .any(|token| std::ptr::eq(token, &tokens[start]))
        || method
            .iter()
            .filter(|token| token.text == "cfg_attr")
            .count()
            != 1
    {
        return false;
    }
    let clauses: Vec<_> = tokens[invariant..spec_end]
        .iter()
        .map(|token| token.text.as_str())
        .collect();
    let decreases = ["decreases", "observed", ".", "rank", "(", ")", ","];
    let Some(invariant) = clauses.strip_suffix(&decreases) else {
        return false;
    };
    if invariant.is_empty() || invariant.contains(&"decreases") || invariant.contains(&"ensures") {
        return false;
    }
    let Some(end) = tokens.get(spec_end..spec_end + 5) else {
        return false;
    };
    if !end
        .iter()
        .map(|token| token.text.as_str())
        .eq([")", ")", "]", "loop", "{"])
    {
        return false;
    }
    let open = spec_end + 4;
    let close = close_of(tokens, open);
    let Some(mut source) = tokens.get(open + 1..close) else {
        return false;
    };
    let mut native = Vec::new();
    while let Some(token) = source.first() {
        let count = if matches!(token.text.as_str(), "proof" | "proof_decl" | "proof_with")
            && source.get(1).is_some_and(|token| token.text == "!")
            && source.get(2).is_some_and(|token| token.text == "{")
        {
            close_of(source, 2) + 1
        } else {
            native.push(token.text.as_str());
            1
        };
        source = &source[count..];
    }
    let expected = super::tokens::tokens(
        "let slot = current as u32;
         let cut = (current >> 32) as u32;
         if cut != 0 { self.install_suffix(epoch, current); }
         let next = { self.links[slot as usize].load() };
         let next_word = cursor(next, cut);
         let result = { epoch.compare_cursor(current, next_word) };
         match result {
             Ok(_) => { return { slot }; }
             Err(actual) => { current = actual; }
         }",
    );
    native
        .into_iter()
        .eq(expected.iter().map(|token| token.text.as_str()))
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
        "collections/intrusive_list/iteration.rs" => &["reliable"],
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

/// Requires an explicit unrestricted mask and allows unwind at a user-code dispatch site.
pub(super) fn has_unrestricted_mask(tokens: &[Token], name: &str) -> bool {
    let mut declarations = tokens
        .windows(2)
        .enumerate()
        .filter(|(_, pair)| pair[0].text == "fn" && pair[1].text == name);
    let Some((start, _)) = declarations.next() else {
        return false;
    };
    if declarations.next().is_some() {
        return false;
    }

    let mut at = start + 2;
    while let Some(token) = tokens.get(at) {
        match token.text.as_str() {
            "opens_invariants" => {
                return tokens.get(at + 1).is_some_and(|t| t.text == "any")
                    && tokens.get(at + 2).is_some_and(|t| t.text == "{");
            }
            "no_unwind" | "fn" | "}" | ";" => return false,
            "(" | "[" | "{" => at = close_of(tokens, at) + 1,
            _ => at += 1,
        }
    }
    false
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
