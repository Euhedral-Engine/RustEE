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

use super::TestMounts;
use super::head_release;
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
    "vstd::arithmetic::div_mod::lemma_mod_multiples_vanish",
    "vstd::arithmetic::div_mod::lemma_small_div_converse",
    "vstd::arithmetic::div_mod::lemma_small_mod",
    "vstd::arithmetic::div_mod::lemma_sub_mod_noop",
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
    "vstd::bits::lemma_unsigned_int_max_is_pow2_minus_1",
    "vstd::bits::lemma_usize_low_bits_mask_is_mod",
    "vstd::bits::lemma_usize_pow2_no_overflow",
    "vstd::bits::lemma_usize_shl_is_mul",
    "vstd::bits::lemma_usize_shr_is_div",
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
    "vstd::resource::frac_opt::Frac",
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
    "vstd::std_specs::bits::axiom_usize_leading_zeros",
    "vstd::std_specs::bits::u64_leading_zeros",
    "vstd::std_specs::bits::usize_leading_zeros",
    "vstd::std_specs::cmp::PartialEqSpecImpl",
    "vstd::std_specs::iter::DoubleEndedIteratorSpecImpl",
    "vstd::std_specs::iter::ExactSizeIteratorSpecImpl",
    "vstd::std_specs::iter::IteratorSpec",
    "vstd::std_specs::iter::IteratorSpecImpl",
    "vstd::std_specs::vec::axiom_spec_len",
    "vstd::thread::IsThread",
    "vstd::tokens::CountToken",
    "vstd::tokens::ElementToken",
    "vstd::tokens::UniqueElementToken",
    "vstd::tokens::UniqueValueToken",
    "vstd::tokens::InstanceId",
    "vstd::tokens::UniqueElementToken",
    "vstd::tokens::ValueToken",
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

const LINK_SOURCE: &str = "euhedral-data-structures/src/queues/chunk/successor/native.rs";
const LINK_ATOMICS: [&str; 3] = [
    "publish_byte_link",
    "observe_byte_link",
    "publish_pointer_link",
];

/// Only these three single-operation leaves can run with an open LINK invariant.
fn link_atomic_attribute(tokens: &[Token], method: &str) -> Option<usize> {
    let body = match method {
        "observe_byte_link" => String::from(
            "let ghost before = view@;
             let (value, Ghost(read)) = tag.load(Ordering::Acquire, Tracked(view), Tracked(point));
             let tracked handoff = match published {
                 Some(release) => acquired_link(release, *point, value, before, view@, read),
                 None => None,
             };
             (value, (Tracked(handoff), Ghost(read))) }",
        ),
        "publish_byte_link" | "publish_pointer_link" => {
            let word = if method == "publish_byte_link" {
                "LINK"
            } else {
                "marker"
            };
            format!("let ghost prior = *point;
                let ghost before = view@;
                let Ghost(release) = tag.store({word}, Ordering::Release, Tracked(view), Tracked(point));
                proof {{ published_latest(prior, *point, before, view@, {word}, vacant, release); }}
                let tracked (published, producer) = published_link(staged, prior, *point, {word}, before, view@, release);
                (Tracked(published), Tracked(producer)) }}")
        }
        _ => return None,
    };
    let block = super::tokens::tokens("verus! { #[verifier::atomic]");
    let open = unconditional_item_start(tokens, &block)? + 2;
    let items = tokens.get(open + 1..close_of(tokens, open))?;
    let arguments = if method == "publish_pointer_link" {
        "tag: &PAtomicWeakPtr<u8>, marker: *mut u8,"
    } else {
        "tag: &PAtomicWeakU8,"
    };
    let header = super::tokens::tokens(&format!(
        r#"#[verifier::atomic] #[inline(always)]
            #[allow(clippy::type_complexity, reason = "the receipts erase from the physical access")]
            pub(in crate::queues) fn {method}<T>({arguments}"#
    ));
    let start = open + 1 + unconditional_item_start(items, &header)?;
    let (_, brace, _) = method_bounds(tokens, method, Some("no_unwind"))?;
    item_body_matches(tokens, brace, &body).then_some(start + 2)
}

/// The problems of a proven file, each with its line. `ghost_only`: only Verus compiles the file (it sits in a `verus/`
/// folder or is mounted under `#[cfg(verus_keep_ghost)]`), so all of it is held to the Verus-only rule. `listed_vstd`:
/// the file is outside the exempt folder, so it names only the `vstd` paths on `ALLOWED_VSTD`.
pub(super) fn proven_problems(
    path: &str,
    tokens: &[Token],
    ghost_only: bool,
    listed_vstd: bool,
    mounts: Option<TestMounts<'_>>,
) -> Vec<(usize, String)> {
    let unit_test_mount = mounts.and_then(|m| m.unit_test_line);
    let text = |at: usize| tokens.get(at).map_or("", |t| t.text.as_str());
    let before = |at: usize, back: usize| at.checked_sub(back).map_or("", text);
    let machine = machine_ranges(tokens);
    let mut problems = atomic_effect_problems(path, tokens);
    let release_attribute = head_release::attribute(path, tokens);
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
                && at.checked_sub(6).is_some_and(|start| {
                    allows_pool_retry_attribute(path, tokens, start)
                        || mp_reserve_retry_attribute(path, tokens, start)
                        || allows_consumer_clear_attribute(path, tokens, start)
                        || super::flow_control::allows_service_retry(path, tokens, start)
                });
            let partial_loop = attribute == "exec_allows_no_decreases_clause"
                && at.checked_sub(2).is_some_and(|start| {
                    super::frames::allows_batch_annotation(path, tokens, start, attribute)
                        || allows_utility_wait(path, tokens, start)
                        || super::flow_control::allows_identity_retry(path, tokens, start)
                });
            let prophetic = attribute == "prophetic"
                && at.checked_sub(2).is_some_and(|start| {
                    allows_owned_write_transition(path, tokens, start)
                        || allows_collection_prophecy(path, tokens, start)
                        || allows_task_pool_prophecy(path, tokens, start)
                        || super::generics::allows_dispatch_prophecy(path, tokens, start)
                        || (ghost_only
                            && path.starts_with("euhedral-core/src/ingest/")
                            && drain_prophecy(path, tokens, start))
                        || super::frames::allows_batch_annotation(path, tokens, start, attribute)
                });
            let release = attribute == "atomic" && release_attribute == Some(at);
            let link_atomic = attribute == "atomic"
                && path == LINK_SOURCE
                && LINK_ATOMICS
                    .iter()
                    .any(|method| link_atomic_attribute(tokens, method) == Some(at));
            if !ALLOWED_VERIFIER.contains(&attribute)
                && !link_atomic
                && !waiter_loop
                && !cas_retry
                && !guarded_retry
                && !prophetic
                && !partial_loop
                && !release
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
        } else if name == "requires" && requires_a_false_clause(tokens, at) {
            add(
                at,
                "unreachable scope",
                "`requires false` lets a function be called only from dead code and is disallowed in proven files"
                    .to_owned(),
            );
        } else if (name.starts_with("assume") || name.starts_with("admit"))
            && !super::flow_control::allows_initialized_slot(path, tokens, at)
        {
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
            if !keep_ghost
                && unit_test_mount != Some(token.line)
                && !at.checked_sub(2).is_some_and(|start| {
                    super::flow_control::allows_native_item(path, tokens, start)
                        || super::flow_control::allows_test_mount(path, tokens, start)
                })
            {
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
                        || super::flow_control::allows_view_clone(path, tokens, start)
                        || chunk_teardown_loop_start(path, tokens, start).is_some()
                        || allows_pool_retry_attribute(path, tokens, start)
                        || allows_consumer_clear_attribute(path, tokens, start)
                        || allows_pool_loop_invariant(path, tokens, start)
                        || allows_task_pool_start_invariant(path, tokens, start)
                        || super::flow_control::allows_flow_loop_invariant(path, tokens, start)
                        || super::flow_control::allows_registry_seed_invariant(path, tokens, start)
                        || super::flow_control::allows_service_run_invariant(path, tokens, start)
                        || super::flow_control::allows_service_retry(path, tokens, start)
                        || mp_reserve_retry_attribute(path, tokens, start)
                        || mp_reserve_loop_invariant(path, tokens, start)
                        || queue_allocation_loop_start(path, tokens, start).is_some()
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
                && !at.checked_sub(6).is_some_and(|start| {
                    super::flow_control::allows_native_item(path, tokens, start)
                })
                && !at.checked_sub(6).is_some_and(|start| {
                    super::flow_control::allows_view_clone(path, tokens, start)
                })
                && !at.checked_sub(4).is_some_and(|start| {
                    allows_waiter_loop(path, tokens, start)
                        || chunk_teardown_loop_start(path, tokens, start).is_some()
                        || allows_pool_retry_attribute(path, tokens, start)
                        || allows_consumer_clear_attribute(path, tokens, start)
                        || allows_pool_loop_invariant(path, tokens, start)
                        || allows_task_pool_start_invariant(path, tokens, start)
                        || super::flow_control::allows_flow_loop_invariant(path, tokens, start)
                        || super::flow_control::allows_registry_seed_invariant(path, tokens, start)
                        || super::flow_control::allows_service_run_invariant(path, tokens, start)
                        || super::flow_control::allows_service_retry(path, tokens, start)
                        || mp_reserve_retry_attribute(path, tokens, start)
                        || mp_reserve_loop_invariant(path, tokens, start)
                        || queue_allocation_loop_start(path, tokens, start).is_some()
                })
            {
                add(
                    at,
                    "build switch",
                    "`verus_keep_ghost` only in `#[cfg(verus_keep_ghost)]`".to_owned(),
                );
            }
        } else if listed_vstd && name == "vstd" {
            let name = vstd_path(tokens, at);
            let is_tagged_cell = path
                == "euhedral-data-structures/src/queues/chunk/tagged_payload.rs"
                && matches!(
                    name.as_str(),
                    "vstd::cell::pcell_maybe_uninit::PCell"
                        | "vstd::cell::pcell_maybe_uninit::PointsTo"
                );
            let tagged_slot_permission = matches!(
                path,
                "euhedral-data-structures/src/queues/chunk/tagged_allocation.rs"
                    | "euhedral-data-structures/src/queues/chunk/tagged_payload/physical.rs"
                    | "euhedral-data-structures/src/queues/core/assembly/activation/physical.rs"
            ) && name == "vstd::cell::pcell_maybe_uninit::PointsTo";
            let cursor_cell = path == "euhedral-data-structures/src/queues/core/storage.rs"
                && matches!(
                    name.as_str(),
                    "vstd::cell::pcell::PCell" | "vstd::cell::pcell::PointsTo"
                );
            let bounded_head_permission = path
                == "euhedral-data-structures/src/queues/core/initial_chunk.rs"
                && name == "vstd::cell::pcell::PointsTo";
            let queue_raw_owner = path == "euhedral-data-structures/src/queues/chunk/raw_owner.rs"
                && matches!(
                    name.as_str(),
                    "vstd::raw_ptr::PointsTo" | "vstd::raw_ptr::ptr_ref"
                );
            let key_home = path == "euhedral-core/src/generics/key_slot/home.rs"
                && name == "vstd::raw_ptr::PointsTo";
            let key_pacing = path == "euhedral-core/src/generics/key_slot/pacing.rs"
                && matches!(
                    name.as_str(),
                    "vstd::std_specs::bits::axiom_u128_leading_zeros"
                        | "vstd::std_specs::bits::u128_leading_zeros"
                );
            let publication = path == "euhedral-core/src/generics/downstream_slot/publication.rs";
            let publication_resource = publication && name == "vstd::resource::algebra::Resource";
            let publication_algebra = (publication
                || path == "euhedral-core/src/generics/downstream_slot/verus/order.rs")
                && name == "vstd::resource::algebra::ResourceAlgebra";
            let frame_owner_client = path == "euhedral-core/src/frames/verus/ownership.rs"
                && matches!(
                    name.as_str(),
                    "vstd::raw_ptr::ptr_ref"
                        | "vstd::std_specs::result::ResultAdditionalSpecFns"
                        | "vstd::layout::align_of::<"
                        | "vstd::layout::size_of::<"
                );
            let chain_balance = path == "euhedral-core/src/ingest/pipeline_runner/admission.rs"
                && matches!(
                    name.as_str(),
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                );
            let task_pool = matches!(
                (path, name.as_str()),
                (
                    TASK_GATE,
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                        | "vstd::wrapping::u64_specs"
                ) | (
                    TASK_SIGNALS,
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                        | "vstd::resource::exclusive::ExclusiveRA"
                ) | (TASK_PROTOCOL, "vstd::arithmetic::power2::lemma2_to64")
            );
            let signal_history = matches!(
                path,
                "euhedral-core/src/ingest/queue/signal.rs"
                    | "euhedral-core/src/ingest/queue/verus/history.rs"
            ) && matches!(
                name.as_str(),
                "vstd::resource::algebra::ResourceAlgebra"
                    | "vstd::resource::exclusive::ExclusiveRA"
            );
            let signal_record = path == "euhedral-core/src/ingest/queue/signal.rs"
                && name == "vstd::resource::algebra::Resource";
            let flow_control = matches!(
                (path, name.as_str()),
                (
                    "euhedral-core/src/flow_control/edge/flag.rs",
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                        | "vstd::resource::frac::FractionRA"
                ) | (
                    "euhedral-core/src/flow_control/registry/wake.rs",
                    "vstd::wrapping::u64_specs::wrapping_add"
                ) | (
                    "euhedral-core/src/flow_control/vertex/registration.rs",
                    "vstd::resource::algebra::Resource" | "vstd::resource::frac::FractionRA"
                ) | (
                    "euhedral-core/src/flow_control/base/identity.rs",
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                ) | (
                    "euhedral-core/src/flow_control/verus/edge_publication.rs",
                    "vstd::resource::algebra::Resource"
                        | "vstd::resource::algebra::ResourceAlgebra"
                ) | (
                    "euhedral-core/src/flow_control/edge/slot.rs",
                    "vstd::cell::pcell_maybe_uninit::PCell"
                        | "vstd::cell::pcell_maybe_uninit::PointsTo"
                )
            );
            if !ALLOWED_VSTD.contains(&name.as_str())
                && !flow_control
                && !task_pool
                && !signal_history
                && !signal_record
                && !chain_balance
                && !frame_owner_client
                && !key_home
                && !key_pacing
                && !publication_resource
                && !publication_algebra
                && !queue_raw_owner
                && !bounded_head_permission
                && !is_tagged_cell
                && !tagged_slot_permission
                && !cursor_cell
            {
                add(
                    at,
                    "vstd name",
                    format!(
                        "`{name}` is not on `ALLOWED_VSTD` (verus_trust/rules.rs); name each allowed path whole, \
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
            && unit_test_mount.map(|line| line + 1) != Some(token.line)
            && !mounts.is_some_and(|m| {
                m.proof_path_token == Some(at) || m.ordinary_proof_paths.contains(&at)
            })
            && !super::flow_control::allows_leaf_mount(path, tokens, at)
            && !at
                .checked_sub(9)
                .is_some_and(|start| super::flow_control::allows_test_mount(path, tokens, start)))
            || (name.starts_with("include") && text(at + 1) == "!")
        {
            add(
                at,
                "other source",
                format!("`{name}` takes code from a file that carries no label of its own"),
            );
        }
    }
    for (at, what) in ghost_only_problems(path, tokens, ghost_only, &machine) {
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

    const LOAD_STRIPE: &str = "let (value, Ghost(receipt)) = self.array.logical_slot(idx).load(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));";
    const LOAD_FLOAT_STRIPE: &str = "let (value, Ghost(receipt)) = self.array.logical_slot(idx).load_with(Ordering::Acquire, Tracked(&mut *view), Tracked(&mut *cursors));";
    if matches!(file, "atomic_long.rs" | "atomic_double.rs") {
        return atomic_callback_problems(tokens, file == "atomic_double.rs");
    }

    let methods: &[(&str, &[&str])] = match file {
        "padded_atomic_long_array.rs" => &[(
            "fill_with",
            &[
                "let Ghost(receipt) = self.logical_slot(idx).store(value, order, Tracked(&mut *view), Tracked(&mut *cursors));",
            ],
        )],
        "padded_atomic_double_array.rs" => &[(
            "fill_with",
            &[
                "let Ghost(receipt) = self.logical_slot(idx).store_with(value, order, Tracked(&mut *view), Tracked(&mut *cursors));",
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
                    "let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap(0, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors));",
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
                    "let (value, Ghost(receipt)) = self.array.logical_slot(idx).swap_with(0.0, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors));",
                ],
            ),
        ],
        _ => return Vec::new(),
    };
    let sized = matches!(file, "padded_long_adder.rs" | "padded_double_adder.rs");
    let sizing = (sized && !adder_uses_reported_width(tokens)).then(|| {
        (
            1,
            "atomic effects: the adder must keep the platform result and use one stripe on failure"
                .to_owned(),
        )
    });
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
        .chain(sizing)
        .collect()
}

/// The returned stripe count is meaningful only if the receipt keeps the actual query result.
fn adder_uses_reported_width(tokens: &[Token]) -> bool {
    let exact_body = |name, expected| {
        method_bounds(tokens, name, None)
            .is_some_and(|(_, open, _)| item_body_matches(tokens, open, expected))
    };
    exact_body(
        "new",
        "let detected = super::parallelism::available_stripes();
         let length = detected.unwrap_or(1);
         proof_decl! { let tracked access; }
         let adder = {
             proof_with! { Ghost(namespace), Ghost(padding), Ghost(ordered) => Tracked(access) }
             Self::with_length(length)
         };
         proof_decl! {
             let tracked (view, cursors) = access;
             let tracked sized = (view, cursors, detected);
         }
         proof_with! { |= Tracked(sized) }
         adder }",
    ) && exact_body(
        "default",
        "proof_with! { Ghost(0), Ghost(1), Ghost(false) => _ }
         Self::new() }",
    )
}

fn atomic_callback_problems(tokens: &[Token], float: bool) -> Vec<(usize, String)> {
    let (load, exchange, witness) = if float {
        (
            "let (word, Ghost(load)) = self.bits.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));
             let previous = f64::from_bits(word);",
            "self.bits.compare_exchange::<WEAK>(word, next.to_bits(), Ordering::SeqCst,
                Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut *cursors),)",
            "FloatCallbackWitness",
        )
    } else {
        (
            "let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));",
            "self.compare_exchange::<WEAK>(previous, next, Ordering::SeqCst,
                failure_order, Tracked(&mut *view), Tracked(&mut *cursors),)",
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

pub(super) fn method_body<'a>(tokens: &'a [Token], method: &str) -> Option<&'a [Token]> {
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

/// The walk forwards each slot once. Its only build switch is the checked loop contract.
fn one_delivery_per_step(tokens: &[Token]) -> bool {
    let Some(body) = method_body(tokens, "drain_walk") else {
        return false;
    };
    let attribute = super::tokens::tokens("#[cfg_attr(verus_keep_ghost, verus_spec(invariant");
    let Some(start) = unique_item_start(body, &attribute) else {
        return false;
    };
    let end = close_of(body, start + 1);
    let native = super::tokens::tokens(
        "while *next != EMPTY_INDEX {
            let value = { self.walk_step(next) };
            { deliver(&mut f, value); }
        }
        ()",
    );
    executable_pool_tokens(&body[..start]).next().is_none()
        && body.get(end + 1..).is_some_and(|rest| {
            executable_pool_tokens(rest).eq(native.iter().map(|token| token.text.as_str()))
        })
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
        let defaults = [
            ("SinglePool", "impl<T> Default for SinglePool<T> {"),
            ("SharedPool", "impl<T> Default for SharedPool<T> {"),
        ];
        let default_problems = defaults
            .iter()
            .filter(|(_, head)| {
                !unconditional_module_item(tokens, head, "fn default() -> Self { Self::new() } }")
            })
            .map(|(name, _)| {
                (
                    1,
                    format!("object pool effects: {name}::default must use Self::new"),
                )
            });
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
        return drop_problems
            .chain(default_problems)
            .chain(delegate_problems)
            .collect();
    }

    let methods: &[(&str, &str)] = match file {
        "size_class_pool/dispatch.rs" => &[(
            "drain_class",
            "let Some(head) = self.find_class_head(class) else { return { () }; };
             let next = { self.lifo.detach(head) };
             let mut guard = DrainGuard { pool: self, next };
             { self.drain_walk(&mut guard.next, f); }
             ()",
        )],
        "size_class_pool/settle.rs" => {
            let mut problems = required_effects(
                tokens,
                &[("deliver", "callback(value);")],
                "size-class drain",
            );
            if !one_delivery_per_step(tokens) {
                problems.push((
                    1,
                    "size-class drain: drain_walk must deliver each returned value once".to_owned(),
                ));
            }
            return problems;
        }
        "queue_boundary.rs" => &[
            (
                "bounded_pair",
                "proof! {
                    assert(MAX_CAPACITY < MAX_SIZE) by (compute);
                }
                let (consumer, producer, shared, fresh) = {
                    Queue::<T, Multi, C>::bounded_mp_pair(capacity, namespace)
                };
                (consumer, producer, QueueAccess { shared }, fresh)",
            ),
            (
                "offer",
                "let (result, Tracked(transfer), Ghost(refused), remaining) = producer.offer_bounded_tagged(
                    item, Tracked(_access.shared.borrow().borrow()), Tracked(shared), Tracked(owned),
                );
                let ghost observed = OfferObservation {
                    producer: *producer,
                    ledger: _access.ledger_id(),
                    original: owned.occurrence(),
                    result,
                    transfer,
                    refused,
                };
                (result, Ghost(observed), remaining, Tracked(transfer))",
            ),
            (
                "refill",
                "let (removed, owned, Ghost(empty_read)) = consumer.drain_bounded_into(
                    buffer, limit, Tracked(_access.shared.borrow().borrow()), Tracked(read),
                );
                proof {
                    if let Some(witness) = empty_read {
                        assert(_access.witnesses_empty_front(witness, removed@.stopped));
                    }
                }
                (removed, owned)",
            ),
            (
                "poll",
                "let tracked mut current = ViewSeen::new();
                let (item, observed, owned, Ghost(empty_read), next_idle) = consumer.poll_bounded_tagged(
                    Tracked(_access.shared.borrow().borrow()), Tracked(read), Tracked(extra),
                    Tracked(&mut current), Tracked(idle),
                );
                proof {
                    if let Some(witness) = empty_read {
                        assert(_access.witnesses_empty_front(witness, observed@.unwrap().stopped));
                    }
                }
                (item, observed, owned, next_idle)",
            ),
            (
                "clear_single",
                "let (observed, Ghost(empty_read), retired) = consumer.clear_bounded(
                    Tracked(_access.shared.borrow().borrow()), Tracked(read),
                );
                proof {
                    assert(_access.witnesses_empty_front(empty_read, observed@.stopped));
                }
                (observed, retired)",
            ),
            (
                "clear_shared_batch",
                "let (cleared, batch, Ghost(empty_read), retired) = consumer.clear_bounded_single(
                    Tracked(_access.shared.borrow().borrow()), Tracked(read), Tracked(extra),
                );
                let ghost observed = SharedClear {
                    queue: consumer_id(*consumer),
                    attempts: seq![(*consumer, cleared)],
                    discarded: if cleared { seq![*consumer] } else { Seq::empty() },
                    released: if cleared { seq![*consumer] } else { Seq::empty() },
                };
                proof {
                    if let Some(witness) = empty_read {
                        assert(_access.witnesses_empty_front(witness, batch@.unwrap().stopped));
                    }
                }
                (cleared, Ghost(observed), batch, retired)",
            ),
        ],
        "recycler/native.rs" => &[
            ("downgrade", "WeakReturn(Arc::downgrade(strong))"),
            ("clone_weak", "WeakReturn(Weak::clone(&weak.0))"),
            ("upgrade", "weak.0.upgrade()"),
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
                let (result, _observed, _remaining, _accepted) = verus_exec_expr!(offer(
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
                    let (result, _offered, _remaining, _accepted) = verus_exec_expr!(offer(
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
                    let (_observed, _retired) = verus_exec_expr!(clear_single(&mut self.consumer, &self.access, Tracked(read)));
                    ()"),
            ], single_header));
            let shared_header = "#[verus_verify] impl<T> SharedPool<T> {";
            let shared = unique_item_body(tokens, shared_header).unwrap_or(&[]);
            problems.extend(required_effects(shared, &[
                factory,
                ("close", "let Self { mut producer, consumer: _consumer, .. } = self; producer.close(); ()"),
                ("take", "let (item, _observed, _owned, _next_idle) =
                    verus_exec_expr!(poll(&self.consumer, &self.access, Tracked(read), Tracked(extra), Tracked(idle))); item"),
                ("clear", "let (cleared, _claims, _batch, _retired) =
                    verus_exec_expr!(clear_shared_batch(&self.consumer, &self.access, Tracked(read), Tracked(extra)));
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

fn slot_word_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    const CHUNK: &str = "euhedral-data-structures/src/queues/chunk.rs";
    const COMPACT: &str = "euhedral-data-structures/src/queues/chunk/compact_payload.rs";
    const TAGGED_PAYLOAD: &str = "euhedral-data-structures/src/queues/chunk/tagged_payload.rs";
    const TAGS: &str = "euhedral-data-structures/src/queues/chunk/slot_link.rs";
    const BYTE: &str = "euhedral-weak-memory/src/atomic_weak.rs";
    const POINTER: &str = "euhedral-weak-memory/src/atomic_weak/pointer.rs";
    const EDGE_SLOT: &str = "euhedral-core/src/flow_control/edge/slot.rs";
    let (drop_sites, peek_sites) = match path {
        CHUNK => (0, 0),
        TAGGED_PAYLOAD | EDGE_SLOT => (1, 0),
        COMPACT => (1, 1),
        TAGS => (4, 2),
        BYTE => (1, 0),
        POINTER => (1, 1),
        _ => (0, 0),
    };
    let mut problems = Vec::new();
    for (name, sites) in [
        ("word_for_drop", drop_sites),
        ("borrow_word_for_peek", peek_sites),
    ] {
        if tokens.iter().filter(|token| token.text == name).count() != sites {
            problems.push((1, format!("slot word access: unexpected use of {name}")));
        }
    }
    if path == EDGE_SLOT
        && !method_body(tokens, "take_for_drop").is_some_and(|body| {
            unique_item_start(
                body,
                &super::tokens::tokens("atomic.word_for_drop(Tracked(point), Ghost(tip))"),
            )
            .is_some()
        })
    {
        problems.push((
            1,
            "slot word access: edge teardown must read its owned tag".to_owned(),
        ));
    }
    if path == COMPACT
        && method_bounds(tokens, "peek_payload", None)
            .is_none_or(|(at, _, _)| at == 0 || tokens[at - 1].text != "unsafe")
    {
        problems.push((1, "compact peek requires an ordered handoff".to_owned()));
    }
    match path {
        BYTE => problems.extend(required_effects(
            tokens,
            &[("word_for_drop", "self.ato.get_mut()")],
            "slot word access",
        )),
        POINTER => problems.extend(required_effects(
            tokens,
            &[
                ("word_for_drop", "self.atomic.get_mut()"),
                ("borrow_word_for_peek", "unsafe { &*self.atomic.as_ptr() }"),
            ],
            "slot word access",
        )),
        head_release::COMPACT_SOURCE => {
            if head_release::attribute(path, tokens).is_none()
                || !one_word_effect(
                    tokens,
                    "store_for_peek",
                    "self.store(value, Ordering::Release, Tracked(view), Tracked(point))",
                )
            {
                problems.push((
                    1,
                    "compact peek publication must store once with Release".to_owned(),
                ));
            }
            if !one_word_effect(
                tokens,
                "store_for_peek_in",
                "self.store(value, Ordering::Release, Tracked(view), Tracked(&mut point))",
            ) {
                problems.push((
                    1,
                    "bounded compact peek publication must store once with Release".to_owned(),
                ));
            }
        }
        TAGS => {
            if head_release::attribute(path, tokens).is_none() {
                problems.push((1, "tagged front must use the checked Acquire".to_owned()));
            }
            for (tag, publish, observe) in [
                (
                    "ByteTag",
                    r#"#[allow(unused_variables, reason = "the receipts erase from native Rust")]
                    let receipts = verus_exec_expr! { native::publish_byte_link::<T>(
                        &self.atomic, Tracked(point), Tracked(view), Tracked(staged), Ghost(*successor), Ghost(vacant),
                    ) }; ()"#,
                    None,
                ),
                (
                    "PointerTag",
                    r#"#[allow(unused_variables, reason = "the receipts erase from native Rust")]
                    let receipts = verus_exec_expr! { native::publish_pointer_link::<T>(
                        &self.atomic, marker, Tracked(point), Tracked(view), Tracked(staged), Ghost(*successor), Ghost(vacant),
                    ) }; ()"#,
                    Some(
                        "let result = { native::observe_pointer_link::<T>(&self.atomic) }; result",
                    ),
                ),
            ] {
                let implementation =
                    unique_item_body(tokens, &format!("#[verus_verify] impl {tag} {{"))
                        .unwrap_or(&[]);
                problems.extend(required_effects(
                    implementation,
                    &[("word_for_drop", "verus_exec_expr! { self.atomic.word_for_drop(Tracked(point), Ghost(tip)) }"),
                      ("publish_link", publish)],
                    "checked slot tag dispatch",
                ));
                if let Some(observe) = observe {
                    problems.extend(required_effects(
                        implementation,
                        &[("observe_link", observe)],
                        "checked slot tag dispatch",
                    ));
                }
            }
            let pointer =
                unique_item_body(tokens, "#[verus_verify] impl PointerTag {").unwrap_or(&[]);
            problems.extend(required_effects(
                tokens,
                &[("release_for_peek_in", "self.atomic.store_for_peek_in::<K, S, P, R>(value, Tracked(view), Tracked(invariant), Tracked(request))")],
                "bounded compact slot publication",
            ));
            problems.extend(required_effects(
                pointer,
                &[
                    ("borrow_word_for_peek", "verus_exec_expr! { unsafe { self.atomic.borrow_word_for_peek(Tracked(point), Tracked(view), Tracked(publication)) } }"),
                    ("publish_value", "let _publication = verus_exec_expr! { self.atomic.store_for_peek(value, Tracked(point), Tracked(view)) }; ()"),
                ],
                "checked slot tag dispatch",
            ));
        }
        _ => {}
    }
    problems
}

fn compact_pointer_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let implementations: &[(&str, &str, &str, &str, &str)] = match path {
        "euhedral-core/src/frames/mod.rs" => &[
            (
                "#[repr(transparent)] pub struct FrameBox {",
                "ptr: NonNull<FrameHead>, }",
                "unsafe impl CompactPointer for FrameBox {",
                "let this = ManuallyDrop::new(self); ownership::cast_pointer::<_, u8>(this.ptr.as_ptr())",
                "Self { ptr: unsafe { NonNull::new_unchecked(ownership::cast_pointer::<_, FrameHead>(ptr)) }, }",
            ),
            (
                "#[repr(transparent)] pub struct TypedFrame<F> {",
                "raw: FrameBox, _marker: PhantomData<F>, }",
                "unsafe impl<F: Frame> CompactPointer for TypedFrame<F> {",
                "self.raw.into_raw()",
                "Self { raw: unsafe { FrameBox::from_raw(ptr) }, _marker: PhantomData, }",
            ),
        ],
        "euhedral-data-structures/tests/unit/queues/chunk.rs" => &[(
            "#[repr(transparent)] struct AlignedItem {",
            "ptr: ptr::NonNull<AlignedInner>, }",
            "unsafe impl CompactPointer for AlignedItem {",
            "let this = std::mem::ManuallyDrop::new(self); this.ptr.as_ptr().cast::<u8>()",
            "Self { ptr: unsafe { ptr::NonNull::new_unchecked(ptr.cast::<AlignedInner>()) }, }",
        )],
        _ => &[],
    };
    let mut problems = Vec::new();
    let sites = tokens
        .windows(2)
        .filter(|pair| pair[0].text == "CompactPointer" && pair[1].text == "for")
        .count();
    if sites != implementations.len() {
        problems.push((
            1,
            "compact pointer implementations must be audited".to_owned(),
        ));
    }
    for (representation, fields, head, into_raw, from_raw) in implementations {
        if !one_pool_item(tokens, representation, fields) {
            problems.push((
                1,
                format!("compact pointer representation: {representation}"),
            ));
        }
        let implementation = unique_item_body(tokens, head).unwrap_or(&[]);
        problems.extend(required_effects(
            implementation,
            &[("into_raw", into_raw), ("from_raw", from_raw)],
            "compact pointer conversions",
        ));
    }
    problems
}

pub(super) fn cleanup_effect_problems(path: &str, tokens: &[Token]) -> Vec<(usize, String)> {
    let mut problems = slot_word_problems(path, tokens);
    if path == "euhedral-core/src/frames/base/header_values.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "new_stopped_switch",
                    "let switch = { new_bool(true) }; switch",
                ),
                (
                    "sample_liveness",
                    "if let Some(switch) = switch {
                    let stopped = { load_bool(switch, Ordering::Acquire) }; !stopped
                } else { true }",
                ),
                (
                    "stop_shared",
                    "if let Some(switch) = switch {
                    { store_bool(switch, true, Ordering::Release); }
                    ()
                } else { () }",
                ),
            ],
            "frame kill switch ordering",
        ));
    }
    if path == "euhedral-core/src/frames/pipeline/routing.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                ("new_seed", "PAtomicWeakU64::new(value)"),
                (
                    "draw_seed",
                    "let (seed, _load) = verus_exec_expr! {
                     seeds.load(Ordering::Relaxed, Tracked(view), Tracked(&*points))
                 };
                 let inserted = next_seed(seed, span);
                 let _store = verus_exec_expr! {
                     seeds.store(inserted, Ordering::Relaxed, Tracked(view), Tracked(points))
                 };
                 seed",
                ),
            ],
            "pipeline seed ordering",
        ));
    }
    if path == "euhedral-core/src/frames/base/ownership.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                ("success", "Ok(())"),
                ("dispatch_owner", "dispatch(owner)"),
                ("on_error", "if let Err(error) = result { handle(error); }"),
                (
                    "dispatch_with_discarded_error",
                    "let _ = error; dispatch_owner(frame, recycle)",
                ),
                ("discard", "let _ = value;"),
                ("cast_pointer", "pointer as *mut U"),
                (
                    "transfer_pointer",
                    "let output = cast_pointer(pointer); output",
                ),
            ],
            "frame raw ownership transfer",
        ));
    }

    problems.extend(compact_pointer_problems(path, tokens));
    let Some(file) = path.strip_prefix("euhedral-data-structures/src/") else {
        return problems;
    };
    let adoption_retirement_sites = tokens
        .iter()
        .filter(|token| token.text == "retire_arc_adoption")
        .count();
    let expected_retirement_sites = usize::from(matches!(
        file,
        "queues/core/trusted_drop.rs" | "queues/core/assembly/arc_adoption.rs"
    ));
    if adoption_retirement_sites != expected_retirement_sites {
        problems.push((
            1,
            "queue Arc adoption retirement belongs to Core::drop".to_owned(),
        ));
    }
    let terminal_install_sites = tokens
        .iter()
        .filter(|token| token.text == "install_terminal")
        .count();
    let expected_terminal_install_sites = usize::from(
        file == "queues/chunk/assembly/retirement.rs"
            || file == "queues/chunk/tagged_payload/bounded_teardown.rs"
            || file == "queues/chunk/compact_payload/bounded_teardown.rs"
            || file == "queues/core/storage/reclamation.rs",
    );
    if terminal_install_sites != expected_terminal_install_sites {
        problems.push((
            1,
            "chunk terminal packet installation is exclusive to checked cleanup".to_owned(),
        ));
    }
    let chunk_drop_sites = tokens
        .iter()
        .filter(|token| token.text == "drop_slots")
        .count();
    let expected_chunk_drop_sites = usize::from(matches!(
        file,
        "queues/chunk/trusted_drop.rs" | "queues/chunk/assembly/retirement.rs"
    ));
    if chunk_drop_sites != expected_chunk_drop_sites {
        problems.push((1, "chunk slot scan belongs to Chunk::drop".to_owned()));
    }
    let unsafe_impl_count = tokens
        .windows(2)
        .filter(|pair| pair[0].text == "unsafe" && pair[1].text == "impl")
        .count();
    if (file == "queues/chunk.rs" && unsafe_impl_count != 0)
        || (file == "queues/chunk/trusted_drop.rs" && unsafe_impl_count != 2)
        || (file == "queues/chunk/tagged_payload.rs" && unsafe_impl_count != 1)
        || (file == "queues/chunk/tagged_payload/drop.rs" && unsafe_impl_count != 0)
        || (file == "queues/core.rs" && unsafe_impl_count != 0)
        || (file == "queues/core/trusted_drop.rs" && unsafe_impl_count != 2)
    {
        problems.push((
            1,
            "tagged payload storage: do not widen unsafe trait declarations".to_owned(),
        ));
    }

    let bounded_publication = match file {
        "queues/chunk/compact_payload/bounded_release.rs"
        | "queues/chunk/tagged_payload/bounded_release.rs" => Some("publish_bounded_payload"),
        "queues/chunk/slot_link/tagged_release.rs" => Some("release_bounded_tag"),
        "queues/core/assembly/bounded_loan.rs" => Some("commit_bounded_tail"),
        "queues/sp_access/native/bounded_tail.rs" => Some("sp_publish_bounded_tail"),
        _ => None,
    };
    if let Some(method) = bounded_publication {
        let mut declarations = tokens
            .windows(3)
            .filter(|site| site[1].text == "fn" && site[2].text == method);
        if declarations
            .next()
            .is_none_or(|site| site[0].text != "unsafe")
            || declarations.next().is_some()
        {
            problems.push((1, format!("bounded publication: {method} must be unsafe")));
        }
    }

    if file == "queues/chunk/slot_link/tagged_release.rs"
        && !one_word_effect(
            tokens,
            "release_bounded_tag",
            "self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(&mut point))",
        )
    {
        problems.push((
            1,
            "bounded tagged slot must publish FULL once with Release".to_owned(),
        ));
    }
    if file == "queues/chunk/tagged_payload/bounded_release.rs"
        && !method_body(tokens, "publish_bounded_payload").is_some_and(|body| {
            let put = super::tokens::tokens("self.value.put(value);");
            let publish = super::tokens::tokens("self.state.release_bounded_tag(core, self);");
            let site = |expected: &[Token]| body.windows(expected.len()).enumerate()
                .filter(|(_, window)| window.iter().map(|token| &token.text)
                    .eq(expected.iter().map(|token| &token.text)))
                .map(|(index, _)| index).collect::<Vec<_>>();
            matches!((site(&put).as_slice(), site(&publish).as_slice()), ([put], [publish]) if put < publish)
                && body.windows(2).filter(|pair|
                    matches!(pair[0].text.as_str(), "put" | "release_bounded_tag") && pair[1].text == "("
                ).count() == 2
        })
    {
        problems.push((1, "bounded tagged payload must initialize the original value cell before publication".to_owned()));
    }

    if file == "queues/sp_access/native/bounded_head.rs"
        && !one_word_effect(
            tokens,
            "sc_sample_bounded_head",
            "(self.0).load(Ordering::Relaxed, Tracked(view), Tracked(&parts.0))",
        )
    {
        problems.push((1, "bounded head must sample once with Relaxed".to_owned()));
    }

    if path == head_release::TAG_SOURCE && head_release::attribute(path, tokens).is_none() {
        problems.push((
            1,
            "queue tag store must be one checked FULL Release".to_owned(),
        ));
    }
    if path == head_release::SOURCE {
        if head_release::attribute(path, tokens).is_none() {
            problems.push((1, "queue head store must be one checked Release".to_owned()));
        }
        if !one_word_effect(
            tokens,
            "publish_head",
            "self.release_head_word(value, Tracked(view), Tracked(&mut right.point))",
        ) {
            problems.push((
                1,
                "queue head publication must use the shared Release".to_owned(),
            ));
        }
    }

    if file == "queues/sp_access/native/bounded_head/commit.rs"
        && !one_word_effect(
            tokens,
            "sc_commit_bounded_head",
            "self.release_head_word(value, Tracked(view), Tracked(&mut window.head.point))",
        )
    {
        problems.push((1, "bounded head must publish once with Release".to_owned()));
    }

    if file == "queues/sp_access/native/bounded_tail.rs"
        && !one_word_effect(
            tokens,
            "sp_publish_bounded_tail",
            "(self.0).store(value, Ordering::Release, Tracked(view), Tracked(window.tickets.tail.tracked_borrow_mut()))",
        )
    {
        problems.push((1, "bounded tail must publish once with Release".to_owned()));
    }

    if file == "queues/sp_access/native.rs" {
        for (name, body) in [
            (
                "claim_tail_word",
                "($word:expr, $current:expr, $next:expr, $view:expr, $point:expr, $limit:expr) => {
                    verus_exec_expr! {
                        super::counter_limits::compare_in_window($word, $current, $next, Tracked($view), Tracked($point), Tracked($limit))
                    }
                };
                ($word:expr, $current:expr, $next:expr, $view:expr, $point:expr) => {
                    verus_exec_expr! {
                        ($word).0.compare_exchange($current, $next, Ordering::AcqRel, Ordering::Relaxed, Tracked($view), Tracked($point))
                    }
                }; }",
            ),
            (
                "read_credit_head",
                "($word:expr, $view:expr, $point:expr) => {
                    verus_exec_expr! { ($word).0.load(Ordering::Acquire, Tracked($view), Tracked($point)) }
                }; }",
            ),
            (
                "write_credit_epoch",
                "($word:expr, $value:expr, $view:expr, $point:expr) => {
                    verus_exec_expr! { ($word).0.store($value, Ordering::Relaxed, Tracked($view), Tracked($point)) }
                }; }",
            ),
        ] {
            if !unconditional_credit_macro(tokens, name, body) {
                problems.push((1, format!("queue credit: {name} must use its recorded atomic effect")));
            }
        }
    }
    let credit_accesses: &[(&str, &str, &str)] = match file {
        "queues/sp_access/native.rs" => &[(
            "store_relaxed",
            "write_credit_epoch",
            "write_credit_epoch!(self, value, view, point)",
        )],
        "queues/sp_access/native/multi_producer.rs" => &[(
            "mp_claim",
            "claim_tail_word",
            "let (result, _operation) = claim_tail_word!(self, current, next, &mut *view, &mut *tail);",
        )],
        "queues/sp_access/native/shared_claim.rs" => &[(
            "mp_claim_shared",
            "claim_tail_word",
            "let (status, _event) = claim_tail_word!(self, current, next, &mut *view, &mut tail, limit); result = status;",
        )],
        "queues/sp_access/native/single_producer.rs" => &[(
            "refresh",
            "read_credit_head",
            "read_credit_head!(self, view, &head.point)",
        )],
        "queues/sp_access/native/bounded_refresh.rs" => &[
            (
                "acquire_bounded_credit_head",
                "read_credit_head",
                "read_credit_head!(self, view, &head.point)",
            ),
            (
                "install_bounded_credit",
                "write_credit_epoch",
                "write_credit_epoch!(self, value, view, &mut window.tickets.epoch)",
            ),
        ],
        "queues/sp_access/native/spsc_words.rs" => &[
            (
                "acquire_spsc_credit_head",
                "read_credit_head",
                "read_credit_head!(self, view, head_point)",
            ),
            (
                "install_spsc_credit",
                "write_credit_epoch",
                "write_credit_epoch!(self, value, view, &mut epoch)",
            ),
        ],
        _ => &[],
    };
    for (method, name, value) in credit_accesses {
        if !one_credit_effect(tokens, method, name, value) {
            problems.push((
                1,
                format!("queue credit: {method} must invoke {name} exactly once"),
            ));
        }
    }

    let reservation_loads: &[(&str, &str)] = match file {
        "queues/sp_access/native/shared_sample.rs" => &[
            (
                "mp_read_tail",
                "self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.tail))",
            ),
            (
                "mp_read_epoch",
                "self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.epoch))",
            ),
            (
                "mp_read_head",
                "self.0.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&state.head.0))",
            ),
        ],
        "queues/core/storage/mp_sample.rs" => &[(
            "mp_read_chunk",
            "self.tail_chunk.load(Ordering::Relaxed, Tracked(&mut *view), Tracked(chunk_ref))",
        )],
        "queues/sp_access/native/spsc_words.rs" => &[(
            "sp_publish_spsc_tail",
            "(self.0).store(value, Ordering::Release, Tracked(view), Tracked(&mut tail))",
        )],
        _ => &[],
    };
    for (method, effect) in reservation_loads {
        if !one_word_effect(tokens, method, effect) {
            problems.push((
                1,
                format!("queue reservation: {method} must read its word once"),
            ));
        }
    }
    // Preserve the same dispatch for callers outside the active-window theorem.
    if file == "queues/core/storage/mp_publish.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "mp_publish_offer",
                    "unsafe { self.mp_publish(chunk, tail, item); } Ok(())",
                ),
                (
                    "mp_publish",
                    "let _event = verus_exec_expr! { unsafe {
                        let tracked obj = shared.objective();
                        S::publish_reserved(self, chunk, position, item, Tracked(obj), Tracked(request), Tracked(seen))
                    } }; ()",
                ),
            ],
            "queue reservation",
        ));
    }
    if file == "queues/core/storage/mp_batch.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "publish_next",
                    "let distance = (index as i64) << SHIFT;
                    let position = tail.wrapping_add(distance);
                    unsafe {
                        self.mp_publish(chunk, position, item);
                    }
                    verus_exec_expr! { Tracked((BatchState { plan, shared, instance, grants, permits, events }, seen)) }",
                ),
                (
                    "mp_publish_batch",
                    "let publish = verus_exec_expr! {
                        |index: usize, item: T, state: Tracked<BatchProgress<'a, T, S>>|
                            -> (next: Tracked<BatchProgress<'a, T, S>>)
                            requires
                                index < count, plan.valid(self, chunk, tail, index as int, state@),
                                item == plan.input[plan.cursor + index],
                            ensures plan.valid(self, chunk, tail, index as int + 1, next@),
                        {
                            unsafe {
                                self.publish_next(chunk, tail, index, item, state)
                            }
                        }
                    };
                    let start = verus_exec_expr! { Tracked(initial) };
                    let _done = unsafe {
                        drain.take_batch(count, start, publish)
                    };
                    ()",
                ),
            ],
            "queue reservation",
        ));
    }
    // The verified active window excludes a frozen tail and a renewed epoch. Keep the
    // executable branches pinned for callers outside that window too.
    if file == "queues/core/storage/mp_sample.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "mp_sample",
                    "
                let tail = { self.tail_word().mp_read_tail::<T, S>() };
                if tail & RESIZING != 0 { return { None }; }
                let epoch = { self.epoch_word().mp_read_epoch::<T, S>() };
                let chunk = { self.producer_cursor().mp_read_chunk() };
                Some((tail, epoch, chunk))",
                ),
                (
                    "mp_try_claim",
                    "
                let count = if SINGLE {
                    INCREMENT
                } else {
                    let room = mp_room(limit, tail);
                    if room <= 0 { return { None }; }
                    mp_min_count(wanted, room)
                };
                let claim = { self.tail_word().mp_claim_shared::<T, S, SINGLE>(tail, count) };
                match claim {
                    Ok(_) => Some((chunk, tail, count)),
                    Err(_) => None,
                }",
                ),
            ],
            "queue reservation",
        ));
    }
    let resize_epoch_access = match file {
        "queues/sp_access/native/resize.rs" => Some((
            "mp_install_epoch",
            "atomic.store(epoch, Ordering::Release, Tracked(view), Tracked(point))",
        )),
        "queues/sp_access/native/multi_producer.rs" => Some((
            "mp_observe",
            "atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
        )),
        _ => None,
    };
    if let Some((operation, access)) = resize_epoch_access
        && !one_word_effect(tokens, operation, access)
    {
        problems.push((
            1,
            format!("resize epoch visibility: {operation} must use the recorded atomic access"),
        ));
    }
    let implementations: &[(&str, &str)] = match file {
        "queues/chunk/trusted_drop.rs" => &[
            (
                "impl<T, S: SlotStorage<T>> Drop for Chunk<T, S> {",
                "fn drop(&mut self) { self.drop_slots(); } }",
            ),
            (
                "impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S> {",
                "fn drop(&mut self) {
                    self.ring.destroy(self.ring_mask);
                } }",
            ),
        ],
        "queues/core/trusted_drop.rs" => &[
            (
                "impl<T, S: SlotStorage<T>> Drop for Core<T, S> {",
                "fn drop(&mut self) {
                    Self::retire_arc_adoption(self);
                    unsafe { self.consumer.reclaim_remaining() };
                } }",
            ),
            (
                "impl Drop for BoundedHeadCommit<'_> {",
                "#[inline] fn drop(&mut self) { self.cell.sc_publish_head(self.head); } }",
            ),
            (
                "impl Drop for HeadCommit<'_> {",
                "#[inline] fn drop(&mut self) { self.cell.sc_publish_head(self.head); } }",
            ),
        ],
        "queues/plain_queue/std_glue.rs" => &[
            (
                "impl<T> Drop for PlainQueue<T> {",
                "fn drop(&mut self) { self.clear_items(true); } }",
            ),
            (
                "impl<T> Drop for ClearGuard<'_, T> {",
                "fn drop(&mut self) { if let Some(queue) = &mut self.queue { queue.clear_items(true); } } }",
            ),
        ],
        "sync/claim_cell.rs" => &[(
            "impl<T> Drop for ClaimGuard<'_, T> {",
            "#[inline]
            fn drop(&mut self) {
                let mut order = LocalOrder::begin();
                let view = self.use_view();
                guard::release_parts(
                    self.cell,
                    &mut self.token,
                    &mut self.occupancy,
                    view,
                    &mut order,
                );
            } }",
        )],
        "sync/mailbox.rs" => &[(
            "impl<T> Drop for Mailbox<T> {",
            "fn drop(&mut self) {
                let ready = self.head.prepare_drop();
                checked::destroy(&mut self.head, ready);
            } }",
        )],
        "sync/take_all/raw.rs" => &[(
            "impl<N: Linked> Drop for Access<'_, N> {",
            "#[inline(always)]
            fn drop(&mut self) {
                self.close();
            } }",
        )],
        "sync/waiters.rs" => &[(
            "impl Drop for WaiterGuard<'_> {",
            "fn drop(&mut self) {
                self.release_registration();
            } }",
        )],
        _ => &[],
    };
    problems.extend(
        implementations
            .iter()
            .filter(|(head, body)| !unconditional_module_item(tokens, head, body))
            .map(|(head, _)| {
                (
                    1,
                    format!("cleanup effects: {head} must clean up every item"),
                )
            }),
    );
    if file == "queues/chunk/trusted_drop.rs" {
        let dispatch = super::tokens::tokens(concat!(
            "#[path = \"access.rs\"] pub(super) mod access; ",
            "pub(super) use access::{Cell, Cursor};",
        ));
        if !tokens.get(..dispatch.len()).is_some_and(|prefix| {
            prefix
                .iter()
                .map(|token| &token.text)
                .eq(dispatch.iter().map(|token| &token.text))
        }) {
            problems.push((1, "chunk reuse must use checked native access".to_owned()));
        }
        for (name, expected) in [
            ("slice_iter_mut", "slice.iter_mut()"),
            ("slice_iter_mut_next", "iter.next()"),
        ] {
            let expected = super::tokens::tokens(expected);
            let matched = method_bounds(tokens, name, Some("no_unwind"))
                .and_then(|(_, open, end)| tokens.get(open + 1..end))
                .is_some_and(|body| {
                    executable_pool_tokens(body)
                        .eq(expected.iter().map(|token| token.text.as_str()))
                });
            if !matched {
                problems.push((
                    1,
                    format!(
                        "chunk slice iterator forwarding: {name} must execute the recorded operations"
                    ),
                ));
            }
        }
    }
    if file == "queues/chunk.rs" {
        let dispatch = super::tokens::tokens(
            "mod assembly;
             mod boxed_storage;
             pub(super) mod compact_allocation;
             pub(super) mod compact_payload;
             pub(super) mod empty_slots;
             pub(super) mod front_selection;
             mod link_clear;
             pub(super) mod raw_owner;
             mod retirement;
             mod reuse;
             mod ring;
             mod slot_link;
             pub(super) mod successor;
             pub(super) mod tagged_allocation;
             pub(super) mod tagged_payload;
             mod trusted_drop;",
        );
        if !tokens.get(..dispatch.len()).is_some_and(|prefix| {
            prefix
                .iter()
                .map(|token| &token.text)
                .eq(dispatch.iter().map(|token| &token.text))
        }) {
            problems.push((1, "chunk reuse must use checked native access".to_owned()));
        }

        let pool =
            unique_item_body(tokens, "impl<T, S: SlotStorage<T>> ChunkPool<T, S> {").unwrap_or(&[]);
        problems.extend(required_effects(
            pool,
            &[("len", "let count = { self.ring.len(self.max) }; count")],
            "chunk reuse dispatch",
        ));

        let slot_storage = unique_item_body(
            tokens,
            "pub trait SlotStorage<T>: sealed::Sealed + returned::Publisher<T> + SlotOps<T> + Sized {",
        )
        .unwrap_or(&[]);
        let expected_state = super::tokens::tokens(
            "proof_decl! { let tracked observed; }
             let state = {
                 proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Tracked(retained), Ghost(previous) => Tracked(observed) }
                 front_selection::observe(self)
             };
             proof_with! { |= Tracked(observed) }
             state",
        );
        if !method_body(slot_storage, "state").is_some_and(|body| {
            body.iter()
                .map(|token| token.text.as_str())
                .eq(expected_state.iter().map(|token| token.text.as_str()))
        }) {
            problems.push((
                1,
                "chunk LINK handoff: state must use the original slot observer".to_owned(),
            ));
        }
        problems.extend(required_effects(
            slot_storage,
            &[
                (
                    "new_empty",
                    "let (slot, _cell, _tag, _view, _stamp) = Self::initialize_slot(); slot",
                ),
                (
                    "publish",
                    "let _published = verus_exec_expr! { unsafe { self.publish_slot(value, Tracked(cell), Tracked(tag), Tracked(view), Ghost(empty_stamp)) } }; ()",
                ),
                (
                    "link",
                    "let _published = verus_exec_expr! { unsafe { self.link_slot::<Chunk<T, Self>>(Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant)) } }; ()",
                ),
                (
                    "peek",
                    "verus_exec_expr! { unsafe { self.peek_slot(Tracked(readable), Tracked(tag), Tracked(view)) } }",
                ),
                (
                    "take",
                    "let (value, _cell, _store, _before, _after) = verus_exec_expr! { unsafe { self.take_slot(Tracked(readable), Tracked(tag), Tracked(view)) } }; value",
                ),
                (
                    "clear_link",
                    "let _cleared = verus_exec_expr! { unsafe { self.clear_link_slot(Tracked(tag), Tracked(view)) } }; ()",
                ),
                (
                    "drop_if_full",
                    "let _dropped = verus_exec_expr! { unsafe { self.drop_slot_if_full(Tracked(tag), Tracked(readable), Tracked(view), Ghost(tip)) } }; ()",
                ),
            ],
            "slot storage dispatch",
        ));

        for head in [
            "impl<T> SlotStorage<T> for TaggedSlot<T> {",
            "impl<T: CompactPointer> SlotStorage<T> for PointerSlot<T> {",
        ] {
            if !one_pool_item(tokens, head, "}") {
                problems.push((
                    1,
                    format!("{head}: must inherit the checked SlotStorage defaults"),
                ));
            }
        }

        for (head, expected) in [
            (
                "impl<T> SlotOps<T> for TaggedSlot<T> {",
                "{ self.drop_payload_if_full(); } verus_exec_expr! { Tracked(dropped) }",
            ),
            (
                "impl<T: CompactPointer> SlotOps<T> for PointerSlot<T> {",
                "{ self.drop_payload_if_full(); } verus_exec_expr! { Tracked(dropped) }",
            ),
        ] {
            let implementation = unique_item_body(tokens, head).unwrap_or(&[]);
            problems.extend(required_effects(
                implementation,
                &[("drop_slot_if_full", expected)],
                head,
            ));
        }

        for (head, link, clear) in [
            (
                "impl<T> SlotOps<T> for TaggedSlot<T> {",
                "{ self.state.publish_link::<C>(); } verus_exec_expr! { (Tracked(published), Tracked(released)) }",
                "{ self.state.clear_link(); } verus_exec_expr! { Ghost(cleared) }",
            ),
            (
                "impl<T: CompactPointer> SlotOps<T> for PointerSlot<T> {",
                "let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
                 { self.ptr.publish_link::<C>(marker); }
                 verus_exec_expr! { (Tracked(published), Tracked(released)) }",
                "{ self.ptr.clear_link(); } verus_exec_expr! { Ghost(cleared) }",
            ),
        ] {
            let implementation = unique_item_body(tokens, head).unwrap_or(&[]);
            problems.extend(required_effects(
                implementation,
                &[("link_slot", link), ("clear_link_slot", clear)],
                "chunk LINK handoff",
            ));
        }
        let tagged_slot =
            unique_item_body(tokens, "impl<T> SlotOps<T> for TaggedSlot<T> {").unwrap_or(&[]);
        problems.extend(required_effects(
            tagged_slot,
            &[
                (
                    "initialize_slot",
                    "let slot = { Self::initialize_payload() };
                     verus_exec_expr! { (slot, Tracked(value), Tracked(tag), Tracked(view), Ghost(stamp)) }",
                ),
                (
                    "publish_slot",
                    "{ self.publish_payload(value); } verus_exec_expr! { Tracked(published) }",
                ),
                ("peek_slot", "self.peek_payload()"),
                (
                    "take_slot",
                    "let value = { self.take_payload() };
                     verus_exec_expr! { (value, Tracked(retired_cell), Ghost(store), Ghost(before_store), Ghost(after_store)) }",
                ),
            ],
            "tagged payload dispatch",
        ));
        let pointer_slot = unique_item_body(
            tokens,
            "impl<T: CompactPointer> SlotOps<T> for PointerSlot<T> {",
        )
        .unwrap_or(&[]);
        problems.extend(required_effects(
            pointer_slot,
            &[
                (
                    "initialize_slot",
                    "let slot = { Self::initialize_payload() };
                     verus_exec_expr! { (slot, Tracked(()), Tracked(point), Tracked(view), Ghost(stamp)) }",
                ),
                (
                    "publish_slot",
                    "{ self.publish_payload(value); } verus_exec_expr! { Tracked(published) }",
                ),
                ("peek_slot", "unsafe { self.peek_payload() }"),
                (
                    "take_slot",
                    "let value = { self.take_payload() };
                     verus_exec_expr! { (value, Tracked(retired_cell), Ghost(store), Ghost(loaded), Ghost(after_store)) }",
                ),
            ],
            "compact pointer dispatch",
        ));
    }
    if file == "queues/chunk/compact_payload.rs" {
        if !one_pool_item(
            tokens,
            "#[repr(transparent)] pub struct PointerSlot<T: CompactPointer> {",
            "pub(super) ptr: PointerTag, pub(super) marker: PhantomData<T>, }",
        ) {
            problems.push((
                1,
                "compact pointer storage must retain its single transparent tag".to_owned(),
            ));
        }
        problems.extend(compact_payload_effects(tokens));
    }
    if file == "queues/chunk/compact_payload/native.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "encode",
                    "let ghost original = value; let raw = value.into_raw();
                    let tracked seen = Tracked::<ViewSeen>::assume_new().get();
                    let tracked lease = CompactLease { raw, value: original, initialized: seen };
                    (raw, Tracked(lease), Tracked(seen))",
                ),
                (
                    "borrow",
                    "unsafe { &*core::ptr::from_ref(word).cast::<T>() }",
                ),
                ("recover", "unsafe { T::from_raw(raw) }"),
                (
                    "discard",
                    "run_quietly(|| drop(unsafe { T::from_raw(raw) })); Tracked::assume_new()",
                ),
            ],
            "compact pointer native boundary",
        ));
    }
    if file == "queues/chunk/assembly/retirement.rs"
        && !one_pool_item(
            tokens,
            "pub(in crate::queues::chunk) fn drop_slots(&mut self) {",
            "proof_decl! {
            let tracked (state, view) = self.terminal.borrow_mut().tracked_take();
        }
        let remaining: &mut [S] = &mut self.slots;
        let _dropped = verus_exec_expr! {
            S::drop_terminal_slice(remaining, sealed::key(), Tracked(state), Tracked(view))
        };
        proof_with! { |= _dropped }
        ()
    }",
        )
    {
        problems.push((
            1,
            "chunk slot scan: drop_slots must run the recorded synchronous scan".to_owned(),
        ));
    }
    if file == "queues/chunk/retirement/slots.rs" {
        for (header, dispatch) in [
            (
                "impl<T> SlotDrop for TaggedSlot<T> {",
                "{ drop_tagged_slice(slots); } verus_exec_expr! { Tracked(dropped) }",
            ),
            (
                "impl<T: CompactPointer> SlotDrop for PointerSlot<T> {",
                "{ drop_compact_slice(slots); } verus_exec_expr! { Tracked(dropped) }",
            ),
        ] {
            let expected = super::tokens::tokens(dispatch);
            if !unique_item_body(tokens, header)
                .and_then(|body| method_body(body, "drop_terminal_slice"))
                .is_some_and(|body| {
                    executable_pool_tokens(body)
                        .eq(expected.iter().map(|token| token.text.as_str()))
                })
            {
                problems.push((
                    1,
                    "chunk slot scan must dispatch to its original typed slot".to_owned(),
                ));
            }
        }
        for (head, slot_type, leaf) in [
            (
                "] fn drop_tagged_slice<T>(slots: &mut [TaggedSlot<T>]) {",
                "TaggedSlot",
                "drop_tagged_terminal",
            ),
            (
                "] fn drop_compact_slice<T: CompactPointer>(slots: &mut [PointerSlot<T>]) {",
                "PointerSlot",
                "drop_compact_terminal",
            ),
        ] {
            let expected_body = format!(
                "proof_decl! {{
        let ghost original = slots@;
        let ghost all = {slot_type}::<T>::items(state);
        let tracked mut acc = Map::<int, Dropped<T>>::tracked_empty();
        let tracked mut pending = state;
        let ghost mut index = 0int;
        assert(acc.dom().union({slot_type}::<T>::items(pending).dom()) =~= all.dom());
    }}
    let mut iter = slice_iter_mut(slots);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            0 <= index <= original.len() <= usize::MAX,
            IteratorSpec::remaining(&iter).len() == original.len() - index,
            forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                ==> *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[index + k],
            {slot_type}::<T>::suffix(original, pending, index, view@),
            acc.dom().disjoint({slot_type}::<T>::items(pending).dom()),
            acc.dom().union({slot_type}::<T>::items(pending).dom()) == all.dom(),
            forall |t: int| #[trigger] acc.contains_key(t) ==> acc[t].value() == all[t],
            forall |t: int| #[trigger] {slot_type}::<T>::items(pending).contains_key(t)
                ==> {slot_type}::<T>::items(pending)[t] == all[t],
        ensures
            index == original.len(),
        decreases original.len() - index
    ))]
    loop {{
        proof_decl! {{
            let ghost prior_rem = IteratorSpec::remaining(&iter);
        }}
        let Some(slot) = slice_iter_mut_next(&mut iter) else {{
            break;
        }};
        proof_decl! {{
            assert(0 <= index < original.len() <= usize::MAX);
            assert((index as usize) as int == index);
            assert(slot == prior_rem[0]);
            assert(*slot == original[(index as usize) as int]);
            let ghost before = pending;
            let tracked next_pending;
            let tracked item;
        }}
        {{
            proof_with! {{
                Ghost(original), Ghost(index as usize), Tracked(pending), Tracked(view)
                    => (Tracked(next_pending), Tracked(item))
            }}
            {leaf}(slot);
        }}
        proof! {{
            pending = next_pending;
            if let Some(ticket) = {slot_type}::<T>::slot_ticket(before, index) {{
                acc.tracked_insert(ticket, item.tracked_unwrap());
            }}
            assert(acc.dom().union({slot_type}::<T>::items(pending).dom()) =~= all.dom());
            assert forall |k: int| 0 <= k < IteratorSpec::remaining(&iter).len()
                implies *(#[trigger] IteratorSpec::remaining(&iter)[k]) == original[(index + 1) + k] by {{
                assert(IteratorSpec::remaining(&iter)[k] == prior_rem[k + 1]);
            }};
            index = index + 1;
        }}
    }}
    proof! {{
        {slot_type}::<T>::finish(original, pending, view@);
        assert(acc.dom() =~= all.dom());
    }}
    proof_with! {{ |= Tracked(acc) }}
    ()
}}"
            );
            if !one_pool_item(tokens, head, &expected_body) {
                problems.push((
                    1,
                    "chunk slot scan: typed slice drop must run the recorded synchronous scan"
                        .to_owned(),
                ));
            }
        }
        problems.extend(required_effects(
            tokens,
            &[
                ("drop_tagged_terminal", "slot.drop_payload_if_full(); ()"),
                ("drop_compact_terminal", "slot.drop_payload_if_full(); ()"),
            ],
            "chunk slot scan must invoke the native leaf",
        ));
    }
    if file == "queues/chunk/tagged_payload.rs" {
        if !one_pool_item(
            tokens,
            "pub(super) struct TaggedPayload<T> {",
            "cell: PCell<T>, auto_traits: PhantomData<*const ()>, }",
        ) || !one_pool_item(
            tokens,
            "unsafe impl<T: Send> Send for TaggedPayload<T> {",
            "}",
        ) {
            problems.push((
                1,
                "tagged payload storage: keep the non-Sync zero-sized marker and conditional Send"
                    .to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[
                ("put", "verus_exec_expr! { self.cell.put(Tracked(permission), value) }"),
                ("take", "verus_exec_expr! { self.cell.take(Tracked(permission)) }"),
                ("borrow", "verus_exec_expr! { self.cell.borrow(Tracked(permission)) }"),
                ("initialize_payload", "let state = { ByteTag::new(EMPTY) }; let payload = { TaggedPayload::empty() }; Self { state, value: payload, }"),
                ("publish_payload", "{ self.value.put(value); } let _seal = verus_exec_expr! { self.state.publish_tag(Tracked(tag), Tracked(view)) }; proof! {
                    broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
                    before.get_timestamp_monotonic(live.thread_view(), starting_view);
                    published_latest(before, *tag, live.thread_view(), view@, FULL, empty_stamp, release);
                    assert(tag.hist().get(release.timestamp) == Some((FULL, release.message_view)));
                } ()"),
                ("peek_payload", "self.value.borrow()"),
                ("take_payload", "let value = { self.value.take() }; { self.state.store(EMPTY, Ordering::Relaxed); }
                    proof! {
                        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
                        published_latest(before_tag, *tag, before_view, view@, EMPTY, full, clear);
                        record_retirement(before_tag, *tag, full, EMPTY, clear);
                    }
                    proof! {
                        broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
                        tag.get_timestamp_monotonic(view@, cleared);
                        assert(sees_latest(*tag, view@, clear.timestamp));
                    }
                    value"),
                ("drop_payload_if_full", "let state = { self.state.word_for_drop() };
                    if *state == FULL { *state = EMPTY; unsafe { self.value.drop_in_place() }; } ()"),
            ],
            "tagged payload storage",
        ));
    }
    if file == "queues/chunk/tagged_payload/drop.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "drop_in_place",
                "let value = verus_exec_expr! {
                self.cell.borrow_mut(Tracked(&mut permission))
            }; run_quietly(|| unsafe { core::ptr::drop_in_place(value) }); ()",
            )],
            "tagged payload cleanup",
        ));
    }
    if file == "queues/chunk/assembly.rs" && !unconditional_private_module(tokens, "mod recycling;")
    {
        problems.push((
            1,
            "chunk reuse must use its audited return module".to_owned(),
        ));
    }
    if file == "queues/chunk/assembly/recycling.rs" {
        let implementation = unique_item_body(
            tokens,
            "#[verus_verify] impl<T, S: SlotStorage<T>> ChunkPool<T, S> {",
        )
        .unwrap_or(&[]);
        let mut declarations = implementation
            .windows(3)
            .filter(|site| site[1].text == "fn" && site[2].text == "return_retired");
        if declarations
            .next()
            .is_none_or(|site| site[0].text != "unsafe")
            || declarations.next().is_some()
        {
            problems.push((1, "chunk reuse: return_retired must be unsafe".to_owned()));
        }
        problems.extend(required_effects(
            implementation,
            &[
                ("push", "{ self.ring.push(self.max, self.ring_mask, chunk); } ()"),
                ("pop", "let chunk = { self.ring.pop(self.max, self.ring_mask) }; chunk"),
                ("return_retired",
                 "let mut chunk = verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(*view)) } };
                  { chunk.install_vacancy(); } { self.push(chunk); } ()"),
            ],
            "chunk reuse return",
        ));
    }
    if file == "queues/chunk/link_clear.rs" {
        for (implementation, adapter, head, leaf) in [
            (
                "#[verus_verify] impl<T> LinkClearance for TaggedSlot<T> {",
                "{ self.state.clear_link(); } verus_exec_expr! { Ghost(write) }",
                "#[verus_verify] impl ByteTag {",
                "{ self.store(EMPTY, Ordering::Relaxed); }",
            ),
            (
                "#[verus_verify] impl<T: CompactPointer> LinkClearance for PointerSlot<T> {",
                "{ self.ptr.clear_link(); } verus_exec_expr! { Ghost(write) }",
                "#[verus_verify] impl PointerTag {",
                "{ self.store(ptr::null_mut(), Ordering::Relaxed); }",
            ),
        ] {
            problems.extend(required_effects(
                unique_item_body(tokens, implementation).unwrap_or(&[]),
                &[("clear_followed_link", adapter)],
                "typed chunk LINK clearance",
            ));
            problems.extend(required_effects(
                unique_item_body(tokens, head).unwrap_or(&[]),
                &[("clear_link", leaf)],
                "native chunk LINK clearance",
            ));
        }
    }
    if file == "queues/core/assembly.rs"
        && !unconditional_private_module(tokens, "mod growing_handoff;")
    {
        problems.push((
            1,
            "queue core must use its audited growing handoff module".to_owned(),
        ));
    }
    if file == "queues/core/assembly.rs"
        && !unconditional_private_module(tokens, "mod slot_selection;")
    {
        problems.push((
            1,
            "queue core must use its checked original slot-selection module".to_owned(),
        ));
    }
    if file == "queues/core/assembly/slot_selection.rs" {
        if unique_item_start(
            tokens,
            &super::tokens::tokens(
                "pub(in crate::queues::core) unsafe fn sc_slot_select(&self, head: i64,) -> Option<(*mut Chunk<T, S>, usize)> {",
            ),
        )
        .is_none()
        {
            problems.push((
                1,
                "queue consumer selection must remain synchronous and queue-local".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[(
                "borrow_unified_slot",
                "let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease), Tracked(view)) } };
                 unsafe { chunk.slot_by_index(idx) }",
            )],
            "chunk successor dispatch",
        ));
        problems.extend(required_effects(
            unique_item_body(
                tokens,
                "#[verus_verify] impl<T, S: SlotStorage<T>> UnifiedSlotStep<T, S> for Core<T, S> {",
            )
            .unwrap_or(&[]),
            &[(
                "sc_slot_select_step",
                "let chunk_ptr = { unsafe { padded_get(&core.consumer).read_chunk() } };
                 let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view)) } };
                 let slot = unsafe { chunk.slot_by_index(idx) };
                 let (state, _obs) = verus_exec_expr! { unsafe {
                     slot.observe_unified::<Chunk<T, S>>(
                         Ghost(mode),
                         Tracked(spsc_inv),
                         Tracked(mp_inv),
                         Tracked(bmp_inv),
                         Tracked(spsc_shared_opt),
                         Tracked(spsc_reg_opt),
                         Tracked(bmp_access_opt),
                         Tracked(&mut *reader),
                         Tracked(&mut rmeta_opt),
                         Tracked(inst_opt),
                         Tracked(spsc_held_in),
                         Tracked(&mut mp_cursor_opt),
                         Ghost(mp_share_ghost),
                         Tracked(mp_held_in),
                         Tracked(&mut *view),
                         Ghost(iter_slots),
                         Ghost(for_peek),
                     )
                 } };
                 match state {
                     FULL => { Some(Some(chunk_ptr)) }
                     LINK => {
                         unsafe { core.sc_advance_chunk_unified(chunk_ptr, head); }
                         None
                     }
                     _ => { Some(None) }
                 }",
            )],
            "chunk successor dispatch",
        ));
        problems.extend(required_effects(
            unique_item_body(tokens, "#[verus_verify] impl<T, S: SlotStorage<T>> ObserveHeadSlot<T, S> for Core<T, S> {")
                .unwrap_or(&[]),
            &[(
                "observe_head_slot",
                "let chunk_ptr = unsafe { padded_get(&core.consumer).read_chunk() };
                let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(lease), Tracked(&*view)) } };
                let slot = unsafe { core.slot_at(chunk, head) };
                let state = { front_selection::observe(slot) };
                verus_exec_expr! { (chunk_ptr, slot, state, Tracked(receipt)) }",
            )],
            "chunk successor dispatch",
        ));
    }
    if file == "queues/chunk/front_selection.rs" {
        for (implementation, effect) in [
            (
                "#[verus_verify] impl<T> FrontSelection for TaggedSlot<T> {",
                "let raw = { slot.state.claim_bounded::<TaggedReadParts<T>, TaggedVacancy<T>>() };
                verus_exec_expr! { (raw, Tracked((owned, Ghost(read), claim))) }",
            ),
            (
                "#[verus_verify] impl<T: CompactPointer> FrontSelection for PointerSlot<T> {",
                "let raw = { slot.ptr.claim_bounded::<CompactReadParts<T>, ()>() };
                let state = compact_slot_state(raw.addr());
                verus_exec_expr! { (state, Tracked((owned, Ghost(read), claim))) }",
            ),
        ] {
            problems.extend(required_effects(
                unique_item_body(tokens, implementation).unwrap_or(&[]),
                &[("select_front", effect)],
                "checked slot state",
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[(
                "observe",
                "let (state, _observation) = verus_exec_expr! {
                    S::select_front(slot, SelectionKey(()), Tracked(shared), Tracked(reader), Tracked(view),
                        Tracked(retained), Ghost(previous))
                }; state",
            )],
            "shared queue slot observation",
        ));
    }
    if file == "queues/chunk/slot_link/bounded_consumer.rs" {
        let load = super::tokens::tokens(
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
        );
        let tagged = super::tokens::tokens(
            "let (raw, (_, Ghost(read))) = self.observe_link::<()>(Tracked(point), Tracked(view), Tracked(None)); observed = raw;",
        );
        let claims = tokens
            .windows(2)
            .enumerate()
            .filter_map(|(start, pair)| {
                (pair[0].text == "fn" && pair[1].text == "claim_bounded").then_some(start)
            })
            .collect::<Vec<_>>();
        if claims.len() != 2
            || claims.into_iter().zip([tagged, load]).any(|(start, load)| {
                let Some(open) = (start + 2..tokens.len()).find(|&at| tokens[at].text == "{")
                else {
                    return true;
                };
                let body = &tokens[open + 1..close_of(tokens, open)];
                let calls = body
                    .windows(2)
                    .filter(|pair| {
                        (matches!(
                            pair[0].text.as_str(),
                            "load"
                                | "load_with"
                                | "store"
                                | "store_with"
                                | "swap"
                                | "swap_with"
                                | "compare_exchange"
                                | "compare_exchange_weak"
                                | "compare_and_swap"
                                | "fence"
                                | "compiler_fence"
                                | "load_acquire"
                                | "load_relaxed"
                                | "store_release"
                                | "store_relaxed"
                        ) || pair[0].text.starts_with("fetch_"))
                            && pair[1].text == "("
                            || pair[0].text == "observe_link"
                    })
                    .count();
                calls != 1
                    || !body.windows(load.len()).any(|site| {
                        site.iter()
                            .map(|token| &token.text)
                            .eq(load.iter().map(|token| &token.text))
                    })
            })
        {
            problems.push((
                1,
                "bounded slot state must read its selected word once with Acquire".to_owned(),
            ));
        }
    }
    if file == "queues/core/assembly/growing_handoff.rs" {
        let implementation = unique_item_body(
            tokens,
            "#[verus_verify] impl<T, S: SlotStorage<T>> Core<T, S> {",
        )
        .unwrap_or(&[]);
        let mut declarations = implementation
            .windows(3)
            .filter(|site| site[1].text == "fn" && site[2].text == "sc_advance_chunk");
        if declarations
            .next()
            .is_none_or(|site| site[0].text != "unsafe")
            || declarations.next().is_some()
        {
            problems.push((
                1,
                "chunk successor dispatch: sc_advance_chunk must be unsafe".to_owned(),
            ));
        }
        problems.extend(required_effects(
            implementation,
            &[
                (
                    "sc_advance_chunk",
                    "let next = {
                        let chunk = verus_exec_expr! {
                            unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) }
                        };
                        let next = { chunk.successor().follow() };
                        let slot = unsafe { self.slot_at(chunk, head) };
                        let _clear = verus_exec_expr! { unsafe {
                            slot.clear_followed_link(Tracked(tag), Tracked(view), Ghost(followed.link_receipt()))
                        } };
                        { chunk.successor().clear(); }
                        next
                     };
                     unsafe { padded_get(&self.consumer).advance_chunk_boundary(next, head); }
                     unsafe { padded_get(&self.consumer).publish_successor_entry(next); }
                     unsafe { padded_get(&self.shared).pool.return_retired(chunk_ptr); }
                     ()",
                ),
                (
                    "sc_advance_chunk_spsc",
                    "let next = {
                        let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
                        let next = { chunk.successor().follow_share() };
                        let slot = unsafe { self.slot_at(chunk, head) };
                        let _clear = verus_exec_expr! { unsafe {
                            slot.clear_followed_link(Tracked(&mut tag), Tracked(&mut *view), Ghost(followed.link_receipt()))
                        } };
                        { chunk.successor().clear(); }
                        next
                     };
                     unsafe { padded_get(&self.consumer).write_chunk(next); }
                     unsafe { self.head_word().sc_commit_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>(head); }
                     let next_chunk = verus_exec_expr! { unsafe { borrow_raw(next, Tracked(next_share.borrow()), Tracked(&*view)) } };
                     { next_chunk.entry_marker().publish_in_spsc::<S::Record, S::Vacancy, S::MarkerWord>(); }
                     unsafe { padded_get(&self.shared).pool.return_retired(chunk_ptr); }
                     ()",
                ),
                (
                    "sc_advance_chunk_unified",
                    "let next = {
                        let chunk = verus_exec_expr! { unsafe { borrow_raw(chunk_ptr, Tracked(&predecessor), Tracked(&*view)) } };
                        let next = {
                            let next = { chunk.successor().follow_unified() };
                            next
                        };
                        let slot = unsafe { self.slot_at(chunk, head) };
                        let _clear = verus_exec_expr! { unsafe {
                            slot.clear_followed_link(Tracked(&mut tag), Tracked(&mut *view), Ghost(link_load))
                        } };
                        { chunk.successor().clear_unified(); }
                        next
                     };
                     unsafe { padded_get(&self.consumer).write_chunk(next); }
                     unsafe { self.head_word().sc_commit_head_unified::<T, S>(head); }
                     let next_chunk = verus_exec_expr! { unsafe { borrow_raw(next, Tracked(next_lease_ref), Tracked(&*view)) } };
                     { next_chunk.entry_marker().publish_unified::<S::Record, S::Vacancy, S::MarkerWord>(); }
                     unsafe { padded_get(&self.shared).pool.return_retired(chunk_ptr); }
                     ()",
                ),
            ],
            "chunk successor dispatch",
        ));
    }
    if file == "queues/core/storage/boundary.rs" {
        let implementation = unique_item_body(
            tokens,
            "#[verus_verify] impl<T, S: SlotStorage<T>> ConsumerState<Chunk<T, S>> {",
        )
        .unwrap_or(&[]);
        for name in ["advance_chunk_boundary", "publish_successor_entry"] {
            let mut declarations = implementation
                .windows(3)
                .filter(|site| site[1].text == "fn" && site[2].text == name);
            if declarations
                .next()
                .is_none_or(|site| site[0].text != "unsafe")
                || declarations.next().is_some()
            {
                problems.push((1, format!("consumer boundary: {name} must be unsafe")));
            }
        }
        problems.extend(required_effects(
            implementation,
            &[
                (
                    "advance_chunk_boundary",
                    "unsafe { self.write_chunk(next); } { self.head.publish_boundary(head); } ()",
                ),
                (
                    "publish_successor_entry",
                    "let chunk = verus_exec_expr! { unsafe { borrow_raw(next, Tracked(lease), Tracked(&*view)) } };
                     { chunk.entry_marker().publish(); } ()",
                ),
            ],
            "consumer boundary",
        ));
    }
    if file == "queues/core/storage.rs" {
        if !unconditional_private_module(tokens, "mod boundary;") {
            problems.push((
                1,
                "consumer boundary must use its audited source module".to_owned(),
            ));
        }
        let consumer =
            unique_item_body(tokens, "#[verus_verify] impl<C> ConsumerState<C> {").unwrap_or(&[]);
        let producer =
            unique_item_body(tokens, "#[verus_verify] impl<C> ProducerState<C> {").unwrap_or(&[]);
        problems.extend(required_effects(
            consumer,
            &[
                (
                    "new",
                    "let (head_chunk, _pointer) = PCell::new(first); Self { head, head_chunk }",
                ),
                (
                    "read_chunk",
                    "verus_exec_expr! { self.head_chunk.read(Tracked(permission)) }",
                ),
                (
                    "write_chunk",
                    "verus_exec_expr! { self.head_chunk.write(Tracked(permission), pointer) }",
                ),
            ],
            "consumer cursor",
        ));
        problems.extend(required_effects(
            producer,
            &[
                ("new", "let (tail_chunk, _points, _view, _stamp) = PAtomicWeakPtr::new(first);
                    let (waiting_for_entry, _waiting) = PCell::new(false);
                    Self { epoch, tail_chunk, waiting_for_entry, }"),
                ("read_chunk", "let (pointer, _read) = verus_exec_expr! {
                    self.tail_chunk.load(Ordering::Relaxed, Tracked(view), Tracked(points))
                }; pointer"),
                ("write_chunk", "let _write = verus_exec_expr! {
                    self.tail_chunk.store(pointer, Ordering::Relaxed, Tracked(view), Tracked(points))
                }; ()"),
                (
                    "advance_linked_chunk",
                    "{ self.write_chunk(next); }
                     let epoch = { self.epoch.grant_window(tail, config.window()) };
                     epoch",
                ),
                ("waiting", "verus_exec_expr! { self.waiting_for_entry.borrow_mut(Tracked(permission)) }"),
            ],
            "producer cursor",
        ));
    }
    if file == "queues/core/storage/entry.rs" {
        let mut declarations = tokens
            .windows(3)
            .filter(|site| site[1].text == "fn" && site[2].text == "observe_tail_entry");
        if declarations
            .next()
            .is_none_or(|site| site[0].text != "unsafe")
            || declarations.next().is_some()
        {
            problems.push((
                1,
                "producer entry: observe_tail_entry must be unsafe".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[(
                "observe_tail_entry",
                "let pointer = { self.read_chunk() };
                 let chunk = verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(&*view)) } };
                 { chunk.entry_marker().observe(waiting); } ()",
            )],
            "producer entry",
        ));
    }
    if file == "queues/core/assembly.rs"
        && !unconditional_private_module(tokens, "pub(super) mod growth;")
    {
        problems.push((
            1,
            "queue core must mount its audited growth check".to_owned(),
        ));
    }
    if file == "queues/core/assembly.rs" {
        for mount in [
            "mod chunk_allocation;",
            "pub(in crate::queues) mod mp_reserve;",
            "mod mp_resize;",
            "pub(in crate::queues) mod chunk_link;",
            "pub(in crate::queues) mod single_producer;",
        ] {
            if !unconditional_private_module(tokens, mount) {
                problems.push((
                    1,
                    format!("chunk successor dispatch: expected unconditional {mount}"),
                ));
            }
        }
    }
    if file == "queues/chunk/assembly.rs" {
        let fresh =
            super::tokens::tokens("#[inline(never)] pub(in crate::queues) fn with_consumer_entry(");
        if unique_item_start(tokens, &fresh).is_none() {
            problems.push((
                1,
                "fresh chunk assembly: keep allocation out of the inline budget".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[(
                "with_consumer_entry",
                "let slots = { super::empty_slots::boxed_empty::<S>(len) };
                let chunk = { Self::assemble(slots, entered) }; chunk",
            )],
            "fresh chunk assembly",
        ));
    }
    if file == "queues/chunk/slot_link.rs" {
        for (head, marker, call) in [
            (
                "#[verus_verify] impl<T> LinkPublisher for TaggedSlot<T> {",
                "",
                "native::publish_byte_link::<C>(&self.state.atomic,",
            ),
            (
                "#[verus_verify] impl<T: CompactPointer> LinkPublisher for PointerSlot<T> {",
                "let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);",
                "native::publish_pointer_link::<C>(&self.ptr.atomic, marker,",
            ),
        ] {
            let body = format!("{marker} verus_exec_expr! {{{{
                open_atomic_invariant!(shared.inner() => state => {{
                    let tracked (owners, mut point) = take_vacant(shared.constant(), state, writer);
                    let (Tracked(publication), Tracked(producer)) = {call} Tracked(&mut point), Tracked(view),
                        Tracked(staged), Ghost(*successor), Ghost(vacant), );
                    proof {{
                        made = publication;
                        written = point;
                        freed = producer;
                        state = deposit(shared.constant(), owners, writer, point, publication, claim);
                    }}
                }});
                (Ghost(made), Ghost(written), Tracked(freed))
            }}}}");
            problems.extend(required_effects(
                unique_item_body(tokens, head).unwrap_or(&[]),
                &[("publish_linked", &body)],
                "chunk LINK publication",
            ));
        }
    }
    if file == "queues/sp_access/native/steps.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "mp_install_won",
                    "{ self.mp_install_epoch(ticket, window); } ()",
                ),
                (
                    "mp_finish_won",
                    "let previous = { self.mp_finish_resize() }; previous",
                ),
            ],
            "chunk successor dispatch",
        ));
    }
    for (source, name, body) in [
        (
            "queues/core/assembly/mp_resize.rs",
            "mp_resize",
            "let core = self.core();
             let next = { self.allocate_chunk::<true>() };
             { padded_get(&core.producer).mp_write_chunk(next); }
             { core.epoch_word().mp_install_shared::<T, S>(tail, padded_get(&core.config).window()); }
             {
                 let prev_chunk = verus_exec_expr! { unsafe {
                     borrow_raw(prev, Tracked(prior_lease), Tracked(&*view))
                 } };
                 prev_chunk.successor().stage(next);
             }
             let _link_out = verus_exec_expr! { unsafe {
                 let tracked obj = shared.objective();
                 S::publish_mp_link(core, prev, tail, Tracked(obj), Tracked(request), Tracked(&mut *view))
             } };
             let _previous = { core.tail_word().mp_finish_shared::<T, S>() };
             next",
        ),
        (
            "queues/core/assembly/chunk_allocation.rs",
            "allocate_chunk",
            r#"let core = self.core();
               let popped = { padded_get(&core.shared).pool.pop() };
               #[allow(clippy::unnecessary_unwrap,
                  reason = "moving the payload out with `if let` leaves a resolved-value assumption in the proof log"
               )]
               let chunk = if popped.is_some() {
                   let mut chunk = popped.unwrap();
                   { chunk.recover_vacancy(); }
                   if !CONSUMER_ENTERED {
                       { chunk.entry_marker().reset(); }
                   }
                   chunk
               } else {
                   padded_get(&core.shared).chunks_allocated.fetch_add(1, Ordering::Relaxed);
                   let fresh = { Chunk::with_consumer_entry(core.ring_config().len(), CONSUMER_ENTERED) };
                   fresh
               };
               let owner = { DetachedChunk::from_box(chunk) };
               let pointer = { owner.into_raw_parts() };
               pointer"#,
        ),
        (
            "queues/core/assembly/chunk_link.rs",
            "link",
            r#"let chunk = verus_exec_expr! { unsafe { borrow_raw(prev, Tracked(prior), Tracked(&*view)) } };
               { chunk.successor().stage(next); }
               let slot_word = unsafe { self.core().slot_at(chunk, position) };
               #[allow(unused_variables, reason = "the receipts are read only by the proof")]
               let (published, written, _freed) = verus_exec_expr! { unsafe {
                   slot_word.publish_linked::<Chunk<T, S>>(
                       Tracked(shared), Tracked(writer), Tracked(claim), Tracked(&mut *view), Tracked(staged_link), Tracked(&*successor), Ghost(vacant),
                   )
               } };
               ()"#,
        ),
    ] {
        if file == source {
            let head = "#[verus_verify] impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {";
            let growing = unique_item_body(tokens, head).unwrap_or(&[]);
            let signature = if name == "mp_resize" {
                "pub(in crate::queues::core) unsafe fn mp_resize("
            } else if name == "link" {
                "pub(in crate::queues::core) unsafe fn link("
            } else {
                "pub(in crate::queues::core) fn allocate_chunk<const CONSUMER_ENTERED: bool>("
            };
            if unconditional_item_start(tokens, &super::tokens::tokens(head)).is_none()
                || unique_item_start(growing, &super::tokens::tokens(signature)).is_none()
                || unique_item_start(tokens, &super::tokens::tokens(&format!("fn {name}")))
                    .is_none()
            {
                problems.push((
                    1,
                    format!("bounded offer dispatch: {name} requires the growth receiver"),
                ));
            }
            if !growing.is_empty() {
                problems.extend(required_effects(
                    growing,
                    &[(name, body)],
                    "chunk successor dispatch",
                ));
            }
        }
    }
    if file == "queues/core/assembly/growth.rs"
        && unique_item_start(
            tokens,
            &super::tokens::tokens("struct Growing<'a, T, S: SlotStorage<T>>(&'a Core<T, S>);"),
        )
        .is_none()
    {
        problems.push((
            1,
            "bounded offer dispatch: the growth receiver must keep its core private".to_owned(),
        ));
    }
    if file == "queues/queue.rs" && !unconditional_private_module(tokens, "mod spsc;") {
        problems.push((1, "queue must mount its audited spsc module".to_owned()));
    }
    if file == "queues/core/assembly/single_producer.rs" {
        let head = "#[verus_verify] impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {";
        let growing = unique_item_body(tokens, head).unwrap_or(&[]);
        if unconditional_item_start(tokens, &super::tokens::tokens(head)).is_none()
            || unique_item_start(growing, &super::tokens::tokens("unsafe fn sp_grow(")).is_none()
            || unique_item_start(tokens, &super::tokens::tokens("fn sp_grow")).is_none()
        {
            problems.push((
                1,
                "bounded offer dispatch: sp_grow requires the growth receiver".to_owned(),
            ));
        }
    }
    if file == "queues/queue/role_types.rs" {
        if !unconditional_private_module(tokens, "mod multi_producer;") {
            problems.push((
                1,
                "bounded offer dispatch: role_types must mount its audited multi_producer module"
                    .to_owned(),
            ));
        }
        if !unconditional_private_module(tokens, "mod single_producer;") {
            problems.push((
                1,
                "bounded offer dispatch: role_types must mount its audited single_producer module"
                    .to_owned(),
            ));
        }
    }
    if file == "queues/queue/role_types/multi_producer.rs" {
        let owner = "#[verus_verify] impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {";
        let producer = unique_item_body(tokens, owner).unwrap_or(&[]);
        if unconditional_item_start(tokens, &super::tokens::tokens(owner)).is_none()
            || unique_item_start(producer, &super::tokens::tokens("pub fn offer(")).is_none()
        {
            problems.push((
                1,
                "bounded offer dispatch: expected an unconditional producer method".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[(
                "offer",
                "let result = unsafe { self.core.mp_offer(item) }; result",
            )],
            "bounded offer dispatch",
        ));
    }
    if file == "queues/core/assembly/mp_reserve.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "mp_offer",
                "let reserved = unsafe { self.mp_reserve::<true>(INCREMENT) };
                 match reserved {
                    Reservation::Reserved { chunk, tail, .. } => {
                        let result = unsafe { self.mp_publish_offer(chunk, tail, item) };
                        result
                    }
                    Reservation::Full => { Err(item) }
                 }",
            )],
            "chunk successor dispatch",
        ));
    }
    if file == "queues/queue/role_types/single_producer.rs" {
        let owner = "#[verus_verify] impl<T, S: SlotStorage<T>> Producer<T, Single, S> {";
        let producer = unique_item_body(tokens, owner).unwrap_or(&[]);
        if unconditional_item_start(tokens, &super::tokens::tokens(owner)).is_none()
            || unique_item_start(producer, &super::tokens::tokens("pub fn offer(")).is_none()
            || unique_item_start(producer, &super::tokens::tokens("pub fn fill(")).is_none()
        {
            problems.push((
                1,
                "bounded offer dispatch: expected an unconditional producer method".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "offer",
                    "let result = unsafe { self.core.sp_offer(item) }; result",
                ),
                (
                    "fill",
                    "let taken = unsafe { self.core.sp_fill(items) }; taken",
                ),
            ],
            "bounded offer dispatch",
        ));
    }
    if file == "queues/queue/spsc.rs" {
        for name in ["offer", "fill"] {
            if tokens
                .windows(2)
                .any(|pair| pair[0].text == "fn" && pair[1].text == name)
            {
                problems.push((
                    1,
                    format!(
                        "bounded offer dispatch: duplicate {name} outside the checked single_producer module"
                    ),
                ));
            }
        }
    }
    if file == "queues/queue/mpmc.rs" {
        for name in ["offer", "fill"] {
            if tokens
                .windows(2)
                .any(|pair| pair[0].text == "fn" && pair[1].text == name)
            {
                problems.push((
                    1,
                    format!(
                        "bounded offer dispatch: duplicate {name} outside the checked multi_producer module"
                    ),
                ));
            }
        }
    }
    if file == "queues/core.rs" {
        if !unconditional_private_module(tokens, "pub(super) mod assembly;") {
            problems.push((
                1,
                "queue core must use its audited assembly module".to_owned(),
            ));
        }
        if !unconditional_private_module(tokens, "mod storage;") {
            problems.push((
                1,
                "queue core must use its audited storage module".to_owned(),
            ));
        }
        for name in [
            "allocate_chunk",
            "link",
            "mp_resize",
            "mp_offer",
            "mp_fill",
            "mp_reserve",
            "sp_offer",
            "sp_fill",
            "sp_make_room",
            "sp_refresh_credit",
            "sp_grow",
        ] {
            if tokens
                .windows(2)
                .any(|pair| pair[0].text == "fn" && pair[1].text == name)
            {
                problems.push((
                    1,
                    format!(
                        "bounded offer dispatch: duplicate {name} outside the checked growth module"
                    ),
                ));
            }
        }
    }
    if file == "queues/core/storage/reclamation.rs" {
        let native = native_queue_ring_tokens(path, tokens);
        problems.extend(required_effects(
            &native,
            &[(
                "reclaim_remaining",
                "let mut chunk = unsafe { self.read_chunk() };
                 while chunk.addr() != 0 {
                     let (mut recovered, next) = unsafe { reclaim_chunk(chunk) };
                     verus_exec_expr! { recovered.install_terminal(Tracked(terminal), Tracked(synchronized)) };
                     chunk = next;
                 }
                 ()",
            )],
            "queue allocation traversal",
        ));
    }
    if file == "queues/chunk/raw_owner.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "reclaim_chunk",
                "let boxed = verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(*view)) } };
                 let successor = { boxed.successor().load(Ordering::Relaxed) };
                 (boxed, successor)",
            )],
            "queue final allocation recovery",
        ));
    }
    if file == "queues/queue/role_types/handle_assembly.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "from_core",
                "let queue = Self { core: Arc::new(core), roles: PhantomData,
                    checkout: verus_exec_expr! { Tracked(Some(access)) }, };
                 proof! { queue.bind_arc(); }
                 let _published = verus_exec_expr! { Core::register_arc(&queue.core, Tracked(pending)) };
                 queue",
            )],
            "queue owning Arc construction",
        ));
    }
    if file == "queues/core/assembly/arc_adoption.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "register_arc",
                "let tracked published;
                 open_atomic_invariant!(_owner.adoption.borrow().tracked_borrow().invariant.inner() => phase => {
                     proof {
                         let tracked Unpublished { permit: mut adopted } = pending;
                         phase.0.agree(&adopted);
                         assert(phase.1.is_none());
                         phase.0.update(&mut adopted, true);
                         phase.1 = Some(adopted);
                         published = Published::mint(&phase.0, &phase.1, _owner.head_chunk_id());
                     }
                 });
                 Tracked(published)",
            )],
            "queue owning Arc adoption",
        ));
    }
    if file == "queues/core.rs" {
        if !unconditional_private_module(tokens, "pub(super) mod trusted_drop;") {
            problems.push((
                1,
                "queue core must mount its audited trusted_drop module".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "try_acquire_consumer_lock_at",
                    "let acquired = { consumer_claim::try_acquire_claim_at(self.mc_lock_ref()) }; acquired",
                ),
                (
                    "consumer_lock_guard",
                    "consumer_claim::guard_acquired_claim(self.mc_lock_ref())",
                ),
                (
                    "try_lock_consumers",
                    "let guard = { consumer_claim::try_lock_claim(self.mc_lock_ref()) }; guard",
                ),
                (
                    "with_consumer_lock",
                    r#"let guard = { self.try_lock_consumers() };
                     #[allow(
                         clippy::unnecessary_unwrap,
                         reason = "moving the guard out with `if let` leaves a resolved-value assumption in the proof log"
                     )]
                     let result = if guard.is_some() {
                         let lock = guard.unwrap();
                         let value = use_lock();
                         let _released = consumer_lock::finish_consumer_lock(lock);
                         value
                     } else {
                         unavailable
                     };
                     result"#,
                ),
            ],
            "queue consumer lock scope",
        ));
    }
    if file == "queues/core/trusted_drop.rs"
        && !unconditional_module_item(
            tokens,
            "impl Drop for ConsumerLock<'_> {",
            "#[inline] fn drop(&mut self) { self.release(); } }",
        )
    {
        problems.push((
            1,
            "queue consumer lock scope: Drop must release the held lock".to_owned(),
        ));
    }
    if file == "queues/queue.rs" && !unconditional_private_module(tokens, "mod mpmc;") {
        problems.push((
            1,
            "queue consumer lock scope: queue must mount its audited mpmc module".to_owned(),
        ));
    }
    if file == "queues/queue/mpmc.rs" {
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "poll",
                    "let acquired = { self.core.try_acquire_consumer_lock_at() };
                     let item = if acquired {
                         let lock = self.core.consumer_lock_guard();
                         let item = unsafe { self.core.sc_poll() };
                         { consumer_lock::finish_consumer_lock_with_right(lock); }
                         item
                     } else {
                         None
                     };
                     item",
                ),
                (
                    "peek_with_inner",
                    "let acquired = { self.core.try_acquire_consumer_lock_at() };
                     let outcome = if acquired {
                         let lock = self.core.consumer_lock_guard();
                         let outcome = unsafe { self.core.sc_peek_with(look) };
                         { consumer_lock::finish_consumer_lock_with_right(lock); }
                         outcome
                     } else {
                         Err(look)
                     };
                     outcome",
                ),
                (
                    "peek_with",
                    "let outcome = { self.peek_with_inner(look) };
                     let result = outcome.ok();
                     result",
                ),
                (
                    "drain",
                    "let never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
                     let total = { self.drain_while(consume, never_stop, limit) };
                     total",
                ),
                (
                    "drain_all",
                    "let total = { self.drain(consume, u64::MAX) };
                     total",
                ),
            ],
            "queue consumer lock scope",
        ));
        problems.extend(required_effects(
            unique_item_body(
                tokens,
                "#[verus_verify] impl<T, S: SlotStorage<T>> McDrainBatch<T, S> for Consumer<T, Multi, S> {",
            )
            .unwrap_or(&[]),
            &[(
                "drain_while_batch",
                r#"let acquired = { consumer.core.try_acquire_consumer_lock_at() };
                 if !acquired {
                     if has_next_partition {
                         #[allow(clippy::disallowed_methods, reason = "Space out contended partition claims")]
                         std::hint::spin_loop();
                     }
                     return (
                         false,
                         verus_exec_expr! { Ghost(Seq::empty()) },
                         verus_exec_expr! { Ghost(None) },
                     );
                 }
                 let lock = consumer.core.consumer_lock_guard();
                 let batch = (limit - *total).min(consumer.core.max_consume_batch());
                 let drained = unsafe { consumer.core.sc_drain(&(), consume, stop, batch) };
                 *total += drained;
                 let done = drained >= batch;
                 { consumer_lock::finish_consumer_lock_with_right(lock); }
                 (
                     done,
                     verus_exec_expr! { Ghost(batch_items) },
                     verus_exec_expr! { Ghost(batch_stopped) },
                 )"#,
            )],
            "queue consumer lock scope",
        ));
    }
    let owner_route = match file {
        "queues/core.rs" => Some(("set_max_consume_batch", "self.set_batch_config(batch);")),
        "queues/core/trusted_drop.rs" => Some((
            "set_unique_core_max_consume_batch",
            "Arc::get_mut(core)
                 .expect()
                 .set_max_consume_batch(batch);",
        )),
        "queues/queue/mpmc.rs" => Some((
            "with_max_consume_batch",
            "let Self { mut core, roles, checkout, } = self;
             assert!(batch > 0, );
             set_unique_core_max_consume_batch(&mut core, batch);
             let out = Self { core, roles, checkout, };
             out",
        )),
        _ => None,
    };
    if let Some((method, effects)) = owner_route {
        problems.extend(required_effects(
            tokens,
            &[(method, effects)],
            "queue owning Arc configuration",
        ));
    }
    if file == "queues/queue.rs"
        || file.starts_with("queues/queue/")
        || file == "queues/core.rs"
        || file == "queues/core/trusted_drop.rs"
    {
        let mut configuration_access = false;
        let owning_arc_escape = tokens.iter().find(|token| match token.text.as_str() {
            "get_mut" if file == "queues/core/trusted_drop.rs" => {
                std::mem::replace(&mut configuration_access, true)
            }
            "into_inner"
            | "try_unwrap"
            | "unwrap_or_clone"
            | "into_raw"
            | "into_raw_with_allocator"
            | "from_raw"
            | "from_raw_in"
            | "increment_strong_count"
            | "increment_strong_count_in"
            | "decrement_strong_count"
            | "decrement_strong_count_in"
            | "make_mut"
            | "get_mut"
            | "get_mut_unchecked" => true,
            _ => false,
        });
        if let Some(token) = owning_arc_escape {
            problems.push((
                token.line,
                "queue owning Arc must retain its Core through final destruction".to_owned(),
            ));
        }
    }
    if file == "queues/chunk/raw_owner/native.rs" {
        problems.extend(required_effects(
            tokens,
            &[(
                "expose",
                "(Box::into_raw(owned), Tracked::assume_new(), Tracked::assume_new(), Tracked::assume_new())",
            )],
            "queue raw chunk ownership",
        ));
    }
    if file == "queues/chunk/boxed_storage.rs" {
        if unconditional_item_start(
            tokens,
            &super::tokens::tokens("const _: () = assert!(EMPTY == 0);"),
        )
        .is_none()
        {
            problems.push((
                1,
                "queue boxed ownership and order: must assert EMPTY == 0 before zeroed slice allocation".to_owned(),
            ));
        }
        problems.extend(required_effects(
            tokens,
            &[
                (
                    "alloc_zeroed_tagged_slots",
                    "let slots = unsafe { Box::<[TaggedSlot<T>]>::new_zeroed_slice(len).assume_init() }; (slots, Tracked::assume_new())",
                ),
                (
                    "alloc_zeroed_compact_slots",
                    "let slots = unsafe { Box::<[PointerSlot<T>]>::new_zeroed_slice(len).assume_init() }; (slots, Tracked::assume_new())",
                ),
                ("box_recycler_cells", "cells.into_boxed_slice()"),
            ],
            "queue boxed ownership and order",
        ));
    }
    let slot_allocator = match file {
        "queues/chunk/tagged_allocation.rs" => {
            Some(("boxed_tagged", "alloc_zeroed_tagged_slots(len)"))
        }
        "queues/chunk/compact_allocation.rs" => {
            Some(("boxed_compact", "alloc_zeroed_compact_slots(len)"))
        }
        _ => None,
    };
    if let Some((method, delegate)) = slot_allocator {
        problems.extend(required_effects(
            tokens,
            &[(method, delegate)],
            "queue slot initialization",
        ));
    }
    if file == "queues/chunk/ring.rs" {
        let native = native_queue_ring_tokens(path, tokens);
        problems.extend(required_effects(
            &native,
            &[
                (
                    "allocate_cells",
                    "let mut cells = vec_with_capacity(length);
                     let mut index = 0;
                     while index < length {
                         let cell = { Cell::new() };
                         vec_push_reserved(&mut cells, cell);
                         index += 1;
                     }
                     cells",
                ),
                (
                    "len",
                    "let tail = { padded_get(&self.tail).observe::<T>() };
                     let count = { self.len_from_tail_sample(max, tail) }; count",
                ),
                (
                    "len_from_tail_sample",
                    "let head = { padded_get(&self.head).observe::<T>() };
                     if let Some(count) = observed_count(max, tail, head) { return { count }; }
                     let tail = { padded_get(&self.tail).observe::<T>() };
                     let count = match observed_count(max, tail, head) {
                         Some(count) => count, None => 0,
                     }; count",
                ),
                (
                    "push",
                    "if max > 0 {
                         let tail_cursor = padded_get(&self.tail);
                         let tail = { tail_cursor.sample::<T>(Ordering::Relaxed) };
                         let head = { padded_get(&self.head).sample::<T>(Ordering::Acquire) };
                         if has_room(max, tail, head) {
                             let index = cell_index(tail, mask);
                             let cell = &self.cells[index];
                             let (raw, _lease, _ready) = box_lease::into_raw(chunk);
                             { cell.stage(raw); }
                             { tail_cursor.publish::<T>(tail.wrapping_add(1)); }
                             return { () };
                         }
                     } else { }
                     let _dropped = drop_value(chunk); ()",
                ),
                (
                    "pop",
                    "if max == 0 { return { None }; }
                     let head_cursor = padded_get(&self.head);
                     let head = { head_cursor.sample::<T>(Ordering::Relaxed) };
                     let tail = { padded_get(&self.tail).sample::<T>(Ordering::Acquire) };
                     if head == tail { return { None }; }
                     let index = cell_index(head, mask);
                     let raw = { self.cells[index].read() };
                     { head_cursor.publish::<T>(head.wrapping_add(1)); }
                     let chunk = unsafe { Cell::recover(raw) }; Some(chunk)",
                ),
                (
                    "prepare_teardown",
                    "let head = { padded_get(&self.head).load(Ordering::Relaxed) };
                     let tail = { padded_get(&self.tail).load(Ordering::Relaxed) };
                     (head, tail)",
                ),
                (
                    "destroy",
                    "let (head, tail) = { self.prepare_teardown(mask) };
                     let mut at = head;
                     while at != tail {
                         let index = cell_index(at, mask);
                         { self.destroy_entry(index); }
                         at = at.wrapping_add(1);
                     } ()",
                ),
                (
                    "destroy_entry",
                    "let raw = { self.cells[index].read_detached() };
                     let _dropped = drop_value(unsafe { Cell::recover(raw) }); ()",
                ),
            ],
            "chunk reuse ring",
        ));
    }
    if file == "queues/chunk/access.rs"
        && !one_word_effect(
            tokens,
            "observe",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point))",
        )
    {
        problems.push((
            1,
            "chunk reuse observation must acquire its cursor once".to_owned(),
        ));
    }
    if file == "queues/chunk/successor/native.rs" {
        for method in LINK_ATOMICS {
            if link_atomic_attribute(tokens, method).is_none() {
                problems.push((1, format!("chunk successor {method} must perform exactly its recorded atomic operation")));
            }
        }
        for (method, effect) in [
            (
                "observe_pointer_link",
                "tag.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            ),
            ("new", "PAtomicWeakPtr::new(ptr::null_mut())"),
            (
                "stage",
                "self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(point))",
            ),
            (
                "follow",
                "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            ),
            (
                "follow_share",
                "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            ),
            (
                "clear",
                "self.atomic.store(ptr::null_mut(), Ordering::Relaxed, Tracked(view), Tracked(point))",
            ),
            (
                "load",
                "self.atomic.load(order, Tracked(view), Tracked(point))",
            ),
        ] {
            if !one_word_effect(tokens, method, effect) {
                problems.push((1, format!("chunk successor {method} must perform exactly its recorded atomic operation")));
            }
        }
    }
    let methods: &[(&str, &str)] = match file {
        "queues/chunk/access.rs" => &[
            (
                "recover",
                "verus_exec_expr! { unsafe { box_lease::into_box(raw, Tracked(lease), Tracked(view)) } }",
            ),
        ],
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

fn compact_payload_effects(tokens: &[Token]) -> Vec<(usize, String)> {
    required_effects(
        tokens,
        &[
            ("initialize_payload", "let ptr = { PointerTag::new(ptr::null_mut()) }; Self { ptr, marker: PhantomData, }"),
            ("stage_payload", "let (raw, _lease, _seen) = native::encode(value);
                debug_assert!(raw.addr() != 0 && raw.addr() != LINK_ADDRESS && (raw.addr() & 1) == 0,);
                raw"),
            ("publish_payload", "let raw = { Self::stage_payload(value) };
                { self.ptr.publish_value(raw); }
                proof! {
                    before.get_timestamp_monotonic(owner.thread_view(), start);
                    let ghost recorded = StoreData { timestamp: write.timestamp(), message_view: write.message_view(),
                        order: Ordering::Release };
                    published_latest(before, *point, owner.thread_view(), view@, raw, empty, recorded);
                    let raw_address = raw.addr();
                    assert(raw_address != LINK_ADDRESS) by (bit_vector)
                        requires raw_address & 1usize == 0, LINK_ADDRESS == 1;
                    assert(write.recorded_by(*point));
                    write.recorded_message(*point);
                    assert(write.value() == owner.value().pointer());
                    assert(write.message_view().contains(owner.thread_view()));
                }
                ()"),
            ("peek_payload", "proof! { readable.write.recorded_message(*point); }
                let word = unsafe { self.ptr.borrow_word_for_peek() };
                verus_exec_expr! { unsafe { native::borrow(word, Tracked(&readable.lease), Tracked(view)) } }"),
            ("take_payload", "let raw = { self.ptr.load(Ordering::Relaxed) };
                { self.ptr.store(ptr::null_mut(), Ordering::Relaxed); }
                proof! {
                    readable.write.recorded_message(before);
                    assert(read.timestamp == readable.stamp());
                    assert(raw == readable.raw());
                    before.get_timestamp_monotonic(loaded, start);
                    published_latest(before, *point, loaded, view@, ptr::null_mut(), readable.stamp(), cleared);
                    record_retirement(before, *point, readable.stamp(), ptr::null_mut(), cleared);
                }
                let value = verus_exec_expr! { unsafe { native::recover(raw, Tracked(readable.lease), Tracked(&*view)) } };
                value"),
            ("drop_payload_if_full", "let word = { self.ptr.word_for_drop() }; let raw = *word;
                if raw.addr() != 0 && raw.addr() != LINK_ADDRESS {
                    *word = ptr::null_mut();
                    proof! { full.write.recorded_message(snapshot); }
                    let _discarded = verus_exec_expr! { unsafe { native::discard::<T>(raw, Tracked(full.lease), Tracked(&view)) } };
                } ()"),
        ],
        "compact pointer storage",
    )
}

fn unconditional_credit_macro(tokens: &[Token], name: &str, body: &str) -> bool {
    let head = format!("macro_rules! {name} {{");
    let conditional_module = tokens.windows(4).any(|site| {
        site[0].text == "#"
            && site[1].text == "!"
            && site[2].text == "["
            && matches!(site[3].text.as_str(), "cfg" | "cfg_attr")
    });
    if conditional_module || !one_pool_item(tokens, &head, body) {
        return false;
    }
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        if token.text == "macro_rules" && tokens.get(at + 2).is_some_and(|token| token.text == name)
        {
            return at == 0 || matches!(tokens[at - 1].text.as_str(), ";" | "}");
        }
        at = if matches!(token.text.as_str(), "{" | "[" | "(") {
            close_of(tokens, at) + 1
        } else {
            at + 1
        };
    }
    false
}

fn one_credit_effect(tokens: &[Token], method: &str, name: &str, effect: &str) -> bool {
    let expected = super::tokens::tokens(effect);
    if name == "claim_tail_word" && tokens.iter().filter(|token| token.text == name).count() != 1 {
        return false;
    }
    method_body(tokens, method).is_some_and(|body| {
        body.windows(2)
            .filter(|pair| {
                (matches!(
                    pair[0].text.as_str(),
                    "load" | "store" | "compare_exchange" | "compare_exchange_weak"
                ) && pair[1].text == "(")
                    || (pair[0].text == name && pair[1].text == "!")
            })
            .count()
            == 1
            && body.windows(expected.len()).any(|site| {
                site.iter()
                    .map(|token| &token.text)
                    .eq(expected.iter().map(|token| &token.text))
            })
    })
}

fn one_word_effect(tokens: &[Token], method: &str, effect: &str) -> bool {
    let expected = super::tokens::tokens(effect);
    method_body(tokens, method).is_some_and(|body| {
        body.windows(2)
            .filter(|pair| {
                matches!(
                    pair[0].text.as_str(),
                    "load" | "new" | "store" | "release_head_word"
                ) && pair[1].text == "("
            })
            .count()
            == 1
            && body.windows(expected.len()).any(|site| {
                site.iter()
                    .map(|token| &token.text)
                    .eq(expected.iter().map(|token| &token.text))
            })
    })
}

pub(super) fn unsafe_impl_count(tokens: &[Token]) -> usize {
    tokens
        .windows(2)
        .filter(|pair| pair[0].text == "unsafe" && pair[1].text == "impl")
        .count()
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
    let actual_unsafe_impls = unsafe_impl_count(tokens);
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
            "completion hook forwarding: `pub struct CompletionHook` must store only `protocol: registration::Hook<Callback>`"
                .to_owned(),
        ));
    }
    if !completion_hook_methods_pinned(tokens) {
        problems.push((
            1,
            "completion hook forwarding: `impl CompletionHook` must only forward `new`, `register`, and `fire` to `registration::Hook`"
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
    let protocol_field = super::tokens::tokens("protocol: registration::Hook<Callback>,");
    body.len() == protocol_field.len() && token_prefix_eq(body, &protocol_field)
}

fn completion_hook_methods_pinned(tokens: &[Token]) -> bool {
    let head = super::tokens::tokens("impl CompletionHook {");
    let Some(start) = unconditional_item_start(tokens, &head) else {
        return false;
    };
    let open = start + head.len() - 1;
    let body = &tokens[open + 1..close_of(tokens, open)];
    let new_item = super::tokens::tokens(
        "pub const fn new() -> Self { Self { protocol: registration::Hook::new(Ghost::assume_new()), } }",
    );
    let register_item = super::tokens::tokens(
        "pub fn register(&self, callback: Callback) -> Result<(), Callback> { self.protocol.register(callback, |callback| callback()).0 }",
    );
    let fire_item = super::tokens::tokens(
        "pub fn fire(&self) -> bool { self.protocol.fire(|callback| callback(), verus_exec_expr! { Tracked(None) }).0 }",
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
        } else if token_prefix_eq(rest, &register_item) {
            if saw_register {
                return false;
            }
            saw_register = true;
            at += register_item.len();
        } else if token_prefix_eq(rest, &fire_item) {
            if saw_fire {
                return false;
            }
            saw_fire = true;
            at += fire_item.len();
        } else {
            return false;
        }
    }
    saw_new && saw_register && saw_fire
}

pub(super) fn required_effects(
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

pub(super) fn unconditional_private_module(tokens: &[Token], declaration: &str) -> bool {
    let head = super::tokens::tokens(declaration);
    unconditional_item_start(tokens, &head).is_some_and(|start| {
        // A visibility prefix before `mod` must not hide an attribute on the declaration.
        tokens[..start]
            .last()
            .is_none_or(|before| matches!(before.text.as_str(), ";" | "}"))
    })
}

pub(super) fn unconditional_module_item(tokens: &[Token], head: &str, body: &str) -> bool {
    let head = super::tokens::tokens(head);
    unconditional_item_start(tokens, &head)
        .is_some_and(|start| item_body_matches(tokens, start + head.len() - 1, body))
}

pub(super) fn can_introduce_module_macro(tokens: &[Token]) -> bool {
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        if token.text == "macro"
            || tokens.get(at + 1).is_some_and(|next| next.text == "!") && token.text != "#"
        {
            return true;
        }
        at = if matches!(token.text.as_str(), "(" | "[" | "{") {
            close_of(tokens, at) + 1
        } else {
            at + 1
        };
    }
    false
}

pub(super) fn unconditional_item_start(tokens: &[Token], head: &[Token]) -> Option<usize> {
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

pub(super) fn unique_item_body<'a>(tokens: &'a [Token], head: &str) -> Option<&'a [Token]> {
    let head = super::tokens::tokens(head);
    let start = unique_item_start(tokens, &head)?;
    let open = start + head.len() - 1;
    tokens.get(open + 1..=close_of(tokens, open))
}

pub(super) fn unique_item_start(tokens: &[Token], head: &[Token]) -> Option<usize> {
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

/// Whether a `requires` list has a clause that is `false` or `!true`, alone or as one of its `&&&` or `&&` parts,
/// at any parenthesis depth of that part. The check is textual and stops honest mistakes, not every contradiction:
/// a `&&&` line or `&&` part with `||`, `==>` or `<==` beside it is never judged, a block's last expression counts as
/// its clauses, a `false` inside a call, a generic argument list, or a struct literal is not a clause, and a list ends at the first `{` outside parentheses that follows a
/// name or a closing bracket, unless an `if` or `match` of the same clause is still waiting for its block.
fn requires_a_false_clause(tokens: &[Token], at: usize) -> bool {
    const NEXT_CLAUSE: &[&str] = &[
        "ensures",
        "returns",
        "decreases",
        "opens_invariants",
        "no_unwind",
        "recommends",
    ];
    // What may stand before the `{` of a block that is part of a clause, not the function body.
    const BEFORE_BLOCK: &[&str] = &["=", ">", "&", "|", "(", "!", "else"];
    let mut clause: Vec<&str> = Vec::new();
    let (mut depth, mut generic, mut headers) = (0_usize, 0_usize, 0_usize);
    for token in &tokens[at + 1..] {
        let text = token.text.as_str();
        let before = clause.last().copied();
        if generic > 0 {
            match text {
                "<" => generic += 1,
                ">" => generic -= 1,
                _ => {}
            }
            continue;
        }
        match text {
            "<" if before == Some("::") => {
                generic = 1;
                clause.push("G");
                continue;
            }
            "(" | "[" => depth += 1,
            ")" | "]" | "}" if depth > 0 => depth -= 1,
            ")" | "]" | "}" | ";" if depth == 0 => break,
            "{" if depth > 0 => depth += 1,
            "{" if headers > 0 => {
                headers -= 1;
                depth += 1;
            }
            "{" if before.is_some_and(|text| BEFORE_BLOCK.contains(&text)) => depth += 1,
            "{" => break,
            "if" | "match" if depth == 0 => headers += 1,
            _ if depth == 0 && NEXT_CLAUSE.contains(&text) => break,
            "," if depth == 0 => {
                if is_contradiction(&clause) {
                    return true;
                }
                clause.clear();
                headers = 0;
                continue;
            }
            _ => {}
        }
        clause.push(text);
    }
    is_contradiction(&clause)
}

/// Whether a clause, or one of its top-level `&&&` or `&&` parts, is `false` or `!true`, under any parentheses.
/// A `&&&` list binds looser than `==>`, `||` and `<==`, and `&&` binds tighter, so a `&&&` line that has one
/// of those is skipped before it is split on `&&`.
fn is_contradiction(clause: &[&str]) -> bool {
    split_at_and(clause, 3).iter().any(|line| {
        !has_looser_operator(line)
            && split_at_and(line, 2)
                .iter()
                .any(|part| is_contradictory_part(part))
    })
}

/// The parts of `clause` between top-level runs of exactly `run` or more `&`.
fn split_at_and<'a>(clause: &'a [&'a str], run: usize) -> Vec<&'a [&'a str]> {
    let (mut depth, mut start, mut at) = (0_usize, 0_usize, 0_usize);
    let mut parts = Vec::new();
    while at < clause.len() {
        match clause[at] {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            "&" if depth == 0 => {
                let length = clause[at..].iter().take_while(|text| **text == "&").count();
                if length >= run {
                    parts.push(&clause[start..at]);
                    start = at + length;
                }
                at += length;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    parts.push(&clause[start..]);
    parts
}

/// Whether the top level of `clause` has `||`, `==>`, `<==` or `<==>`.
fn has_looser_operator(clause: &[&str]) -> bool {
    let mut depth = 0_usize;
    for (at, text) in clause.iter().enumerate() {
        match *text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            "|" if depth == 0 && clause.get(at + 1) == Some(&"|") => return true,
            "=" if depth == 0 && clause.get(at + 1..at + 3) == Some(&["=", ">"][..]) => {
                return true;
            }
            "<" if depth == 0 && clause.get(at + 1..at + 3) == Some(&["=", "="][..]) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_contradictory_part(part: &[&str]) -> bool {
    if let [first, inner @ .., last] = part
        && *first == "("
        && *last == ")"
        && closes_at_end(part)
    {
        return is_contradiction(inner);
    }
    if let [first, inner @ .., last] = part
        && *first == "{"
        && *last == "}"
        && closes_at_end(part)
    {
        return is_contradiction(block_value(inner));
    }
    matches!(part, ["false"] | ["!", "true"])
}

/// The tokens after the last top-level `;` of a block's contents: the block's value is its clauses.
fn block_value<'a>(inner: &'a [&'a str]) -> &'a [&'a str] {
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (at, text) in inner.iter().enumerate() {
        match *text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ";" if depth == 0 => start = at + 1,
            _ => {}
        }
    }
    &inner[start..]
}

/// Whether the opening parenthesis of `part` is closed by its last token.
fn closes_at_end(part: &[&str]) -> bool {
    let mut depth = 0_usize;
    for (at, text) in part.iter().enumerate() {
        match *text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return at + 1 == part.len();
                }
            }
            _ => {}
        }
    }
    false
}

const TASK_GATE: &str = "euhedral-core/src/utils/task_pool/gate.rs";
const TASK_PROTOCOL: &str = "euhedral-core/src/utils/task_pool/protocol.rs";
const TASK_SIGNALS: &str = "euhedral-core/src/utils/task_pool/signals.rs";
const TASK_WORKER: &str = "euhedral-core/src/utils/task_pool/worker.rs";

fn allows_task_pool_prophecy(path: &str, tokens: &[Token], start: usize) -> bool {
    let names: &[&str] = match path {
        TASK_SIGNALS => &["awakened", "callable"],
        TASK_PROTOCOL => &["polled"],
        TASK_WORKER => &["attempted", "stepped"],
        _ => return false,
    };
    let head = super::tokens::tokens("#[verifier::prophetic] pub open spec fn");
    token_prefix_eq(&tokens[start..], &head)
        && names.iter().any(|method| {
            method_bounds(tokens, method, None)
                .is_some_and(|(at, _, _)| at + 1 == start + head.len())
        })
}

fn allows_utility_wait(path: &str, tokens: &[Token], start: usize) -> bool {
    if path == "euhedral-core/src/utils/spin_wait.rs" {
        let retry = super::tokens::tokens(
            "#[verifier::exec_allows_no_decreases_clause] pub(crate) fn retry",
        );
        if token_prefix_eq(&tokens[start..], &retry)
            && method_bounds(tokens, "retry", None)
                .is_some_and(|(at, _, _)| at + 2 == start + retry.len())
        {
            return true;
        }
    }
    let method = match path {
        "euhedral-core/src/utils/spin_wait.rs" => "await_while",
        TASK_GATE => "enter",
        _ => return false,
    };
    let head = super::tokens::tokens("#[verifier::exec_allows_no_decreases_clause] pub fn");
    token_prefix_eq(&tokens[start..], &head)
        && method_bounds(tokens, method, None)
            .is_some_and(|(at, _, _)| at + 1 == start + head.len())
}

fn allows_task_pool_start_invariant(path: &str, tokens: &[Token], start: usize) -> bool {
    if path != TASK_PROTOCOL {
        return false;
    }
    let head = super::tokens::tokens("#[cfg_attr(verus_keep_ghost, verus_spec(invariant");
    if !token_prefix_eq(&tokens[start..], &head) {
        return false;
    }
    let end = close_of(tokens, start + head.len() - 2);
    tokens[end..]
        .iter()
        .take(4)
        .map(|t| t.text.as_str())
        .eq([")", ")", "]", "while"])
        && method_bounds(tokens, "start", None)
            .is_some_and(|(_, open, close)| open < start && end < close)
}

/// Only `Consumer<T, Single, S>::clear` in `queue/spsc.rs` may omit a decreases clause, because a
/// concurrent producer can keep refilling the queue across passes.
fn allows_consumer_clear_attribute(path: &str, tokens: &[Token], start: usize) -> bool {
    if path != "euhedral-data-structures/src/queues/queue/spsc.rs" {
        return false;
    }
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
    if !head.iter().map(|token| token.text.as_str()).eq(prefix) {
        return false;
    }
    let mut after = start + prefix.len();
    // Skip the immediately following #[verus_spec(...)] attribute on `pub fn clear`.
    if tokens.get(after).is_some_and(|t| t.text == "#")
        && tokens.get(after + 1).is_some_and(|t| t.text == "[")
    {
        after = close_of(tokens, after + 1) + 1;
    }
    let declaration: Vec<_> = tokens
        .get(after..after + 7)
        .unwrap_or(&[])
        .iter()
        .map(|token| token.text.as_str())
        .collect();
    declaration == ["pub", "fn", "clear", "(", "&", "mut", "self"]
        && implementation_item(
            tokens,
            start,
            &[
                "impl",
                "<",
                "T",
                ",",
                "S",
                ":",
                "SlotStorage",
                "<",
                "T",
                ">",
                ">",
                "Consumer",
                "<",
                "T",
                ",",
                "Single",
                ",",
                "S",
                ">",
                "{",
            ],
        )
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
        "euhedral-core/src/generics/drain_count/state.rs" => {
            is_declared(&[
                "fn", "retry", "<", "const", "RETIRE", ":", "bool", ",", "const", "FOLLOW", ":",
                "bool", ">",
            ]) && implementation_item(tokens, start, &["impl", "State", "{"])
        }
        "euhedral-core/src/ingest/pipeline_runner/admission.rs" => {
            is_declared(&["pub", "(", "super", ")", "fn"])
                && name(5) == Some("try_enter")
                && implementation_item(tokens, start, &["impl", "Admission", "{"])
        }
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
        "euhedral-data-structures/src/queues/core/mp_reserve.rs" => {
            is_declared(&["pub", "(", "in", "crate", "::", "queues", ")", "fn"])
                && name(8) == Some("mp_claim_bounded_loop")
        }
        "euhedral-data-structures/src/queues/queue/role_types/mpmc_ops.rs" => {
            is_declared(&["pub", "(", "crate", ")", "fn"])
                && name(5) == Some("clear_bounded_single")
        }
        "euhedral-data-structures/src/queues/queue/role_types/spsc_drain.rs" => {
            is_declared(&["pub", "(", "crate", ")", "fn"]) && name(5) == Some("clear_bounded")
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

pub(super) const MP_RESERVE: &str =
    "euhedral-data-structures/src/queues/core/assembly/mp_reserve.rs";

/// Only `Core::mp_reserve` may omit a termination bound for competing CAS retries.
/// `Core::mp_fill`, `Core::mp_offer`, and all helpers stay strictly bounded.
fn mp_reserve_retry_attribute(path: &str, tokens: &[Token], start: usize) -> bool {
    if path != MP_RESERVE {
        return false;
    }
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
    if !head.iter().map(|token| token.text.as_str()).eq(prefix) {
        return false;
    }
    let decl =
        super::tokens::tokens("pub(in crate::queues) unsafe fn mp_reserve<const SINGLE: bool>(");
    let matches_decl = tokens
        .get(start + prefix.len()..start + prefix.len() + decl.len())
        .is_some_and(|tail| {
            tail.iter()
                .map(|token| token.text.as_str())
                .eq(decl.iter().map(|token| token.text.as_str()))
        });
    matches_decl
        && implementation_item(
            tokens,
            start,
            &[
                "impl",
                "<",
                "T",
                ",",
                "S",
                ":",
                "SlotStorage",
                "<",
                "T",
                ">",
                ">",
                "Core",
                "<",
                "T",
                ",",
                "S",
                ">",
                "{",
            ],
        )
}

/// Loop invariants in `mp_reserve.rs` stay bound to `mp_reserve`'s retry loop and `mp_fill`'s
/// decreasing prefix-drain loop.
fn mp_reserve_loop_invariant(path: &str, tokens: &[Token], start: usize) -> bool {
    if path != MP_RESERVE {
        return false;
    }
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
    let suffix: Vec<_> = tokens
        .get(spec_end..)
        .unwrap_or_default()
        .iter()
        .take(10)
        .map(|token| token.text.as_str())
        .collect();
    if suffix.starts_with(&[")", ")", "]", "loop", "{"]) {
        return method_body(tokens, "mp_reserve")
            .is_some_and(|body| body.iter().any(|token| std::ptr::eq(token, &tokens[start])));
    }
    if suffix.starts_with(&[
        ")",
        ")",
        "]",
        "while",
        "drain",
        ".",
        "remaining",
        "(",
        ")",
        ">",
    ]) {
        let has_decreases = tokens[start + prefix.len()..spec_end]
            .windows(8)
            .any(|part| {
                part.iter().map(|token| token.text.as_str()).eq([
                    "decreases",
                    "incoming",
                    ".",
                    "len",
                    "(",
                    ")",
                    "-",
                    "drain",
                ])
            });
        return has_decreases
            && method_body(tokens, "mp_fill")
                .is_some_and(|body| body.iter().any(|token| std::ptr::eq(token, &tokens[start])));
    }
    false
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
        "retries = retries.push((before, prior, attempt)); prefix = self.record_delay(head, prefix, attempt.delay.tracked_unwrap()); held = attempt.retry.tracked_unwrap(); } }",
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

/// Remove the proof statements and audited loop contract attributes from native ring and slot bodies.
fn native_queue_ring_tokens(path: &str, tokens: &[Token]) -> Vec<Token> {
    let mut native = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let proof_block = tokens.get(at..at + 5).is_some_and(|prefix| {
            prefix.iter().map(|token| token.text.as_str()).eq([
                "verus_exec_expr",
                "!",
                "{",
                "proof",
                "{",
            ])
        });
        if proof_block {
            let proof_end = close_of(tokens, at + 4);
            let macro_end = close_of(tokens, at + 2);
            if proof_end + 1 == macro_end {
                at = macro_end + 1;
                continue;
            }
        }
        if let Some(loop_start) = chunk_teardown_loop_start(path, tokens, at)
            .or_else(|| queue_allocation_loop_start(path, tokens, at))
        {
            at = loop_start;
            continue;
        }
        native.push(tokens[at].clone());
        at += 1;
    }
    native
}

/// Only the checked ring initialization loop may attach a ghost-only loop contract.
fn queue_allocation_loop_start(path: &str, tokens: &[Token], start: usize) -> Option<usize> {
    const PREFIX: &[&str] = &[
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
    if path != "euhedral-data-structures/src/queues/chunk/ring.rs" {
        return None;
    }
    let (method, length) = ("allocate_cells", "length");
    let matches = |at, expected: &[&str]| {
        tokens.get(at..at + expected.len()).is_some_and(|part| {
            part.iter()
                .map(|token| token.text.as_str())
                .eq(expected.iter().copied())
        })
    };
    if !matches(start, PREFIX) {
        return None;
    }
    let end = close_of(tokens, start + PREFIX.len() - 2);
    let measure = ["decreases", length, "-", "index"];
    let measure_start = end.checked_sub(measure.len())?;
    if measure_start < start + PREFIX.len()
        || !matches(measure_start, &measure)
        || !matches(end, &[")", ")", "]", "while", "index", "<", length, "{"])
    {
        return None;
    }
    method_body(tokens, method)?
        .iter()
        .any(|token| std::ptr::eq(token, &tokens[start]))
        .then_some(end + 3)
}

/// The invariant attribute leaves the Rust teardown loop active in every build.
fn chunk_teardown_loop_start(path: &str, tokens: &[Token], start: usize) -> Option<usize> {
    const PREFIX: &[&str] = &[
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
    let (methods, measure, loop_head): (&[&str], &[&str], &[&str]) = match path {
        "euhedral-data-structures/src/queues/chunk/ring.rs" => (
            &["destroy"],
            &["decreases", "snapshot", ".", "end", "(", ")", "-", "ticket"],
            &[")", ")", "]", "while", "at", "!", "=", "tail", "{"],
        ),
        "euhedral-data-structures/src/queues/core/storage/reclamation.rs" => (
            &["reclaim_remaining"],
            &["decreases", "order", ".", "len", "(", ")", "-", "index"],
            &[
                ")", ")", "]", "while", "chunk", ".", "addr", "(", ")", "!", "=", "0", "{",
            ],
        ),
        "euhedral-data-structures/src/queues/chunk/retirement/slots.rs" => (
            &["drop_tagged_slice", "drop_compact_slice"],
            &["decreases", "original", ".", "len", "(", ")", "-", "index"],
            &[")", ")", "]", "loop", "{"],
        ),
        _ => return None,
    };
    let matches = |at, expected: &[&str]| {
        tokens.get(at..at + expected.len()).is_some_and(|part| {
            part.iter()
                .map(|token| token.text.as_str())
                .eq(expected.iter().copied())
        })
    };
    if !matches(start, PREFIX) {
        return None;
    }
    let spec_end = close_of(tokens, start + PREFIX.len() - 2);
    let measure_start = spec_end.checked_sub(measure.len())?;
    if measure_start < start + PREFIX.len()
        || !matches(measure_start, measure)
        || !matches(spec_end, loop_head)
    {
        return None;
    }
    methods
        .iter()
        .any(|method| {
            method_body(tokens, method)
                .is_some_and(|body| body.iter().any(|token| std::ptr::eq(token, &tokens[start])))
        })
        .then_some(spec_end + 3)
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

/// Match a drain specification at its direct owner inside this file's Verus block.
/// A free function, nested item or different trait implementation cannot stand in
/// for a checked callback declaration.
fn drain_prophecy(path: &str, tokens: &[Token], start: usize) -> bool {
    let inside = |scope: &[Token], header: &str| {
        let prefix = super::tokens::tokens(header);
        let open = unconditional_item_start(scope, &prefix)? + prefix.len() - 1;
        let end = close_of(scope, open);
        (end < scope.len()).then_some(open + 1..end)
    };
    let Some(block) = inside(tokens, "verus! {") else {
        return false;
    };
    let at = |owner: &str, signature: &str| {
        let mut offset = block.start;
        let mut scope = &tokens[block.clone()];
        if !owner.is_empty() {
            let Some(body) = inside(scope, owner) else {
                return false;
            };
            offset += body.start;
            scope = &scope[body];
        }
        let declaration = super::tokens::tokens(&format!("#[verifier::prophetic] {signature}"));
        unconditional_item_start(scope, &declaration).is_some_and(|index| offset + index == start)
    };
    match path {
        "euhedral-core/src/ingest/verus/queue.rs" => at("", "pub(super) open spec fn offered<T: CompactPointer>("),
        "euhedral-core/src/ingest/pipeline_runner/verus/chain.rs" => {
            at("", "spec fn frame_step<F, O, R, C>(") || at("", "spec fn routed<F, R, C>(")
        }
        "queues/queue/role_types/single_consumer.rs" => at(
            "impl<T, F, G: FnMut(&T) -> bool> SpscDrainTrace<T, F, G> {",
            "pub open spec fn checked_prefix(&self, stop: G, count: u64) -> bool {",
        ),
        "queues/verus/partitioned.rs" => {
            let batch = "impl<T, S: SlotStorage<T>> PartitionBatch<T, S> {";
            at(batch, "pub open spec fn delivered<C: FnMut(T)>(&self, consume: C) -> bool {")
                || at(batch, "pub open spec fn tested<F: FnMut(&T) -> bool>(&self, stop: Option<F>) -> bool {")
        }
        "queues/partition_traversal.rs" => {
            let drain = "pub(crate) trait PartitionDrain {";
            at(drain, "spec fn future_partitions(&self) -> Seq<Self::Partition>;")
                || at(drain, "spec fn ready(&self) -> bool;")
                || at(drain, "spec fn recorded(&self, visits: Seq<(usize, PartitionEvent<Self::Partition>)>) -> bool;")
        }
        "queues/partitioned/drains.rs" => {
            at("", "pub open spec fn all_delivered<T, S: SlotStorage<T>, C: FnMut(T)>(
                batches: Batches<T, S>, consume: C,
            ) -> bool {")
                || at("", "pub open spec fn batch_callbacks<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
                    batches: Batches<T, S>, consume: C, stop: Option<F>,
                ) -> bool {")
                || at("", "pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(
                    consume: C, stop: Option<F>,
                ) -> bool {")
                || [
                    ("SingleDrainContext", ", D: DrainGuard", ", D"),
                    ("MultiDrainContext", "", ""),
                ].iter().any(|(owner, bound, argument)| {
                    let context = format!("impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool{bound}>
                        PartitionDrain for {owner}<'a, T, S, C, F{argument}> {{");
                    at(&context, "closed spec fn future_partitions(&self) -> Seq<Self::Partition> {")
                        || at(&context, "closed spec fn ready(&self) -> bool {")
                        || at(&context, "closed spec fn recorded(&self, visits: Visits<Self::Partition>) -> bool {")
                })
        }
        _ => false,
    }
}

/// Collection iterator and callback specs describe values observed at a later step.
fn allows_collection_prophecy(path: &str, tokens: &[Token], start: usize) -> bool {
    let Some(relative) = path.strip_prefix("euhedral-data-structures/src/") else {
        return false;
    };
    if relative.starts_with("queues/") && drain_prophecy(relative, tokens, start) {
        return true;
    }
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
        "queues/plain_queue.rs" => &["delivered_prefix", "observed_drain"],
        "queues/vec_prefix.rs" => &["restored"],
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
pub(super) fn close_of(tokens: &[Token], open: usize) -> usize {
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
    path: &str,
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
        if !is_keep_ghost_attribute(tokens, at)
            || super::flow_control::allows_upstream_custody(path, tokens, at)
            || super::flow_control::allows_roster_custody(path, tokens, at)
            || super::flow_control::allows_view_proof_item(path, tokens, at)
        {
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
