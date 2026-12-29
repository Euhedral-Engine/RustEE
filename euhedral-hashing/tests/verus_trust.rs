//! The Verus labels (docs/verus/trust-checks.md). A source file's first line labels it `proven` (Verus checks all of
//! it) or `trusted` (reviewed by hand); a file without a label is plain and holds nothing of Verus. This test checks
//! each file against the rules of its label, checks the crate rule on the manifests, and compares each crate's
//! `verus-files.toml` with the list the labels give; with `VERUS_FILES_UPDATE=1` set it rewrites the lists instead.
//! It reads tokens, without name resolution: it guards against honest mistakes, and review guards the rest.

#![allow(
    clippy::disallowed_methods,
    reason = "the test reads the workspace's sources and writes the file lists"
)]

#[path = "verus_trust/crates.rs"]
mod crates;
#[path = "verus_trust/labels.rs"]
mod labels;
#[path = "verus_trust/lists.rs"]
mod lists;
#[path = "verus_trust/rules.rs"]
mod rules;
#[path = "verus_trust/sha256.rs"]
mod sha256;
#[path = "verus_trust/tokens.rs"]
mod tokens;
#[path = "verus_trust/workspace.rs"]
mod workspace;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use crates::crate_problems;
use labels::{Label, label};
use lists::{COMMITTED, FILE_LIST, render};
use rules::{
    atomic_effect_problems, callback_invocation_problems, cleanup_effect_problems, ghost_mounts,
    has_unrestricted_mask, plain_problems, pool_effect_problems, proven_problems,
    sync_trust_problems,
};
use sha256::sha256;
use tokens::{Token, tokens};
use workspace::{Source, members, read_source, sources, workspace};

/// The folder whose proven files may name any `vstd` path: the layer that wraps vstd's invariants and atomics for the
/// rest of the workspace.
const VSTD_EXEMPT: &str = "euhedral-weak-memory/src/";

const PLAIN_QUEUE: &str = "euhedral-data-structures/src/queues/plain_queue.rs";
const PLAIN_QUEUE_CALLBACKS: &str = "euhedral-data-structures/src/queues/plain_queue/callbacks.rs";
// Verus checks each history transition. The pin covers closure ownership across the entire interface.
const PLAIN_QUEUE_CALLBACKS_SHA256: &str =
    "769ea081719250d3fd80e829699c2c721a08e91168e4bd2092f5e5897480b678";
const CALLBACK_INVOCATIONS: &str =
    "euhedral-data-structures/src/queues/plain_queue/callbacks/invocation.rs";

// The method returns the same accumulator that it extends after every failed epoch scan.
const EPOCH_RETRY_SHA256: &str = "bcc0b629e8bcd21f4806df2cdef9510a424074e944c6bcff5b6640a7a7669b6b";

// Preserve the complete retry history and the exact successful attempt on return.
const PUSH_RETRY_SHA256: &str = "560fe68e05a5785f57d70281916291e516db27752ee04811d1f07334dd2bd03c";

// Preserve admission, retry, and detached fallback custody across the cohort pop loops.
const POP_RETRY_SHA256: &str = "0844a79c2f2602edc0fb83730d7a80fb608b46ba37093c5f3f0c47ab6ae2feee";

// Preserve cohort detach retry custody and empty/chain return handling.
const DETACH_RETRY_SHA256: &str =
    "a5bd46c709d715a4d7cc1b4591f00f738fc7f01e3f117d33f1186dfe5564629f";

const SIZE_CLASS_POOL: &str = "euhedral-data-structures/src/pool/size_class_pool.rs";
const SIZE_CLASS_CONSTRUCTION: &str =
    "euhedral-data-structures/src/pool/size_class_pool/construction.rs";
const SIZE_CLASS_ARRAY_ADAPTER: &str =
    "euhedral-data-structures/src/pool/size_class_pool/construction/native.rs";
const SIZE_CLASS_DRAIN_GUARD: &str =
    "euhedral-data-structures/src/pool/size_class_pool/drain_guard.rs";
// Pin the unwind drop guard, default-capacity panic boundary, and erased proof aliases as a whole.
const SIZE_CLASS_DRAIN_GUARD_SHA256: &str =
    "31a20e86b1924cd3181bbcde406c49197ed1cc92cc7c48719a0882103b9a7fd3";
// The native initializer uses the checked step's exact receiver, precondition, and transition.
// Pin the model, the step, and the adapter together. Verus still verifies the construction file.
const SIZE_CLASS_ARRAY_SOURCES: [(&str, Label, &str); 2] = [
    (
        SIZE_CLASS_CONSTRUCTION,
        Label::Proven,
        "91b11f6640adc51cd682e6abbf055102a44e3a4532fc260a74348917e700d9d1",
    ),
    (
        SIZE_CLASS_ARRAY_ADAPTER,
        Label::Trusted,
        "5dc613a1dbe3452d6bb275c8a8873fa5cba201a237940567f3ccf99a29d4ef48",
    ),
];

/// What the check finds: the problems, and the file list each crate with labelled files should have.
struct Checked {
    problems: Vec<String>,
    lists: BTreeMap<String, String>,
}

/// Checks `sources` against their labels and the manifests (`manifests`: (member, text) for every member) against the
/// crate rule, and renders the file lists.
fn check(root_manifest: &str, manifests: &[(String, String)], sources: &[Source]) -> Checked {
    let tokenized: Vec<Vec<Token>> = sources.iter().map(|s| tokens(&s.text)).collect();
    let ghost = ghost_only_modules(sources, &tokenized);
    let members: BTreeSet<String> = manifests.iter().map(|(m, _)| m.clone()).collect();
    let mut problems = Vec::new();
    let mut labelled: BTreeMap<String, Vec<(&Source, Label)>> = BTreeMap::new();
    for (source, tokens) in sources.iter().zip(&tokenized) {
        let (found, misplaced) = label(&source.text);
        let mut lines: Vec<(usize, String)> = misplaced
            .into_iter()
            .map(|(line, what)| (line, format!("label: {what}")))
            .collect();
        lines.extend(pool_effect_problems(&source.path, tokens));
        lines.extend(cleanup_effect_problems(&source.path, tokens));
        lines.extend(sync_trust_problems(&source.path, tokens));
        match found {
            Label::Proven => lines.extend(proven_problems(
                &source.path,
                tokens,
                is_ghost_only(&source.path, &ghost),
                !source.path.starts_with(VSTD_EXEMPT),
                unit_test_mount(source),
            )),
            Label::Plain => lines.extend(plain_problems(tokens)),
            Label::Trusted => {}
        }
        if source.path == PLAIN_QUEUE_CALLBACKS
            && sha256(source.text.as_bytes()) != PLAIN_QUEUE_CALLBACKS_SHA256
        {
            lines.push((
                1,
                "callback ownership: audited source differs from its pin".to_owned(),
            ));
        }
        if source.path == rules::EPOCH_ALLOCATION
            && (found != Label::Proven
                || rules::method_sha(
                    &source.text.lines().collect::<Vec<_>>(),
                    tokens,
                    "new_epoch",
                    None,
                )
                .as_deref()
                    != Some(EPOCH_RETRY_SHA256))
        {
            lines.push((
                1,
                "epoch retry history: the method differs from the audited accumulator and return"
                    .to_owned(),
            ));
        }
        if source.path == rules::COHORT_PUSH
            && (found != Label::Proven
                || rules::method_sha(
                    &source.text.lines().collect::<Vec<_>>(),
                    tokens,
                    "push_cohort",
                    None,
                )
                .as_deref()
                    != Some(PUSH_RETRY_SHA256))
        {
            lines.push((
                1,
                "push retry history: the method differs from the audited accumulator and return"
                    .to_owned(),
            ));
        }
        if source.path == rules::COHORT_POP
            && (found != Label::Proven
                || rules::method_sha(
                    &source.text.lines().collect::<Vec<_>>(),
                    tokens,
                    "pop_cohort",
                    None,
                )
                .as_deref()
                    != Some(POP_RETRY_SHA256))
        {
            lines.push((
                1,
                "pop retry loop: the method differs from the audited cohort pop loops and fallback"
                    .to_owned(),
            ));
        }
        if source.path == rules::COHORT_DETACH
            && (found != Label::Proven
                || rules::method_sha(
                    &source.text.lines().collect::<Vec<_>>(),
                    tokens,
                    "detach_cohort",
                    None,
                )
                .as_deref()
                    != Some(DETACH_RETRY_SHA256))
        {
            lines.push((
                1,
                "detach retry loop: the method differs from the audited cohort detach loop"
                    .to_owned(),
            ));
        }
        if source.path == SIZE_CLASS_DRAIN_GUARD
            && (found != Label::Trusted
                || sha256(source.text.as_bytes()) != SIZE_CLASS_DRAIN_GUARD_SHA256)
        {
            lines.push((
                1,
                "size-class drain guard: audited source differs from its pin".to_owned(),
            ));
        }
        if let Some((_, expected_label, expected_sha)) = SIZE_CLASS_ARRAY_SOURCES
            .iter()
            .find(|(path, _, _)| source.path == *path)
            && (found != *expected_label || sha256(source.text.as_bytes()) != *expected_sha)
        {
            lines.push((
                1,
                "size-class array: audited source differs from its pin".to_owned(),
            ));
        }
        if source.path == CALLBACK_INVOCATIONS {
            lines.extend(callback_invocation_problems(tokens));
            if found != Label::Proven {
                lines.push((
                    1,
                    "callback invocation: the invocation helpers must be proven".to_owned(),
                ));
            }
        }
        problems.extend(
            lines
                .into_iter()
                .map(|(line, what)| format!("{}:{line}: {what}", source.path)),
        );
        if found == Label::Plain {
            continue;
        }
        if members.contains(&source.member) {
            labelled
                .entry(source.member.clone())
                .or_default()
                .push((source, found));
        } else {
            problems.push(format!(
                "{}:1: label: only a crate's files carry a label",
                source.path
            ));
        }
    }
    for (parent, child) in [
        (PLAIN_QUEUE, PLAIN_QUEUE_CALLBACKS),
        (PLAIN_QUEUE_CALLBACKS, CALLBACK_INVOCATIONS),
    ] {
        if sources.iter().any(|source| source.path == parent)
            && !sources.iter().any(|source| source.path == child)
        {
            problems.push(format!(
                "{child}:1: callback ownership: missing callback boundary source"
            ));
        }
    }
    if sources.iter().any(|source| {
        source.path == SIZE_CLASS_POOL
            || SIZE_CLASS_ARRAY_SOURCES
                .iter()
                .any(|(path, _, _)| source.path == *path)
    }) {
        for (path, _, _) in SIZE_CLASS_ARRAY_SOURCES {
            if !sources.iter().any(|source| source.path == path) {
                problems.push(format!(
                    "{path}:1: size-class array: missing audited source"
                ));
            }
        }
    }
    let labelled_members: BTreeSet<String> = labelled.keys().cloned().collect();
    problems.extend(crate_problems(root_manifest, manifests, &labelled_members));
    let lists = labelled
        .iter()
        .map(|(member, files)| (member.clone(), render(member, files)))
        .collect();
    Checked { problems, lists }
}

/// The line of the conventional, test-only module at the end of a source file.
fn unit_test_mount(source: &Source) -> Option<usize> {
    let prefix = format!("{}/src/", source.member);
    let relative = source.path.strip_prefix(&prefix)?;
    let parent = "../".repeat(relative.matches('/').count() + 1);
    let mount = format!("#[cfg(test)]\n#[path = \"{parent}tests/unit/{relative}\"]\nmod tests;");
    let before = source.text.trim_end().strip_suffix(&mount)?;
    before.ends_with('\n').then(|| before.lines().count() + 1)
}

/// The module paths (from the workspace root, without `.rs`) that only Verus compiles: those mounted under
/// `#[cfg(verus_keep_ghost)]`.
fn ghost_only_modules(sources: &[Source], tokenized: &[Vec<Token>]) -> Vec<String> {
    let mut found = Vec::new();
    for (source, tokens) in sources.iter().zip(tokenized) {
        let stem = source.path.trim_end_matches(".rs");
        let dir = match stem.rsplit_once('/') {
            Some((dir, "lib" | "main" | "mod")) => dir,
            _ => stem,
        };
        found.extend(
            ghost_mounts(tokens)
                .into_iter()
                .map(|name| format!("{dir}/{name}")),
        );
    }
    found
}

/// Whether only Verus compiles the file at `path`: it sits in a `verus/` folder or in a module `ghost` holds.
fn is_ghost_only(path: &str, ghost: &[String]) -> bool {
    let in_verus_folder = path.split('/').rev().skip(1).any(|dir| dir == "verus");
    in_verus_folder
        || ghost.iter().any(|module| {
            path.strip_prefix(module.as_str())
                .is_some_and(|rest| rest == ".rs" || rest.starts_with('/'))
        })
}

/// The workspace's root manifest, its members' manifests and its sources.
fn read_workspace() -> (String, Vec<(String, String)>, Vec<Source>) {
    let root = workspace();
    let root_manifest = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    let members = members(&root_manifest);
    let manifests = members
        .iter()
        .map(|m| {
            (
                m.clone(),
                fs::read_to_string(root.join(m).join("Cargo.toml")).unwrap(),
            )
        })
        .collect();
    let sources = sources(&members);
    (root_manifest, manifests, sources)
}

#[test]
fn every_file_keeps_the_rules_of_its_label() {
    let (root_manifest, manifests, sources) = read_workspace();
    let problems = check(&root_manifest, &manifests, &sources).problems;
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn synchronization_user_dispatch_allows_arbitrary_invariant_effects_and_unwind() {
    let source = workspace().join("euhedral-data-structures/src");
    let functions: &[(&str, &[&str])] = &[
        ("sync/mailbox/boxes.rs", &["allocate", "dispose"]),
        (
            "sync/mailbox/checked.rs",
            &[
                "replace",
                "take",
                "destroy",
                "check_value_handoffs",
                "check_zst_handoffs",
            ],
        ),
        ("sync/mailbox/protocol.rs", &["publish_stop"]),
        ("sync/take_all/raw.rs", &["borrow_link"]),
        (
            "sync/take_all/checked.rs",
            &["next_owned", "push", "check_handoff"],
        ),
        (
            "sync/completion_hook/registration.rs",
            &[
                "register",
                "fire",
                "register_call",
                "fire_call",
                "register_unshared",
                "fire_first",
                "finish_registration",
                "finish_fire",
            ],
        ),
        ("sync/completion_hook/progress.rs", &["deliver"]),
    ];
    for &(path, names) in functions {
        let parsed = tokens(&fs::read_to_string(source.join(path)).unwrap());
        for name in names {
            assert!(
                has_unrestricted_mask(&parsed, name),
                "{path}::{name} must declare `opens_invariants any` and allow unwind",
            );
        }
    }
}

#[test]
fn user_dispatch_mask_check_reads_the_designated_signature() {
    let explicit = "fn invoke() ensures { true }, opens_invariants any {}";
    assert!(has_unrestricted_mask(&tokens(explicit), "invoke"));
    for other in [
        "opens_invariants none",
        "opens_invariants [head.namespace()]",
        "",
        "opens_invariants any no_unwind",
    ] {
        let text = explicit.replace("opens_invariants any", other);
        assert!(!has_unrestricted_mask(&tokens(&text), "invoke"), "{text}");
    }
    for wrong_site in [
        "fn invoke() {} fn other() opens_invariants any {}",
        "fn invoke() ensures { opens_invariants any {} }, {}",
        "fn invoke() { opens_invariants any {} }",
    ] {
        assert!(
            !has_unrestricted_mask(&tokens(wrong_site), "invoke"),
            "{wrong_site}"
        );
    }
}

#[test]
fn the_committed_file_lists_match_the_labels() {
    let (root_manifest, manifests, sources) = read_workspace();
    let lists = check(&root_manifest, &manifests, &sources).lists;
    let update = std::env::var_os("VERUS_FILES_UPDATE").is_some_and(|v| v == "1");
    let mut stale = Vec::new();
    for (member, _) in &manifests {
        let path = workspace().join(member).join(FILE_LIST);
        let committed = COMMITTED
            .iter()
            .find(|(name, _)| name == member)
            .map(|(_, text)| text.replace("\r\n", "\n"));
        let wanted = lists.get(member);
        if committed.as_ref() == wanted {
            continue;
        }
        if update {
            match wanted {
                Some(text) => fs::write(&path, text).unwrap(),
                None => fs::remove_file(&path).unwrap(),
            }
            if committed.is_none() {
                stale.push(format!(
                    "{member}/{FILE_LIST} (add it to `COMMITTED` in verus_trust/lists.rs)"
                ));
            }
        } else {
            stale.push(format!("{member}/{FILE_LIST}"));
        }
    }
    assert!(
        stale.is_empty(),
        "these file lists differ from the labels (a trusted file or a label changed): {}; review the change, then \
         run this test with VERUS_FILES_UPDATE=1 and commit the lists",
        stale.join(", ")
    );
}

// ---- The rules on small made-up workspaces ----

const PROVEN: &str = concat!("// verus", ": proven\n");
const TRUSTED: &str = concat!("// verus", ": trusted\n");
const MANIFEST: &str = "[package]\nname = \"c\"\n[dependencies]\nvstd = \"=1.0.0\"\n";

/// The problems of a one-crate workspace `c` with `manifest` and `files` (path below `c/`, text).
fn problems_of(root_manifest: &str, manifest: &str, files: &[(&str, &str)]) -> Vec<String> {
    let sources: Vec<Source> = files
        .iter()
        .map(|(path, text)| Source {
            path: format!("c/{path}"),
            member: "c".to_owned(),
            text: (*text).to_owned(),
        })
        .collect();
    check(
        root_manifest,
        &[("c".to_owned(), manifest.to_owned())],
        &sources,
    )
    .problems
}

fn proven_file(body: &str) -> Vec<String> {
    problems_of("", MANIFEST, &[("src/lib.rs", &format!("{PROVEN}{body}"))])
}

fn names(problems: &[String], rule: &str) -> bool {
    problems.iter().any(|p| p.contains(rule))
}

fn check_retry(path: &str, body: &str) -> Vec<String> {
    check(
        "",
        &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
        &[Source {
            path: path.to_owned(),
            member: "euhedral-data-structures".to_owned(),
            text: format!("{PROVEN}{body}"),
        }],
    )
    .problems
}

#[test]
fn only_approved_pool_retry_loops_may_omit_their_decreases_clauses() {
    let path = "euhedral-data-structures/src/pool/size_class_pool/available_slots/credits.rs";
    let retry =
        "#[verifier::exec_allows_no_decreases_clause] pub(super) fn reserve_with_progress() {}";
    let credits = format!("impl Credits {{ {retry} }}");
    assert!(check_retry(path, &credits).is_empty());
    let bitmap_path = "euhedral-data-structures/src/pool/size_class_pool/available_slots.rs";
    let scan = "impl AvailableSlots { #[verifier::exec_allows_no_decreases_clause] fn scan_after_miss() {} }";
    assert!(check_retry(bitmap_path, scan).is_empty());
    assert!(names(&check_retry(path, scan), "unchecked code"));
    assert!(
        check_retry(
            bitmap_path,
            &scan.replace("scan_after_miss", "claim_from_word")
        )
        .is_empty()
    );
    assert!(names(
        &check_retry(
            bitmap_path,
            &scan.replace("scan_after_miss", "scan_reserved")
        ),
        "unchecked code"
    ));
    assert!(names(
        &check_retry("euhedral-data-structures/src/other.rs", &credits),
        "unchecked code"
    ));
    let banks_path = "euhedral-data-structures/src/pool/banked_lifo/banks.rs";
    let bank = "impl FastHead { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(super) fn guard_current() {} }";
    assert!(check_retry(banks_path, bank).is_empty());
    let annotated_loop = bank.replace(
        "guard_current() {}",
        "guard_current() { #[cfg_attr(verus_keep_ghost, verus_spec(invariant self.wf()))] loop {} }",
    );
    assert!(check_retry(banks_path, &annotated_loop).is_empty());
    for method in ["pop_tagged", "push_tagged", "detach_tagged"] {
        assert!(
            check_retry(banks_path, &annotated_loop.replace("guard_current", method)).is_empty()
        );
    }
    let blind = annotated_loop.replace("pub(super) fn guard_current", "fn current_tagged");
    assert!(check_retry(banks_path, &blind).is_empty());
    assert!(names(
        &check_retry(
            banks_path,
            &blind.replace("fn current_tagged", "pub(super) fn current_tagged")
        ),
        "unchecked code"
    ));
    assert!(names(
        &check_retry(
            banks_path,
            &annotated_loop.replace("guard_current", "replace_guarded")
        ),
        "build switch"
    ));
    for wrong in [
        annotated_loop.replace("self.wf()))]", "self.wf()), inline)]"),
        annotated_loop.replace("invariant self", "ensures self"),
        annotated_loop.replace("loop {}", "return"),
    ] {
        assert!(names(&check_retry(banks_path, &wrong), "build switch"));
    }
    let link_path = "euhedral-data-structures/src/pool/banked_lifo/link.rs";
    let link = "impl NextLink { fn allocate() { #[cfg_attr(verus_keep_ghost, verus_spec(invariant index <= capacity, decreases capacity - index))] while index < capacity {} } }";
    assert!(check_retry(link_path, link).is_empty());
    assert!(names(
        &check_retry(link_path, &link.replace("while index < capacity", "loop")),
        "build switch"
    ));
    assert!(names(
        &check_retry(link_path, &link.replace("fn allocate", "fn store")),
        "build switch"
    ));
    let link_walk = link
        .replace("fn allocate", "fn chain_length")
        .replace("capacity", "bound");
    assert!(check_retry(link_path, &link_walk).is_empty());
    assert!(names(
        &check_retry(
            link_path,
            &link_walk.replace("fn chain_length", "fn allocate")
        ),
        "build switch"
    ));
    let record_path = "euhedral-data-structures/src/pool/banked_lifo/record.rs";
    let record = link
        .replace("capacity", "count")
        .replace("NextLink", "Record");
    assert!(check_retry(record_path, &record).is_empty());
    assert!(names(
        &check_retry(record_path, &record.replace("fn allocate", "fn write")),
        "build switch"
    ));
    assert!(names(
        &check_retry(record_path, &record.replace("while index < count", "loop")),
        "build switch"
    ));
    let epoch_path = "euhedral-data-structures/src/pool/banked_lifo/epoch.rs";
    let epoch = record.replace("Record", "Epoch");
    assert!(check_retry(epoch_path, &epoch).is_empty());
    for wrong in [
        epoch.replace("fn allocate", "fn reset"),
        epoch.replace("while index < count", "loop"),
        epoch.replace("decreases count - index", "decreases index"),
    ] {
        assert!(names(&check_retry(epoch_path, &wrong), "build switch"));
    }
    assert!(names(&check_retry(bitmap_path, bank), "unchecked code"));
    let metadata_path = "euhedral-data-structures/src/pool/banked_lifo/free_ids.rs";
    let metadata = "impl FreeIds { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] fn claim_word() { #[cfg_attr(verus_keep_ghost, verus_spec(invariant word.wf()))] loop {} } }";
    assert!(check_retry(metadata_path, metadata).is_empty());
    for wrong in [
        metadata.replace("FreeIds", "FastHead"),
        metadata.replace("claim_word", "take_below"),
        metadata.replace("fn claim_word", "pub(super) fn claim_word"),
    ] {
        assert!(names(&check_retry(metadata_path, &wrong), "unchecked code"));
    }
    let settle_path = "euhedral-data-structures/src/pool/size_class_pool/settle.rs";
    let settle = "impl SizeClassPool { fn drain_walk() { #[cfg_attr(verus_keep_ghost, verus_spec(invariant chain.valid(), decreases chain.len()))] while *next != EMPTY_INDEX {} } }";
    assert!(check_retry(settle_path, settle).is_empty());
    assert!(
        check_retry(
            settle_path,
            &settle.replace("fn drain_walk", "fn unwind_walk")
        )
        .is_empty()
    );
    for wrong in [
        settle.replace("fn drain_walk", "fn walk_step"),
        settle.replace("*next != EMPTY_INDEX", "*next != 0"),
        settle.replace("while *next != EMPTY_INDEX", "loop"),
        settle.replace(
            "verus_spec(invariant",
            "verus_spec(assume(false), invariant",
        ),
    ] {
        assert!(names(&check_retry(settle_path, &wrong), "build switch"));
    }
    let pin_path = "euhedral-data-structures/src/pool/banked_lifo/pin.rs";
    let pin = annotated_loop
        .replace("FastHead", "BankedLifo")
        .replace("guard_current", "try_pin_record");
    assert!(check_retry(pin_path, &pin).is_empty());
    for wrong in [
        pin.replace("BankedLifo", "FastHead"),
        pin.replace("try_pin_record", "pin"),
        pin.replace("pub(super)", "pub(crate)"),
    ] {
        assert!(names(&check_retry(pin_path, &wrong), "unchecked code"));
    }
    assert!(names(
        &check_retry(pin_path, &pin.replace("loop {}", "return")),
        "build switch"
    ));
    let bounded_metadata = "impl FreeIds { fn take_below() { #[cfg_attr(verus_keep_ghost, verus_spec(invariant index <= length, decreases length - index))] while index < length {} } }";
    assert!(check_retry(metadata_path, bounded_metadata).is_empty());
    assert!(
        check_retry(
            metadata_path,
            &bounded_metadata.replace("take_below", "new")
        )
        .is_empty()
    );
    assert!(names(
        &check_retry(
            metadata_path,
            &bounded_metadata.replace("take_below", "release")
        ),
        "build switch"
    ));
    for wrong in [
        bank.replace("FastHead", "BankedLifo"),
        bank.replace("guard_current", "replace_guarded"),
        bank.replace("pub(super)", "pub(crate)"),
    ] {
        assert!(names(&check_retry(banks_path, &wrong), "unchecked code"));
    }
    for wrong in [
        retry.to_owned(),
        credits.replace("Credits", "Other"),
        credits.replace("reserve_with_progress", "return_credit"),
        credits.replace("#[", "#!["),
        format!("impl Credits {{ pub fn outer() {{ {retry} }} }}"),
    ] {
        assert!(names(&check_retry(path, &wrong), "unchecked code"));
    }
}

#[test]
fn the_cohort_push_retries_with_its_reserved_slot_and_returns_all_attempts() {
    let path = rules::COHORT_PUSH;
    let file = read_source(&workspace().join(path));
    let retry = file.strip_prefix(PROVEN).unwrap();
    assert!(check_retry(path, retry).is_empty());
    for wrong in [
        retry.replace("#[verus_verify]", ""),
        retry.replace("impl BankedLifo", "impl Other"),
        retry.replace("fn push_cohort", "fn bogus"),
        retry.replace(
            "pub(in crate::pool::banked_lifo) fn push_cohort",
            "pub fn push_cohort",
        ),
        retry.replace("loop {", "loop {} loop {"),
        retry.replace("loop {", "loop { continue;"),
        retry.replace("self.try_push_cohort(head, node, slot)", "true"),
        retry.replace("held = attempt.retry.tracked_unwrap();", "held = input;"),
        format!("mod other {{ {retry} }}"),
    ] {
        let problems = check_retry(path, &wrong);
        assert!(names(&problems, "unchecked code"));
        assert!(names(&problems, "build switch"));
    }
    for other in [
        rules::EPOCH_ALLOCATION,
        "euhedral-data-structures/src/pool/banked_lifo/cohort_push/attempt.rs",
    ] {
        assert!(names(&check_retry(other, retry), "unchecked code"));
    }
    for wrong in [
        retry.replace("Ghost(retries)", "Ghost(Seq::empty())"),
        retry.replace(
            "let pushed = {",
            "let ghost retries = Seq::empty(); let pushed = {",
        ),
        retry.replace("if pushed {", "retries = Seq::empty(); if pushed {"),
        retry.replace(
            "retries = retries.push((before, prior, attempt));",
            "retries = Seq::empty();",
        ),
    ] {
        assert!(names(&check_retry(path, &wrong), "push retry history"));
    }
}

#[test]
fn the_cohort_pop_retries_only_through_its_checked_admission_and_detached_fallback() {
    let path = rules::COHORT_POP;
    let file = read_source(&workspace().join(path));
    let retry = file.strip_prefix(PROVEN).unwrap();
    assert!(check_retry(path, retry).is_empty());
    for wrong in [
        retry.replace("#[verus_verify]", ""),
        retry.replace("impl BankedLifo", "impl Other"),
        retry.replace("fn pop_cohort", "fn bogus"),
        retry.replace(
            "pub(in crate::pool::banked_lifo) fn pop_cohort",
            "pub fn pop_cohort",
        ),
        retry.replace("loop {", "loop {} loop {"),
        retry.replace("loop {", "loop { continue;"),
        retry.replace("self.try_admit_pop(head)", "AdmitStep::Empty"),
        retry.replace("self.try_retry_pop(head, epoch_id)", "RetryStep::Detached"),
        retry.replace("self.finish_detached_pop(head, epoch_id)", "0"),
        format!("mod other {{ {retry} }}"),
    ] {
        let problems = check_retry(path, &wrong);
        assert!(names(&problems, "unchecked code"));
        assert!(names(&problems, "build switch"));
    }
    for other in [
        rules::COHORT_PUSH,
        "euhedral-data-structures/src/pool/banked_lifo/cohort_remove/attempt.rs",
    ] {
        assert!(names(&check_retry(other, retry), "unchecked code"));
    }
    for wrong in [
        retry.replace("Some(slot)", "Some(0)"),
        retry.replace("Some(top)", "Some(0)"),
        retry.replace("epoch_id = id;", "epoch_id = 0;"),
    ] {
        assert!(names(&check_retry(path, &wrong), "pop retry loop"));
    }
}

#[test]
fn the_cohort_detach_retries_only_through_its_checked_attempt() {
    let path = rules::COHORT_DETACH;
    let file = read_source(&workspace().join(path));
    let retry = file.strip_prefix(PROVEN).unwrap();
    assert!(check_retry(path, retry).is_empty());
    for wrong in [
        retry.replace("#[verus_verify]", ""),
        retry.replace("impl BankedLifo", "impl Other"),
        retry.replace("fn detach_cohort", "fn bogus"),
        retry.replace(
            "pub(in crate::pool::banked_lifo) fn detach_cohort",
            "pub fn detach_cohort",
        ),
        retry.replace("loop {", "loop {} loop {"),
        retry.replace("loop {", "loop { continue;"),
        retry.replace("self.try_detach_cohort(head)", "DetachStep::Empty"),
        format!("mod other {{ {retry} }}"),
    ] {
        let problems = check_retry(path, &wrong);
        assert!(names(&problems, "unchecked code"));
        assert!(names(&problems, "build switch"));
    }
    for other in [
        rules::COHORT_POP,
        "euhedral-data-structures/src/pool/banked_lifo/cohort_detach/attempt.rs",
    ] {
        assert!(names(&check_retry(other, retry), "unchecked code"));
    }
    for wrong in [
        retry.replace("END", "0"),
        retry.replace("first\n", "0\n"),
        retry.replace("empty: attempt.empty", "empty: None"),
    ] {
        assert!(names(&check_retry(path, &wrong), "detach retry loop"));
    }
}

#[test]
fn only_the_charged_epoch_retry_can_omit_a_termination_bound() {
    let path = "euhedral-data-structures/src/pool/banked_lifo/epoch_allocate.rs";
    let source = read_source(&workspace().join(path));
    let allocation = source.strip_prefix(PROVEN).unwrap();
    assert!(check_retry(path, allocation).is_empty());
    for wrong in [
        allocation.replace("impl BankedLifo", "impl Other"),
        allocation.replace("fn new_epoch", "fn other"),
        allocation.replace("pub(super) fn new_epoch", "pub(crate) fn new_epoch"),
        allocation.replace("new_epoch(&self)", "new_epoch(&mut self)"),
        allocation.replace("loop {", "loop {} loop {"),
        allocation.replace("loop {", "return 0"),
        allocation.replace("self.try_allocate_epoch()", "self.try_allocate_record(1)"),
        allocation.replace("self.resume_epoch_scan(", "self.unchecked("),
        allocation.replace("floor = Some(revision);", "floor = None;"),
        allocation.replace("misses = misses.push(progress@);", "misses = Seq::empty();"),
        allocation.replace("loop {", "loop { continue;"),
        allocation.replace("#[verus_verify]", ""),
        format!("mod other {{ {allocation} }}"),
    ] {
        let problems = check_retry(path, &wrong);
        assert!(names(&problems, "unchecked code"));
        assert!(names(&problems, "build switch"));
    }
    let malformed = allocation.replace(
        "verus_spec(\n            invariant",
        "verus_spec(assume(false), invariant",
    );
    assert!(names(&check_retry(path, &malformed), "build switch"));
    for file in [
        "euhedral-data-structures/src/pool/banked_lifo/record_allocate.rs",
        "euhedral-data-structures/src/pool/banked_lifo/pin.rs",
    ] {
        assert!(names(&check_retry(file, allocation), "unchecked code"));
    }
}

#[test]
fn epoch_allocation_returns_every_observed_miss() {
    let path = rules::EPOCH_ALLOCATION;
    let source = read_source(&workspace().join(path));
    let allocation = source.strip_prefix(PROVEN).unwrap();
    assert!(check_retry(path, allocation).is_empty());
    let result = "let tracked result = (attempt.started.tracked_unwrap()";
    for wrong in [
        allocation.replace("Ghost(misses)", "Ghost(Seq::empty())"),
        allocation.replace(result, &format!("misses = Seq::empty(); {result}")),
        allocation.replace(
            result,
            &format!("let ghost misses = Seq::empty(); {result}"),
        ),
        allocation.replace("Tracked(prior)", "Tracked(None)"),
        allocation.replace("floor = Some(revision);", "floor = None;"),
        allocation.replace(
            "misses.push(progress@)",
            "misses.push((progress@.0, progress@.0))",
        ),
        allocation.replace(
            "proof_with! { |= Tracked(result) }",
            "proof_with! { |= Tracked(other) }",
        ),
    ] {
        assert!(names(&check_retry(path, &wrong), "epoch retry history"));
    }
}

#[test]
fn size_class_array_requires_the_recorded_callback_and_contract() {
    let root = workspace();
    let step = read_source(&root.join(SIZE_CLASS_CONSTRUCTION));
    let adapter = read_source(&root.join(SIZE_CLASS_ARRAY_ADAPTER));
    let problems = |step: &str, adapter: &str| {
        let member = "euhedral-data-structures";
        let sources = [
            Source {
                path: SIZE_CLASS_CONSTRUCTION.to_owned(),
                member: member.to_owned(),
                text: step.to_owned(),
            },
            Source {
                path: SIZE_CLASS_ARRAY_ADAPTER.to_owned(),
                member: member.to_owned(),
                text: adapter.to_owned(),
            },
        ];
        check("", &[(member.to_owned(), MANIFEST.to_owned())], &sources).problems
    };
    assert!(problems(&step, &adapter).is_empty());
    for (anchor, replacement) in [
        (
            "requires old(self).wf(),",
            "requires old(self).wf() && false,",
        ),
        (
            "ensures final(self).step_from(*old(self), result),",
            "ensures true,",
        ),
    ] {
        assert!(step.contains(anchor));
        let changed = step.replacen(anchor, replacement, 1);
        assert!(problems(&changed, &adapter).contains(&format!(
            "{SIZE_CLASS_CONSTRUCTION}:1: size-class array: audited source differs from its pin"
        )));
    }
    for (anchor, replacement) in [
        ("builder.step()", "other.step()"),
        (
            "builder.step()",
            "{ let _ = builder.step(); builder.step() }",
        ),
        (
            "steps@[N as int] == *final(builder)",
            "steps@[N as int] == *old(builder)",
        ),
    ] {
        assert!(adapter.contains(anchor));
        let changed = adapter.replacen(anchor, replacement, 1);
        assert!(problems(&step, &changed).contains(&format!(
            "{SIZE_CLASS_ARRAY_ADAPTER}:1: size-class array: audited source differs from its pin"
        )));
    }
}

#[test]
fn size_class_drain_guard_keeps_its_pinned_unwind_boundary() {
    let root = workspace();
    let guard = read_source(&root.join(SIZE_CLASS_DRAIN_GUARD));
    let check_guard = |text: &str| {
        let member = "euhedral-data-structures";
        let sources = [Source {
            path: SIZE_CLASS_DRAIN_GUARD.to_owned(),
            member: member.to_owned(),
            text: text.to_owned(),
        }];
        check("", &[(member.to_owned(), MANIFEST.to_owned())], &sources).problems
    };
    assert!(check_guard(&guard).is_empty());
    for (anchor, replacement) in [
        ("self.pool.unwind_walk(&mut next);", ""),
        ("let mut next = self.next;", "let mut next = 0;"),
        (
            "panic!(\"cannot construct the default size-class pool: {error}\")",
            "loop {}",
        ),
    ] {
        assert!(guard.contains(anchor));
        let changed = guard.replacen(anchor, replacement, 1);
        assert!(check_guard(&changed).contains(&format!(
            "{SIZE_CLASS_DRAIN_GUARD}:1: size-class drain guard: audited source differs from its pin"
        )));
    }
}

#[test]
fn recorded_callback_helpers_execute_one_call_each() {
    let single = "
        fn invoke_stop(callback: &mut F, value: &T) {
            let ghost before = *callback;
            let stopped = callback(value);
            proof { record(before, stopped); }
            stopped
        }
        fn invoke_consumer(callback: &mut F, item: T) {
            callback(item);
            proof { record(item); }
        }
    ";
    assert!(callback_invocation_problems(&tokens(single)).is_empty());

    let double_stop = single.replace(
        "let stopped = callback(value);",
        "let stopped = callback(value); let _again = callback(value);",
    );
    let problems = callback_invocation_problems(&tokens(&double_stop));
    assert_eq!(problems.len(), 1);
    assert!(problems[0].1.contains("invoke_stop"));

    let double_consume = single.replace("callback(item);", "callback(item); callback(item);");
    let problems = callback_invocation_problems(&tokens(&double_consume));
    assert_eq!(problems.len(), 1);
    assert!(problems[0].1.contains("invoke_consumer"));

    let extra = format!("{single} fn call_again(callback: &mut F, item: T) {{ callback(item); }}");
    let problems = callback_invocation_problems(&tokens(&extra));
    assert_eq!(problems.len(), 1);
    assert!(problems[0].1.contains("unexpected executable helper"));
}

#[test]
fn a_proven_file_takes_nothing_unchecked() {
    assert!(names(
        &proven_file("#[verifier::external_body]\nfn f() {}\n"),
        "unchecked code"
    ));
    assert!(names(
        &proven_file("proof fn p() { assume(false); }\n"),
        "assumption"
    ));
    assert!(names(
        &proven_file("pub axiom fn a() ensures false;\n"),
        "unchecked code"
    ));
    let allowed = "#[verifier::type_invariant]\nspec fn inv(&self) -> bool { true }\n// assume(false) in a comment\n";
    assert_eq!(proven_file(allowed), Vec::<String>::new());
}

#[test]
fn only_the_owned_write_transition_can_name_its_final_mutable_argument() {
    let path = "euhedral-data-structures/src/sync/owned.rs";
    let check_owned = |path: &str, body: &str| {
        check(
            "",
            &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
            &[Source {
                path: path.to_owned(),
                member: "euhedral-data-structures".to_owned(),
                text: format!("{PROVEN}{body}"),
            }],
        )
        .problems
    };
    let declaration = "#[verifier::prophetic] pub open spec fn write_transition<R, F: FnOnce(&mut T) -> R>(f: F, before: T, after: T, result: R) -> bool { true }";
    let owned = format!("impl<T> Owned<T> {{ {declaration} }}");
    assert!(check_owned(path, &owned).is_empty());
    for changed in [
        declaration.to_owned(),
        owned.replace("Owned", "Other"),
        owned.replace("write_transition", "other"),
        owned.replace("open spec fn", "fn"),
        owned.replace("open spec fn", "proof fn"),
        owned.replace("FnOnce(&mut T)", "FnOnce(&T)"),
        owned.replace("-> bool { true }", "-> bool;"),
        owned.replace("#[verifier", "#![verifier"),
        format!("impl<T> Owned<T> {{ fn enclosing() {{ {declaration} }} }}"),
    ] {
        assert!(
            names(&check_owned(path, &changed), "unchecked code"),
            "{changed}"
        );
    }
    assert!(names(
        &check_owned("euhedral-data-structures/src/sync/other.rs", &owned),
        "unchecked code"
    ));
    let unchecked = owned.replace("pub open", "#[verifier::external_body] pub open");
    assert!(names(&check_owned(path, &unchecked), "unchecked code"));
    let assumption = owned.replace("{ true }", "{ assume(false); true }");
    assert!(names(&check_owned(path, &assumption), "assumption"));
}

#[test]
fn a_collection_prophecy_belongs_to_its_listed_spec() {
    let check_source = |path: &str, body: &str| {
        check(
            "",
            &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
            &[Source {
                path: format!("euhedral-data-structures/src/{path}"),
                member: "euhedral-data-structures".to_owned(),
                text: format!("{PROVEN}{body}"),
            }],
        )
        .problems
    };
    let path = "queues/partition_traversal.rs";
    let declaration = "#[verifier::prophetic] spec fn future_partitions() -> bool { true }";
    assert!(check_source(path, declaration).is_empty());
    for invalid in [
        declaration.replace("future_partitions", "unlisted"),
        declaration.replace("spec fn", "fn"),
        declaration.replace("spec fn", "proof fn"),
        declaration.replace("#[verifier", "#![verifier"),
    ] {
        assert!(
            names(&check_source(path, &invalid), "unchecked code"),
            "{invalid}"
        );
    }
    assert!(names(
        &check_source("queues/other.rs", declaration),
        "unchecked code"
    ));
    let assumption = declaration.replace("{ true }", "{ assume(false); true }");
    assert!(names(&check_source(path, &assumption), "assumption"));
}

#[test]
fn a_wake_call_consumes_exactly_one_acquired_list() {
    let check_wake = |body: &str| {
        check(
            "",
            &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
            &[Source {
                path: "euhedral-data-structures/src/sync/waiters/registrations.rs".to_owned(),
                member: "euhedral-data-structures".to_owned(),
                text: format!("{PROVEN}{body}"),
            }],
        )
        .problems
    };
    let acquisition = "let _wake = LockedList::acquire(self).wake_all();";
    let method =
        format!("pub fn wake_all(&self) {{ {acquisition} proof_with! {{ |= _wake }} () }}");
    let waiters = format!("impl Waiters {{ {method} }}");
    assert!(check_wake(&waiters).is_empty());
    for changed in [
        method.clone(),
        waiters.replace("Waiters", "Other"),
        waiters.replace("pub fn wake_all", "pub fn wake_other"),
        waiters.replace(
            acquisition,
            &format!("let _first = LockedList::acquire(self).wake_all(); {acquisition}"),
        ),
        waiters.replace(
            acquisition,
            &format!("{acquisition} LockedList::acquire(self).wake_all();"),
        ),
        waiters.replace(".wake_all();", ".drain();"),
        format!("impl Waiters {{ {method} {method} }}"),
    ] {
        assert!(
            names(&check_wake(&changed), "waiter wake entry"),
            "{changed}"
        );
    }
}

#[test]
fn only_the_waiter_parking_methods_may_verify_without_a_loop_bound() {
    let check_wait = |path: &str, body: &str| {
        check(
            "",
            &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
            &[Source {
                path: path.to_owned(),
                member: "euhedral-data-structures".to_owned(),
                text: format!("{PROVEN}{body}"),
            }],
        )
        .problems
    };
    let path = "euhedral-data-structures/src/sync/waiters/wait.rs";
    let parking = "#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false), verifier::exec_allows_no_decreases_clause)] pub fn park_until() {}";
    let waiters = format!("impl Waiters {{ {parking} }}");
    assert!(check_wait(path, &waiters).is_empty());
    assert!(check_wait(path, &waiters.replace("park_until", "park_until_deadline")).is_empty());

    for other in [
        parking.to_owned(),
        format!("impl Other {{ {parking} }}"),
        format!("impl Waiters {{ pub fn other() {{ {parking} }} }}"),
        waiters.replace("park_until", "wake_all"),
        waiters.replace("#[cfg_attr", "#![cfg_attr"),
        waiters.replace("verus_keep_ghost, ", "other, "),
        waiters.replace(
            "cfg_attr(verus_keep_ghost, verifier::loop_isolation(false), verifier::exec_allows_no_decreases_clause)",
            "verifier::exec_allows_no_decreases_clause",
        ),
    ] {
        assert!(
            names(&check_wait(path, &other), "unchecked code"),
            "{other}"
        );
    }
    assert!(names(
        &check_wait("euhedral-data-structures/src/sync/other.rs", &waiters),
        "unchecked code",
    ));
}

#[test]
fn only_approved_atomics_retry_methods_may_verify_without_a_loop_bound() {
    let check_retry = |path: &str, body: &str| {
        check(
            "",
            &[("euhedral-data-structures".to_owned(), MANIFEST.to_owned())],
            &[Source {
                path: path.to_owned(),
                member: "euhedral-data-structures".to_owned(),
                text: format!("{PROVEN}{body}"),
            }],
        )
        .problems
    };
    let path = "euhedral-data-structures/src/atomics/atomic_long.rs";
    let retry = "#[verifier::exec_allows_no_decreases_clause] pub fn transform() {}";
    let word = format!("impl AtomicLong {{ {retry} }}");
    assert!(!names(&check_retry(path, &word), "unchecked code"));
    assert!(!names(
        &check_retry(path, &word.replace("transform", "combine")),
        "unchecked code"
    ));

    let double_path = "euhedral-data-structures/src/atomics/atomic_double.rs";
    let double_retry = "#[verifier::exec_allows_no_decreases_clause] pub(crate) fn add_with() {}";
    let double_word = format!("impl AtomicDouble {{ {double_retry} }}");
    assert!(!names(
        &check_retry(double_path, &double_word),
        "unchecked code"
    ));
    assert!(!names(
        &check_retry(double_path, &double_word.replace("add_with", "transform")),
        "unchecked code"
    ));
    assert!(!names(
        &check_retry(double_path, &double_word.replace("add_with", "combine")),
        "unchecked code"
    ));
    assert!(names(
        &check_retry(double_path, &double_word.replace("add_with", "add_and_get")),
        "unchecked code",
    ));
    assert!(names(&check_retry(path, &double_word), "unchecked code"));

    let stack = "euhedral-data-structures/src/sync/take_all/checked.rs";
    let push = "#[verifier::exec_allows_no_decreases_clause] pub(super) unsafe fn push() {}";
    let seal = "#[verifier::exec_allows_no_decreases_clause] pub(super) fn seal() {}";
    assert!(!names(&check_retry(stack, push), "unchecked code"));
    assert!(!names(&check_retry(stack, seal), "unchecked code"));
    assert!(names(
        &check_retry(stack, &seal.replace("seal", "clear")),
        "unchecked code",
    ));
    assert!(names(&check_retry(path, push), "unchecked code"));

    for invalid in [
        retry.to_owned(),
        word.replace("AtomicLong", "Other"),
        word.replace("transform", "store"),
        word.replace("#[", "#!["),
        format!("impl AtomicLong {{ pub fn outer() {{ {retry} }} }}"),
    ] {
        assert!(names(&check_retry(path, &invalid), "unchecked code"));
    }
    assert!(names(
        &check_retry("euhedral-data-structures/src/atomics/other.rs", &word),
        "unchecked code",
    ));
}

#[test]
fn the_atomic_effect_audit_requires_the_recorded_primitive_sites() {
    let path = "euhedral-data-structures/src/atomics/atomic_long.rs";
    let retry = fs::read_to_string(workspace().join(path)).unwrap();
    let check = |body: &str| atomic_effect_problems(path, &tokens(body));
    assert!(check(&retry).is_empty());
    for changed in [
        retry.replace("callable(previous);", "callable(0);"),
        retry.replace(
            "let next = callable(previous);",
            "self.load(load_order, Tracked(&mut *view)); let next = callable(previous);",
        ),
        retry.replace(
            "let next = callable(previous);",
            "unused(Tracked(&mut *view)); let next = callable(previous);",
        ),
        retry.replace(
            "let next = callable(previous);",
            "{ let next = callable(previous); }",
        ),
        retry.replace(
            "let next = callable(previous);",
            "loop { let next = callable(previous); }",
        ),
    ] {
        assert_eq!(check(&changed).len(), 1);
    }
}

#[test]
fn atomic_retries_call_the_original_callback_once_per_attempt() {
    for (file, arguments) in [
        ("atomic_long.rs", ["previous", "previous, value"]),
        ("atomic_double.rs", ["previous", "previous, value"]),
    ] {
        let path = format!("euhedral-data-structures/src/atomics/{file}");
        let source = fs::read_to_string(workspace().join(&path)).unwrap();
        let check = |body: &str| atomic_effect_problems(&path, &tokens(body));
        assert!(check(&source).is_empty());
        for arguments in arguments {
            let call = format!("let next = callable({arguments});");
            assert_eq!(source.matches(&call).count(), 1);
            for replacement in [
                format!("(callable)({arguments}); {call}"),
                format!("let alias = &mut callable; alias({arguments}); {call}"),
            ] {
                let problems = check(&source.replace(&call, &replacement));
                assert_eq!(problems.len(), 1, "{file}: {replacement}");
            }
        }
    }
}

#[test]
fn an_object_pool_owner_closes_its_gate_once_on_drop() {
    let path = "euhedral-data-structures/src/pool/mod.rs";
    let owner = fs::read_to_string(workspace().join(path)).unwrap();
    let check = |body: &str| pool_effect_problems(path, &tokens(body));
    assert!(check(&owner).is_empty());
    for changed in [
        owner.replace("self.close();", ""),
        owner.replace("self.close();", "self.close(); self.close();"),
        owner.replace("self.close();", "other.close();"),
        owner.replace("ReturnOwner", "Other"),
        owner.replace("self.discard();", ""),
        owner.replace("self.return_on_drop();", ""),
        owner.replacen("Reset(reset)", "Reset(noop)", 1),
        format!(
            "{owner} impl<T> Drop for ReturnOwner<T> {{ fn drop(&mut self) {{ self.close(); }} }}"
        ),
    ] {
        assert_eq!(check(&changed).len(), 1);
    }
}

#[test]
fn native_pool_drop_impls_are_required_in_every_build() {
    let path = "euhedral-data-structures/src/pool/mod.rs";
    let source = fs::read_to_string(workspace().join(path))
        .unwrap()
        .replace("\r\n", "\n");
    for (owner, cleanup) in [
        ("ReturnOwner", "close"),
        ("CheckoutBuffer", "discard"),
        ("Pooled", "return_on_drop"),
    ] {
        let implementation = format!(
            "impl<T> Drop for {owner}<T> {{\n    fn drop(&mut self) {{\n        self.{cleanup}();\n    }}\n}}"
        );
        assert_eq!(source.matches(&implementation).count(), 1);
        for replacement in [
            format!("#[cfg(debug_assertions)]\n{implementation}"),
            format!("#[cfg(any())]\n#[allow(dead_code)]\n{implementation}"),
            format!("#[cfg_attr(debug_assertions, cfg(any()))]\n{implementation}"),
            format!("const _: () = {{ {implementation} }};"),
            format!("macro_rules! disabled {{ () => {{ {implementation} }}; }}"),
        ] {
            let problems = pool_effect_problems(
                path,
                &tokens(&source.replace(&implementation, &replacement)),
            );
            assert_eq!(problems.len(), 1, "{owner}: {replacement}");
        }
    }
    let disabled = format!("#![cfg(any())]\n{source}");
    assert_eq!(pool_effect_problems(path, &tokens(&disabled)).len(), 3);
}

#[test]
fn object_pool_checkout_audit_checks_factory_and_poll_dispatch() {
    let path = "euhedral-data-structures/src/pool/object.rs";
    let source = fs::read_to_string(workspace().join(path)).unwrap();
    let crlf = source.replace("\r\n", "\n").replace('\n', "\r\n");
    for checkout in [&source, &crlf] {
        check_object_pool_checkout_dispatch(path, checkout);
    }
}

fn check_object_pool_checkout_dispatch(path: &str, checkout: &str) {
    let source = checkout.replace("\r\n", "\n");
    let check = |body: &str| pool_effect_problems(path, &tokens(body));
    assert!(check(&source).is_empty());
    let lazy = "let value = match item {
            Some(item) => item,
            None => init(),
        };";
    let eager =
        "let created = init(); let value = match item { Some(item) => item, None => created, };";
    assert_eq!(source.matches(lazy).count(), 2);
    let shared = source
        .find("#[verus_verify]\nimpl<T> SharedPool<T> {")
        .unwrap();
    for (offset, pool) in [(0, "SinglePool<T>"), (shared, "SharedPool<T>")] {
        let mutant = format!(
            "{}{}",
            &source[..offset],
            source[offset..].replacen(lazy, eager, 1)
        );
        let failures = check(&mutant);
        assert_eq!(failures.len(), 1);
        assert!(failures[0].1.contains(pool) && failures[0].1.contains("get_or_create"));
    }
    let poll = "verus_exec_expr!(poll(&self.consumer, &self.access, Tracked(read)))";
    assert_eq!(source.matches(poll).count(), 1);
    let failures = check(&source.replace(poll, "(None, Ghost(None), Tracked(None))"));
    assert_eq!(failures.len(), 1);
    assert!(failures[0].1.contains("SharedPool<T>") && failures[0].1.contains("take"));
}

#[test]
fn object_pool_recycler_audit_checks_upgrade_and_admission() {
    let path = "euhedral-data-structures/src/pool/recycler.rs";
    let source = fs::read_to_string(workspace().join(path)).unwrap();
    let check = |body: &str| pool_effect_problems(path, &tokens(body));
    assert!(check(&source).is_empty());
    for (original, replacement, method) in [
        ("match upgrade(&self.producer)", "match None", "try_recycle"),
        (
            "producer.gate.accepts_return()",
            "false",
            "try_recycle_with_producer",
        ),
    ] {
        assert_eq!(source.matches(original).count(), 1);
        let failures = check(&source.replace(original, replacement));
        assert_eq!(failures.len(), 1);
        assert!(failures[0].1.contains(method));
    }
}

#[test]
fn object_pool_return_audit_requires_the_automatic_cleanup_policy() {
    let path = "euhedral-data-structures/src/pool/return_drop.rs";
    let cleanup =
        "fn recycle_outcome(result: Result<(), T>) -> bool { finish_return(result, false).0 }
    fn finish_return(result: Result<(), T>, automatic: bool) -> bool {
        match result {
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
        }
    }";
    let check = |body: &str| pool_effect_problems(path, &tokens(body));
    assert!(check(cleanup).is_empty());
    for changed in [
        cleanup.replace("automatic || unwinding()", "unwinding()"),
        cleanup.replace(
            "finish_return(result, false)",
            "finish_return(result, true)",
        ),
        cleanup.replace("drop_and_record(rejected);", "drop_value(rejected);"),
        cleanup.replace(
            "let Tracked(dropped) = drop_value(rejected);",
            "let Tracked(dropped) = Tracked::assume_new();",
        ),
    ] {
        assert_eq!(check(&changed).len(), 1);
    }
}

#[test]
fn native_queue_cleanup_requires_unconditional_destructors() {
    for (file, heads) in [
        (
            "chunk.rs",
            &[
                "impl<T, S: SlotStorage<T>> Drop for Chunk<T, S>",
                "impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S>",
            ][..],
        ),
        (
            "core.rs",
            &["impl<T, S: SlotStorage<T>> Drop for Core<T, S>"][..],
        ),
        (
            "plain_queue/std_glue.rs",
            &[
                "impl<T> Drop for PlainQueue<T>",
                "impl<T> Drop for ClearGuard<'_, T>",
            ][..],
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let source = fs::read_to_string(workspace().join(&path)).unwrap();
        let check = |body: &str| cleanup_effect_problems(&path, &tokens(body));
        assert!(check(&source).is_empty());
        for head in heads {
            assert_eq!(source.matches(head).count(), 1);
            let disabled = source.replace(head, &format!("#[cfg(any())]\n{head}"));
            let problems = check(&disabled);
            assert_eq!(problems.len(), 1, "{head}");
            assert!(problems[0].1.contains(head));
        }
    }
}

#[test]
fn automatic_cleanup_audit_requires_the_original_payload_and_one_secondary_disposal() {
    let path = "euhedral-data-structures/src/cleanup/native.rs";
    let cleanup = "fn take_vec_slots<T>(values: &mut Vec<T>) -> VecDropRange<'_, T> {
        let data = values.as_mut_ptr(); let len = values.len();
        unsafe { values.set_len(0) };
        VecDropRange { data, next: 0, len, _borrow: PhantomData }
    }
    fn drop_vec_next<T>(range: &mut VecDropRange<'_, T>) -> (bool, Result<(), PanicPayload>) {
        if range.next == range.len { return (false, Ok(())); }
        let index = range.next; range.next += 1;
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { range.data.add(index).drop_in_place() }));
        (true, result.map_err(PanicPayload))
    }
    fn catch_slot_drop<T>(slots: &mut Vec<Option<T>>, occupied: usize, vacant: usize) -> Result<(), PanicPayload> {
        let data = slots.as_mut_ptr();
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { data.add(occupied).drop_in_place() }));
        unsafe { ptr::copy_nonoverlapping(data.add(vacant), data.add(occupied), 1) };
        result.map_err(PanicPayload)
    }
    fn catch_drop<T>(value: T) -> Result<(), PanicPayload> {
        let result = catch_unwind(AssertUnwindSafe(move || drop(value))).map_err(PanicPayload);
        (result, Tracked::assume_new())
    }
    fn drop_value<T>(value: T) { drop(value); Tracked::assume_new() }
    fn resume(payload: PanicPayload) -> ! { resume_unwind(payload.0) }
    fn forget_secondary(payload: PanicPayload) { forget(payload); }
    fn run_quietly(cleanup: impl FnOnce()) {
        if let Err(payload) = catch_unwind(AssertUnwindSafe(cleanup)) {
            super::discard_panic(PanicPayload(payload));
        }
    }";
    let check = |body: &str| cleanup_effect_problems(path, &tokens(body));
    assert!(check(cleanup).is_empty());
    for (original, replacement, method) in [
        ("values.set_len(0)", "values.set_len(1)", "take_vec_slots"),
        ("range.next += 1", "range.next += 0", "drop_vec_next"),
        (
            "data.add(occupied), 1)",
            "data.add(occupied), 0)",
            "catch_slot_drop",
        ),
    ] {
        assert_eq!(cleanup.matches(original).count(), 1);
        let problems = check(&cleanup.replace(original, replacement));
        assert_eq!(problems.len(), 1, "{replacement}");
        assert!(problems[0].1.contains(method));
    }
    for changed in [
        cleanup.replace("resume_unwind(payload.0)", "panic!(\"replacement\")"),
        cleanup.replace("values.set_len(0)", "values.set_len(len)"),
        cleanup.replace("range.next += 1;", ""),
        cleanup.replace(
            "data.add(vacant), data.add(occupied)",
            "data.add(occupied), data.add(vacant)",
        ),
        cleanup.replace("forget(payload);", "drop(payload);"),
        cleanup.replace(
            "super::discard_panic(PanicPayload(payload));",
            "drop(payload);",
        ),
    ] {
        assert_eq!(check(&changed).len(), 1);
    }
}

#[test]
fn the_tls_effect_audit_requires_one_advance_and_its_receipt() {
    let next = "fn next_u64() -> u64 {
        let (state, _receipt) = advance();
        let first = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let second = (first ^ (first >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        proof_with! { |= _receipt }
        second ^ (second >> 31)
    }";
    let path = "euhedral-data-structures/src/atomics/thread_random.rs";
    let check = |body: &str| atomic_effect_problems(path, &tokens(body));
    assert!(check(next).is_empty());
    let double_advance = next.replace("let (state", "let _ = advance(); let (state");
    assert_eq!(check(&double_advance).len(), 1);
}

#[test]
fn detached_pop_checks_only_its_ranked_native_loop() {
    let path = "euhedral-data-structures/src/pool/banked_lifo/cohort_detached/pop.rs";
    let check_retry = |path: &str, body: &str| {
        proven_problems(path, &tokens(body), false, false, None)
            .into_iter()
            .map(|(_, problem)| problem)
            .collect::<Vec<_>>()
    };
    let body = "impl BankedLifo {
        fn pop_detached() {
            proof_decl! { let tracked observed; }
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant observed.ready(), decreases observed.rank(),))]
            loop {
                let slot = current as u32;
                let cut = (current >> 32) as u32;
                if cut != 0 { self.install_suffix(epoch, current); }
                let next = { self.links[slot as usize].load() };
                let next_word = cursor(next, cut);
                let result = { epoch.compare_cursor(current, next_word) };
                match result {
                    Ok(_) => { return { slot }; }
                    Err(actual) => { current = actual; }
                }
            }
        }
    }";
    assert!(check_retry(path, body).is_empty());
    assert!(names(&check_retry("src/other.rs", body), "build switch"));
    let empty_loop = format!("{}loop {{}} }} }}", body.split_once("loop {").unwrap().0);
    assert!(names(&check_retry(path, &empty_loop), "build switch"));
    for (from, to) in [
        ("pop_detached()", "remove()"),
        ("impl BankedLifo", "impl Other"),
        (
            "cfg_attr(verus_keep_ghost,",
            "cfg_attr(any(verus_keep_ghost),",
        ),
        ("#[cfg_attr", "#[inline] #[cfg_attr"),
        ("rank(),))]", "rank(),), inline)]"),
        ("observed.rank()", "0"),
        ("invariant observed.ready(),", "invariant"),
        ("if cut != 0", "if cut == 0"),
        (
            "let result = { epoch.compare_cursor(current, next_word) };",
            "let result = Ok(0);",
        ),
    ] {
        assert!(
            names(&check_retry(path, &body.replace(from, to)), "build switch"),
            "{to}"
        );
    }
}

#[test]
fn a_proven_file_switches_only_to_code_verus_checks() {
    assert!(names(
        &proven_file("#[cfg(not(verus_keep_ghost))]\nfn f() {}\n"),
        "build switch"
    ));
    assert!(names(
        &proven_file("#[cfg(verus_keep_ghost)]\nfn f() {}\n"),
        "Verus-only code"
    ));
    assert!(names(
        &proven_file("#[cfg(verus_keep_ghost)]\nconst C: u8 = 0;\n"),
        "Verus-only code"
    ));
    assert!(names(
        &proven_file("#[path = \"x.rs\"]\nmod x;\n"),
        "other source"
    ));
    let allowed = "#[cfg(verus_keep_ghost)]\nuse a::b;\n#[cfg(verus_keep_ghost)]\npub proof fn p() {}\n\
                   #[cfg_attr(not(doc), allow(clippy::unused_unit))]\nfn f() {}\n";
    assert_eq!(proven_file(allowed), Vec::<String>::new());
}

#[test]
fn proven_source_can_mount_its_unit_tests_only_under_test_cfg() {
    let check_mount = |body: &str| {
        problems_of(
            "",
            MANIFEST,
            &[("src/collections/pool.rs", &format!("{PROVEN}{body}"))],
        )
    };
    let tests = "#[cfg(test)]\n#[path = \"../../tests/unit/collections/pool.rs\"]\nmod tests;\n";
    assert_eq!(check_mount(tests), Vec::<String>::new());

    for invalid in [
        tests.replace("cfg(test)", "cfg(not(test))"),
        tests.replace("../../tests/unit/collections/pool.rs", "other.rs"),
        tests.replace("mod tests;", "mod other;"),
        tests.replace("mod tests;", "mod tests {}"),
        tests.replace("#[cfg(test)]\n", ""),
        format!("{tests}#[cfg(test)]\nfn exec_only_in_tests() {{}}"),
    ] {
        let problems = check_mount(&invalid);
        assert!(
            names(&problems, "build switch") || names(&problems, "other source"),
            "{invalid}"
        );
    }
}

#[test]
fn a_proven_file_outside_the_exempt_folder_names_only_listed_vstd_paths() {
    for body in [
        "use vstd::invariant::AtomicInvariant;\n",
        "use vstd::invariant::{InvariantPredicate, OpenInvariantCredit};\n",
        "use vstd::invariant::*;\n",
        "use vstd;\n",
        "use vstd::resource::frac::*;\n",
        "use vstd::seq_lib::lemma_seq_skip_contains;\n",
        "use vstd::std_specs::cmp::ExPartialEq;\n",
        "use vstd::std_specs::iter::ExDoubleEndedIterator;\n",
        "struct_with_invariants! { pub struct S {} }\n",
        "fn f() { atomic_with_ghost!(a => load(); ghost g => {}); }\n",
    ] {
        assert!(names(&proven_file(body), "vstd name"), "{body}");
    }
    let listed = "use vstd::prelude::*;\nuse vstd::invariant::InvariantPredicate;\n\
                  type K = vstd::tokens::InstanceId;\n";
    assert_eq!(proven_file(listed), Vec::<String>::new());
    let listed_for_list = "use vstd::resource::frac::FracGhost;\n\
                           use vstd::seq_lib::lemma_seq_take_contains;\n\
                           use vstd::std_specs::cmp::PartialEqSpecImpl;\n\
                           use vstd::std_specs::iter::DoubleEndedIteratorSpecImpl;\n";
    assert_eq!(proven_file(listed_for_list), Vec::<String>::new());
    let exempt = Source {
        path: format!("{VSTD_EXEMPT}lib.rs"),
        member: "c".to_owned(),
        text: format!("{PROVEN}use vstd::invariant::{{AtomicInvariant, InvariantPredicate}};\n"),
    };
    let problems = check("", &[("c".to_owned(), MANIFEST.to_owned())], &[exempt]).problems;
    assert_eq!(problems, Vec::<String>::new());
}

#[test]
fn a_proven_file_mounts_verus_only_modules_from_their_own_files() {
    let inline =
        "#[cfg(verus_keep_ghost)]\nmod m {\n    pub open spec fn s() -> bool { true }\n}\n";
    assert!(names(&proven_file(inline), "inline module"));
    assert_eq!(
        proven_file("#[cfg(verus_keep_ghost)]\npub(crate) mod m;\n"),
        Vec::<String>::new()
    );
}

#[test]
fn a_proven_file_only_verus_compiles_holds_spec_and_proof_code_only() {
    let mounted = [
        (
            "src/lib.rs",
            format!("{TRUSTED}#[cfg(verus_keep_ghost)]\nmod ghost;\n"),
        ),
        (
            "src/ghost.rs",
            format!("{PROVEN}pub fn runs() {{}}\npub open spec fn s() -> bool {{ true }}\n"),
        ),
        (
            "src/verus/m.rs",
            format!("{PROVEN}const C: u8 = 0;\npub spec const S: nat = 1;\n"),
        ),
    ];
    let files: Vec<(&str, &str)> = mounted.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let problems = problems_of("", MANIFEST, &files);
    assert!(
        problems
            .iter()
            .any(|p| p.starts_with("c/src/ghost.rs:2: Verus-only code")),
        "{problems:?}"
    );
    assert!(
        problems
            .iter()
            .any(|p| p.starts_with("c/src/verus/m.rs:2: Verus-only code")),
        "{problems:?}"
    );
    assert_eq!(problems.len(), 2, "{problems:?}");
}

#[test]
fn a_plain_file_holds_no_verus_and_a_label_is_the_exact_first_line() {
    let plain = problems_of(
        "",
        MANIFEST,
        &[("src/lib.rs", "use vstd::prelude::*;\nverus! {}\n")],
    );
    assert_eq!(
        plain
            .iter()
            .filter(|p| p.contains("Verus in a plain file"))
            .count(),
        2,
        "{plain:?}"
    );
    let misspelled = concat!("// Ver", "us: proven\n");
    assert!(names(
        &problems_of("", MANIFEST, &[("src/lib.rs", misspelled)]),
        "label:"
    ));
    let second_line = format!("//! A crate.\n{PROVEN}");
    assert!(names(
        &problems_of("", MANIFEST, &[("src/lib.rs", &second_line)]),
        "label:"
    ));
}

#[test]
fn a_crate_with_labelled_files_builds_on_pinned_verus_and_labelled_crates_only() {
    let file = [("src/lib.rs", TRUSTED)];
    let loose = "[package]\nname = \"c\"\n[dependencies]\nvstd = \"0.0.1\"\n";
    assert!(names(&problems_of("", loose, &file), "loose version"));
    let other = "[package]\nname = \"c\"\n[dependencies]\nserde = \"=1.0.0\"\n";
    assert!(names(&problems_of("", other, &file), "crate dependency"));
    let unlabelled_path = "[package]\nname = \"c\"\n[dependencies]\nd = { path = \"../d\" }\n";
    assert!(names(
        &problems_of("", unlabelled_path, &file),
        "crate dependency"
    ));
    let patched = "[workspace]\n[patch.crates-io]\nvstd = { path = \"../vstd\" }\n";
    assert!(names(&problems_of(patched, MANIFEST, &file), "patch"));
    assert_eq!(problems_of("", MANIFEST, &file), Vec::<String>::new());
}

#[test]
fn a_file_list_changes_with_a_trusted_file_or_a_label() {
    let list = |files: &[(&str, &str)]| {
        let sources: Vec<Source> = files
            .iter()
            .map(|(path, text)| Source {
                path: format!("c/{path}"),
                member: "c".to_owned(),
                text: (*text).to_owned(),
            })
            .collect();
        check("", &[("c".to_owned(), MANIFEST.to_owned())], &sources).lists
    };
    let trusted = format!("{TRUSTED}pub fn f() {{}}\n");
    let edited = format!("{TRUSTED}pub fn f() {{ g() }}\n");
    let proven = format!("{PROVEN}pub fn f() {{}}\n");
    let base = list(&[("src/lib.rs", &trusted)]);
    assert_ne!(base, list(&[("src/lib.rs", &edited)]));
    assert_ne!(base, list(&[("src/lib.rs", &proven)]));
    assert!(list(&[("src/lib.rs", "pub fn f() {}\n")]).is_empty());
}

#[test]
fn completion_hook_adapter_is_pinned_to_direct_forwarding() {
    let path = "euhedral-data-structures/src/sync/completion_hook.rs";
    let source = read_source(&workspace().join(path));
    let check_hook = |body: &str| {
        sync_trust_problems(path, &tokens(body))
            .into_iter()
            .map(|(_, problem)| problem)
            .collect::<Vec<_>>()
    };
    assert!(check_hook(&source).is_empty());
    for (from, to) in [
        (
            "registration::Hook::new(Ghost::assume_new())",
            "registration::Hook::new(Ghost(0))",
        ),
        (
            "self.protocol.register(callback, |callback| callback()).0",
            "Err(callback)",
        ),
        (
            "self.protocol\n                .fire(|callback| callback(), verus_exec_expr! { Tracked(None) })\n                .0",
            "false",
        ),
        ("Self::new()", "CompletionHook::new()"),
        (
            "protocol: registration::Hook<Callback>,",
            "protocol: registration::Hook<Callback>, extra: u8,",
        ),
        (
            "impl CompletionHook {",
            "impl CompletionHook { fn extra(&self) {} ",
        ),
        (
            "impl Default for CompletionHook {",
            "fn leaked_helper() { let _ = Tracked::<()>::assume_new(); }\nimpl Default for CompletionHook {",
        ),
    ] {
        assert!(source.contains(from), "anchor missing: {from}");
        let mutated = source.replacen(from, to, 1);
        assert!(
            names(&check_hook(&mutated), "completion hook forwarding"),
            "mutation was not caught: {from} -> {to}"
        );
    }
}

#[test]
fn sync_unsafe_impl_counts_and_drop_delegations_are_pinned() {
    let root = workspace();
    for (relative, expected_count) in [
        ("euhedral-data-structures/src/sync/claim_cell.rs", 3),
        ("euhedral-data-structures/src/sync/mailbox.rs", 2),
        ("euhedral-data-structures/src/sync/owned/trusted.rs", 1),
        ("euhedral-data-structures/src/sync/take_all.rs", 2),
        ("euhedral-data-structures/src/sync/waiters.rs", 0),
    ] {
        let source = read_source(&root.join(relative));
        assert!(
            sync_trust_problems(relative, &tokens(&source)).is_empty(),
            "{relative}"
        );
        let extra = format!("{source}\nunsafe impl Send for Extra {{}}\n");
        let problems: Vec<String> = sync_trust_problems(relative, &tokens(&extra))
            .into_iter()
            .map(|(_, problem)| problem)
            .collect();
        assert!(
            names(&problems, "sync unsafe impls"),
            "extra unsafe impl not caught for {relative} (expected {expected_count})"
        );
    }
    for (relative, anchor, replacement) in [
        (
            "euhedral-data-structures/src/sync/claim_cell.rs",
            "guard::release_parts(",
            "let _ = (",
        ),
        (
            "euhedral-data-structures/src/sync/mailbox.rs",
            "checked::destroy(&mut self.head, ready);",
            "let _ = ready;",
        ),
        (
            "euhedral-data-structures/src/sync/take_all/raw.rs",
            "self.close();",
            "",
        ),
        (
            "euhedral-data-structures/src/sync/waiters.rs",
            "self.release_registration();",
            "",
        ),
    ] {
        let source = read_source(&root.join(relative));
        assert!(
            cleanup_effect_problems(relative, &tokens(&source)).is_empty(),
            "{relative}"
        );
        assert!(source.contains(anchor), "anchor missing in {relative}");
        let mutated = source.replacen(anchor, replacement, 1);
        let problems: Vec<String> = cleanup_effect_problems(relative, &tokens(&mutated))
            .into_iter()
            .map(|(_, problem)| problem)
            .collect();
        assert!(
            names(&problems, "cleanup effects"),
            "mutated Drop not caught for {relative}"
        );
    }
}
