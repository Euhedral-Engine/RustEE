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
#[path = "verus_trust/drain_callbacks.rs"]
mod drain_callbacks;
#[path = "verus_trust/flow_control.rs"]
mod flow_control;
#[path = "verus_trust/frames.rs"]
mod frames;
#[path = "verus_trust/generics.rs"]
mod generics;
#[path = "verus_trust/head_release.rs"]
mod head_release;
#[path = "verus_trust/ingest.rs"]
mod ingest;
#[path = "verus_trust/ingest_queue.rs"]
mod ingest_queue;
#[path = "verus_trust/labels.rs"]
mod labels;
#[path = "verus_trust/lists.rs"]
mod lists;
#[path = "verus_trust/pipeline.rs"]
mod pipeline;
#[path = "verus_trust/pointer.rs"]
mod pointer;
#[path = "verus_trust/prefix_fill.rs"]
mod prefix_fill;
#[path = "verus_trust/role_checkout.rs"]
mod role_checkout;
#[path = "verus_trust/rules.rs"]
mod rules;
#[path = "verus_trust/sha256.rs"]
mod sha256;
#[path = "verus_trust/sink_dispatch.rs"]
mod sink_dispatch;
#[path = "verus_trust/std_bool.rs"]
mod std_bool;
#[path = "verus_trust/tokens.rs"]
mod tokens;
#[path = "verus_trust/workspace.rs"]
mod workspace;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use crates::crate_problems;
use labels::{Label, label};
use lists::{FILE_LIST, render};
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
    "d16eba9dfcd9a90c9c97dcf013183f8ab795d5e386f7e49163632d7b41f640c9";
const CALLBACK_INVOCATIONS: &str =
    "euhedral-data-structures/src/queues/plain_queue/callbacks/invocation.rs";

// The method returns the same accumulator that it extends after every failed epoch scan.
const EPOCH_RETRY_SHA256: &str = "b5852efeb7881ec5a0c067011d066e577bbade0a8454462e22f4330d498c2fb2";

// Preserve the complete retry history and the exact successful attempt on return.
const PUSH_RETRY_SHA256: &str = "297780d03d6dab01c545001707e18a1c14c92081731c5c6e8eb7d3a8b048dea8";

// Preserve admission, retry, and detached fallback custody across the cohort pop loops.
const POP_RETRY_SHA256: &str = "12a8934298130072f63c631c561dd1277aa322b3da85a49ce0ea2054e350cb40";

// Preserve cohort detach retry custody and empty/chain return handling.
const DETACH_RETRY_SHA256: &str =
    "fcc1d22c7552c956c8eb57bdb890118b4be5208a42e7709a23d20c66fa545891";

const COMPACT_POINTER_SOURCE: &str = "euhedral-data-structures/src/queues/chunk.rs";
const COMPACT_POINTER_CONTRACT_SHA256: &str =
    "7889505af42d63bc760d3ee648b4192fa7d12fa15ca0292d407b5eadca3f761f";

// The exact public safety contract supports the compact conversion and borrow boundaries.
fn compact_pointer_contract_is_recorded(source: &str) -> bool {
    const DECLARATION: &str = "pub unsafe trait CompactPointer: Sized {";
    let Some((before, after)) = source.split_once(DECLARATION) else {
        return false;
    };
    if after.contains(DECLARATION) {
        return false;
    }
    let Some((_, docs)) = before.rsplit_once("\n\n") else {
        return false;
    };
    let Some(end) = after.find("\n}\n") else {
        return false;
    };
    let start = before.len() - docs.len();
    let end = before.len() + DECLARATION.len() + end + 2;
    docs.lines().all(|line| line.starts_with("///"))
        && sha256(&source.as_bytes()[start..end]) == COMPACT_POINTER_CONTRACT_SHA256
}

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
        "4ec9b1148e2d989a5fddf12ffdb136313c5683e404e3c24fe30dc1e6524f7568",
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

struct ProofMount {
    host: &'static str,
    client: &'static str,
    module: &'static str,
}

const PROOF_MOUNTS: &[ProofMount] = &[
    ProofMount {
        host: "euhedral-core/src/generics/downstream_slot/publication.rs",
        client: "euhedral-core/src/generics/downstream_slot/verus/order.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/order.rs\"]\npub mod order;",
    },
    ProofMount {
        host: "euhedral-core/src/generics/drain_count/state.rs",
        client: "euhedral-core/src/generics/drain_count/verus/history.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/history.rs\"]\nmod history;",
    },
    ProofMount {
        host: "euhedral-core/src/ingest/single_use/slot.rs",
        client: "euhedral-core/tests/unit/ingest/single_use/dispatch.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"../../../tests/unit/ingest/single_use/dispatch.rs\"]\nmod clients;",
    },
    ProofMount {
        host: "euhedral-core/src/ingest/pipeline_runner/submission.rs",
        client: "euhedral-core/tests/unit/ingest/pipeline_runner/submission.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"../../../tests/unit/ingest/pipeline_runner/submission.rs\"]\nmod clients;",
    },
    ProofMount {
        host: "euhedral-core/src/ingest/queue/transfer.rs",
        client: "euhedral-core/tests/unit/ingest/queue/admission.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"../../../tests/unit/ingest/queue/admission.rs\"]\nmod admission;",
    },
    ProofMount {
        host: "euhedral-core/src/utils/flow_context/mod.rs",
        client: "euhedral-core/src/utils/flow_context/verus/permissions.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/permissions.rs\"]\nmod permissions;",
    },
    ProofMount {
        host: "euhedral-core/src/utils/flow_recorder/mod.rs",
        client: "euhedral-core/src/utils/flow_recorder/verus/state.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/state.rs\"]\nmod state;",
    },
    ProofMount {
        host: "euhedral-core/src/utils/task_pool/gate.rs",
        client: "euhedral-core/src/utils/task_pool/verus/ledger.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/ledger.rs\"]\npub mod ledger;",
    },
    ProofMount {
        host: "euhedral-core/src/utils/task_pool/protocol.rs",
        client: "euhedral-core/src/utils/task_pool/verus/dispatch.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"verus/dispatch.rs\"]\npub mod dispatch;",
    },
    ProofMount {
        host: "euhedral-data-structures/src/queues/core.rs",
        client: "euhedral-data-structures/tests/unit/queues/core/pending.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"../../tests/unit/queues/core/pending.rs\"]\nmod pending;",
    },
    ProofMount {
        host: "euhedral-data-structures/src/queues/partitioned.rs",
        client: "euhedral-data-structures/tests/unit/queues/partitioned/clear.rs",
        module: "#[cfg(verus_keep_ghost)]\n#[path = \"../../tests/unit/queues/partitioned/clear.rs\"]\nmod clear;",
    },
];

#[derive(Clone, Copy)]
struct TestMounts<'a> {
    unit_test_line: Option<usize>,
    proof_path_token: Option<usize>,
    ordinary_proof_paths: &'a BTreeSet<usize>,
}

/// Check the literal as well as the token position because tokenization drops string contents.
fn proof_mount(
    source: &Source,
    body: &[Token],
    sources: &[Source],
    expected: &ProofMount,
) -> Option<usize> {
    if source.path != expected.host || label(&source.text).0 != Label::Proven {
        return None;
    }
    let mut clients = sources.iter().filter(|s| s.path == expected.client);
    let client = clients.next()?;
    if clients.next().is_some() || label(&client.text).0 != Label::Proven {
        return None;
    }
    let mount = tokens(expected.module);
    let start = rules::unconditional_item_start(body, &mount)?;
    let line = body[start].line;
    let exact = source
        .text
        .lines()
        .skip(line - 1)
        .take(3)
        .eq(expected.module.lines());
    if !exact || !rules::unconditional_private_module(body, expected.module) {
        return None;
    }
    let offset = mount.iter().position(|token| token.text == "path")?;
    Some(start + offset)
}

/// Recognize a separate, proven leaf below the host's local `verus/` folder.
fn ordinary_proof_paths(
    source: &Source,
    body: &[Token],
    indexed: &BTreeMap<&str, (&Source, &[Token])>,
) -> BTreeSet<usize> {
    let Some((parent, _)) = source.path.rsplit_once('/') else {
        return BTreeSet::new();
    };
    if !source.path.starts_with(&format!("{}/src/", source.member)) {
        return BTreeSet::new();
    }
    let lines: Vec<_> = source.text.lines().collect();
    body.iter()
        .enumerate()
        .filter(|(_, token)| token.text == "path")
        .filter_map(|(at, token)| {
            let path_line = lines[token.line - 1];
            let relative = path_line.strip_prefix("#[path = \"")?.strip_suffix("\"]")?;
            let module = relative.strip_prefix("verus/")?.strip_suffix(".rs")?;
            let mut chars = module.chars();
            if !tokens::is_ident_start(chars.next()?) || !chars.all(tokens::is_ident_continue) {
                return None;
            }
            let client = format!("{parent}/{relative}");
            let &(client, _) = indexed.get(client.as_str())?;
            if source.member != client.member || label(&client.text).0 != Label::Proven {
                return None;
            }
            let cfg_line = *lines.get(token.line.checked_sub(2)?)?;
            let declaration = *lines.get(token.line)?;
            if cfg_line != "#[cfg(verus_keep_ghost)]"
                || !matches!(declaration, d if d == format!("mod {module};")
                    || d == format!("pub mod {module};")
                    || d == format!("pub(crate) mod {module};")
                    || d == format!("pub(super) mod {module};"))
            {
                return None;
            }
            let mount = format!("{cfg_line}\n{path_line}\n{declaration}");
            let mount_tokens = tokens(&mount);
            let start = rules::unconditional_item_start(body, &mount_tokens)?;
            let path_offset = mount_tokens.iter().position(|token| token.text == "path")?;
            (start + path_offset == at && rules::unconditional_private_module(body, &mount))
                .then_some(at)
        })
        .collect()
}

/// Checks `sources` against their labels and the manifests (`manifests`: (member, text) for every member) against the
/// crate rule, and renders the file lists.
fn check(root_manifest: &str, manifests: &[(String, String)], sources: &[Source]) -> Checked {
    let tokenized: Vec<Vec<Token>> = sources.iter().map(|s| tokens(&s.text)).collect();
    let indexed: BTreeMap<_, _> = sources
        .iter()
        .zip(&tokenized)
        .map(|(source, body)| (source.path.as_str(), (source, body.as_slice())))
        .collect();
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
        lines.extend(prefix_fill::prefix_fill_source_problems(
            &source.path,
            &source.text,
            tokens,
        ));
        lines.extend(sync_trust_problems(&source.path, tokens));
        let proof_path_token = PROOF_MOUNTS
            .iter()
            .find(|expected| source.path == expected.host)
            .and_then(|expected| {
                let mount = proof_mount(source, tokens, sources, expected);
                if mount.is_none() {
                    lines.push((
                        1,
                        format!(
                            "proof client {} must be mounted exactly once with its proven label",
                            expected.client
                        ),
                    ));
                }
                mount
            });
        match found {
            Label::Proven => lines.extend(proven_problems(
                &source.path,
                tokens,
                is_ghost_only(&source.path, &ghost),
                !source.path.starts_with(VSTD_EXEMPT),
                Some(TestMounts {
                    unit_test_line: unit_test_mount(source),
                    proof_path_token,
                    ordinary_proof_paths: &ordinary_proof_paths(source, tokens, &indexed),
                }),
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
        if source.path == COMPACT_POINTER_SOURCE
            && !compact_pointer_contract_is_recorded(&source.text)
        {
            lines.push((
                1,
                "compact pointer conversions: the public safety contract differs from its pin"
                    .to_owned(),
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
    if members.contains("euhedral-core") {
        problems.extend(flow_control::problems(sources));
        problems.extend(frames::problems(sources));
        problems.extend(generics::problems(sources));
        problems.extend(ingest::problems(sources));
        problems.extend(ingest_queue::problems(sources));
        problems.extend(pipeline::problems(sources));
    }
    problems.extend(role_checkout::problems(sources, &tokenized));
    let workspace_members: BTreeSet<_> = workspace::members(root_manifest).into_iter().collect();
    for (member, files) in &labelled {
        let manifest = manifests.iter().find(|(name, _)| name == member).unwrap();
        let Some(root) = workspace::library_root(member, &manifest.1) else {
            problems.push(format!("{member}/Cargo.toml: unsupported library root"));
            continue;
        };
        if !workspace_members.contains(member) && !indexed.contains_key(root.as_str()) {
            continue;
        }
        let (proof, native) = match (
            workspace::module_reachability(&root, &indexed, true),
            workspace::module_reachability(&root, &indexed, false),
        ) {
            (Ok(proof), Ok(native)) => (proof, native),
            (Err(problem), _) | (_, Err(problem)) => {
                problems.push(problem);
                continue;
            }
        };
        for &(source, kind) in files {
            if !proof.contains(&source.path)
                && (kind == Label::Proven || !native.contains(&source.path))
            {
                problems.push(format!(
                    "{}:1: labelled file is disconnected from the crate's release builds",
                    source.path
                ));
            }
            if kind == Label::Proven
                && native.contains(&source.path)
                && is_ghost_only(&source.path, &ghost)
                && !matches!(
                    source.path.as_str(),
                    "euhedral-core/src/flow_control/verus/edge_publication.rs"
                        | "euhedral-data-structures/src/pool/verus/mod.rs"
                )
            {
                problems.push(format!(
                    "{}:1: Verus-only source is mounted in the native build",
                    source.path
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
        ("box_lease.rs", &["allocate"]),
        ("sync/mailbox/boxes.rs", &["dispose"]),
        ("sync/mailbox/checked.rs", &["replace", "take", "destroy"]),
        (
            "../tests/unit/sync/mailbox/publication.rs",
            &["check_value_handoffs", "check_zst_handoffs"],
        ),
        ("sync/mailbox/protocol.rs", &["publish_stop"]),
        ("sync/take_all/raw.rs", &["borrow_link"]),
        ("sync/take_all/checked.rs", &["next_owned", "push"]),
        (
            "../tests/unit/sync/take_all/ownership.rs",
            &["check_handoff"],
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
    let Checked { problems, lists } = check(&root_manifest, &manifests, &sources);
    let update = std::env::var_os("VERUS_FILES_UPDATE").is_some_and(|v| v == "1");
    if update {
        assert!(problems.is_empty(), "{}", problems.join("\n"));
    }
    let mut stale = Vec::new();
    for (member, _) in &manifests {
        let path = workspace().join(member).join(FILE_LIST);
        let committed = match fs::read_to_string(&path) {
            Ok(text) => Some(text.replace("\r\n", "\n")),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => panic!("could not read {}: {error}", path.display()),
        };
        let wanted = lists.get(member);
        if committed.as_ref() != wanted {
            if !update {
                stale.push(format!("{member}/{FILE_LIST}"));
            } else if let Some(text) = wanted {
                fs::write(&path, text).unwrap();
            } else {
                fs::remove_file(&path).unwrap();
            }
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

#[test]
fn proof_clients_keep_their_reviewed_mounts() {
    for expected in PROOF_MOUNTS {
        check_proof_mount(expected);
    }
}

fn check_proof_mount(expected: &ProofMount) {
    let module = expected.module;
    let declaration = module.lines().last().unwrap();
    let filename = expected.client.rsplit('/').next().unwrap();
    let checked = |path: &str, body: &str, client: Option<&str>| {
        let member = "euhedral-data-structures".to_owned();
        let mut sources = vec![Source {
            path: path.to_owned(),
            member: member.clone(),
            text: format!("{PROVEN}{body}"),
        }];
        if let Some(text) = client {
            sources.push(Source {
                path: expected.client.to_owned(),
                member: member.clone(),
                text: text.to_owned(),
            });
        }
        check("", &[(member, MANIFEST.to_owned())], &sources).problems
    };
    let clean = checked(expected.host, module, Some(PROVEN));
    assert!(
        !names(&clean, "proof client") && !names(&clean, "other source"),
        "{clean:?}"
    );
    let visibility = declaration
        .strip_prefix("pub ")
        .map_or_else(|| format!("pub {declaration}"), str::to_owned);
    for changed in [
        module.replace(declaration, "mod renamed;"),
        module.replace(declaration, &visibility),
        module.replace(filename, "other.rs"),
        module.replace(filename, &format!("subdir/{filename}")),
        module.replace("verus_keep_ghost", "test"),
        module.replace("#[cfg(verus_keep_ghost)]\n", ""),
        format!("mod inner {{\n{module}\n}}"),
        format!("{module}\n{module}"),
        String::new(),
    ] {
        let problems = checked(expected.host, &changed, Some(PROVEN));
        assert!(names(&problems, "proof client"), "{changed}: {problems:?}");
    }
    for client in [None, Some(TRUSTED), Some("")] {
        assert!(names(
            &checked(expected.host, module, client),
            "proof client"
        ));
    }
    assert!(names(
        &checked(
            "euhedral-data-structures/src/queues/other.rs",
            module,
            Some(PROVEN)
        ),
        "other source"
    ));
}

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
fn only_mp_reserve_may_omit_its_decreases_clause() {
    let path = rules::MP_RESERVE;
    let reserve = "impl<T, S: SlotStorage<T>> Core<T, S> { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::queues) unsafe fn mp_reserve<const SINGLE: bool>(&self, wanted: i64) { #[cfg_attr(verus_keep_ghost, verus_spec(invariant true))] loop {} } }";
    let widened = reserve.replace("pub(in crate::queues)", "pub(crate)");
    assert!(names(&check_retry(path, &widened), "unchecked code"));
    let reserve_issues = check_retry(path, reserve);
    assert!(
        !names(&reserve_issues, "unchecked code") && !names(&reserve_issues, "build switch"),
        "{reserve_issues:?}"
    );
    let fill = "impl<T, S: SlotStorage<T>> Core<T, S> { pub(in crate::queues) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize { #[cfg_attr(verus_keep_ghost, verus_spec(invariant true, decreases incoming.len() - drain.cursor()))] while drain.remaining() > 0 {} 0 } }";
    let fill_issues = check_retry(path, fill);
    assert!(
        !names(&fill_issues, "unchecked code") && !names(&fill_issues, "build switch"),
        "{fill_issues:?}"
    );
    for forbidden in [
        "impl<T, S: SlotStorage<T>> Core<T, S> { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::queues) unsafe fn mp_fill(&self, items: &mut Vec<T>) -> usize { 0 } }",
        "impl<T, S: SlotStorage<T>> Core<T, S> { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] pub(in crate::queues) unsafe fn mp_offer(&self, item: T) -> Result<(), T> { Ok(()) } }",
        "impl<T, S: SlotStorage<T>> Core<T, S> { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] fn mp_try_claim_branch<const SINGLE: bool>(&self) {} }",
        "impl<T, S: SlotStorage<T>> Core<T, S> { #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)] fn mp_try_renew_or_refuse(&self) {} }",
    ] {
        assert!(
            names(&check_retry(path, forbidden), "unchecked code"),
            "expected rejection for: {forbidden}"
        );
    }
    assert!(names(
        &check_retry("euhedral-data-structures/src/queues/core.rs", reserve),
        "unchecked code"
    ));
    let missing_decreases = fill.replace(", decreases incoming.len() - drain.cursor()", "");
    assert!(names(
        &check_retry(path, &missing_decreases),
        "build switch"
    ));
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
    let source = read_source(&workspace().join(settle_path));
    let settle = source.strip_prefix(PROVEN).unwrap();
    assert!(settle.contains("fn drain_walk"));
    assert!(settle.contains("fn unwind_walk"));
    assert!(check_retry(settle_path, settle).is_empty());
    for wrong in [
        settle.replace("fn drain_walk", "fn other_walk"),
        settle.replace("fn unwind_walk", "fn other_walk"),
        settle.replace("*next != EMPTY_INDEX", "*next != 0"),
        settle.replace("while *next != EMPTY_INDEX", "loop"),
        settle.replace("invariant\n", "assume(false), invariant\n"),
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
        retry.replace(
            "prefix = self.record_delay(head, prefix, attempt.delay.tracked_unwrap());",
            "",
        ),
        retry.replace(
            "self.record_delay(head, prefix,",
            "self.record_delay(head, original,",
        ),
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
        retry.replace("attempts: history", "attempts: no_delays()"),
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
        retry.replace("losses, observed, before", "Map::empty(), observed, before"),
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
        allocation.replace("Some(result.0.revision)", "None"),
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
fn size_class_drain_forwards_each_returned_value_once() {
    let root = workspace();
    for (file, operation, call) in [
        (
            "dispatch",
            "drain_class",
            "self.drain_walk(&mut guard.next, f);",
        ),
        ("settle", "drain_walk", "deliver(&mut f, value);"),
        ("settle", "deliver", "callback(value);"),
    ] {
        let path = format!("euhedral-data-structures/src/pool/size_class_pool/{file}.rs");
        let source = read_source(&root.join(&path));
        let check = |text: &str| pool_effect_problems(&path, &tokens(text));
        assert!(check(&source).is_empty());
        assert_eq!(source.matches(call).count(), 1);
        for replacement in [String::new(), call.repeat(2), "callback(0);".to_owned()] {
            let changed = source.replacen(call, &replacement, 1);
            assert!(
                check(&changed)
                    .iter()
                    .any(|(_, reason)| reason.contains(operation))
            );
        }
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
fn no_proven_file_may_require_false() {
    assert!(names(
        &proven_file("#[verus_spec(requires false)]\nfn f() {}\n"),
        "unreachable scope"
    ));
    for hidden in [
        "#[verus_spec(requires x > 0, false)]\nfn f() {}\n",
        "#[verus_spec(requires (false))]\nfn f() {}\n",
        "#[verus_spec(requires x > 0,\n    ((false)),\n  ensures true)]\nfn f() {}\n",
        "#[verus_spec(requires ({ x }), false)]\nfn f() {}\n",
        "#[verus_spec(requires a matches Some(x) ==> { x > 0 }, false)]\nfn f() {}\n",
        "#[verus_spec(requires if c { a } else { b }, false)]\nfn f() {}\n",
        "#[verus_spec(requires &&& a\n    &&& false)]\nfn f() {}\n",
        "#[verus_spec(requires a && false)]\nfn f() {}\n",
        "#[verus_spec(requires a && (b &&& (false)))]\nfn f() {}\n",
        "#[verus_spec(requires !true)]\nfn f() {}\n",
        "#[verus_spec(requires &&& a ==> b\n    &&& false)]\nfn f() {}\n",
        "#[verus_spec(requires &&& false\n    &&& a || b)]\nfn f() {}\n",
        "fn f() requires x > 0, false, { body }\n",
        "#[verus_spec(requires ({ let k = 1; &&& a\n    &&& false }), b)]\nfn f() {}\n",
        "#[verus_spec(requires a, ({ let k = 1; false }))]\nfn f() {}\n",
    ] {
        assert!(names(&proven_file(hidden), "unreachable scope"), "{hidden}");
    }
    for honest in [
        "#[verus_spec(requires x > 0, !false)]\nfn f() {}\n",
        "#[verus_spec(requires f::<A, false, B>(x))]\nfn f() {}\n",
        "#[verus_spec(requires a ==> false)]\nfn f() {}\n",
        "#[verus_spec(requires a ==> b && false)]\nfn f() {}\n",
        "#[verus_spec(requires a || false)]\nfn f() {}\n",
        "#[verus_spec(requires &&& a\n    &&& b ==> c && false)]\nfn f() {}\n",
        "#[verus_spec(requires a == false, b)]\nfn f() {}\n",
        "fn f() requires x > 0, { false }\n",
        "fn f() requires x > 0 { false }\n",
        "#[verus_spec(requires ({ let k = 1; false; a }))]\nfn f() {}\n",
        "#[verus_spec(requires ({ let k = 1; &&& a\n    &&& b ==> false }))]\nfn f() {}\n",
    ] {
        assert_eq!(proven_file(honest), Vec::<String>::new(), "{honest}");
    }
    let path = "euhedral-data-structures/src/queues/core/assembly/slot_selection.rs";
    let check_scope = |body: &str| {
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
    let follower = "#[verus_spec(requires false, opens_invariants any)]\nunsafe fn follow_selected_link() {}\n";
    assert!(names(&check_scope(follower), "unreachable scope"));
    let other = follower.replace("follow_selected_link", "sc_slot");
    assert!(names(&check_scope(&other), "unreachable scope"));
}

#[test]
fn only_single_consumer_clear_can_omit_a_decreases_clause_in_spsc() {
    let path = "euhedral-data-structures/src/queues/queue/spsc.rs";
    let check_spsc = |body: &str| {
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
    let valid = "#[verus_verify]\nimpl<T, S: SlotStorage<T>> Consumer<T, Single, S> {\n#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]\n#[verus_spec(opens_invariants any)]\npub fn clear(&mut self) {}\n}\n";
    assert_eq!(check_spsc(valid), Vec::<String>::new());
    let wrong_method = valid.replace("pub fn clear", "pub fn poll");
    assert!(names(&check_spsc(&wrong_method), "unchecked code"));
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
    for (path, owner, name, signature) in [
        (
            "queues/partition_traversal.rs",
            "pub(crate) trait PartitionDrain",
            "future_partitions",
            "spec fn future_partitions(&self) -> Seq<Self::Partition>;",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>
                PartitionDrain for SingleDrainContext<'a, T, S, C, F, D>",
            "future_partitions",
            "closed spec fn future_partitions(&self) -> Seq<Self::Partition> { Seq::empty() }",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>
                PartitionDrain for MultiDrainContext<'a, T, S, C, F>",
            "future_partitions",
            "closed spec fn future_partitions(&self) -> Seq<Self::Partition> { Seq::empty() }",
        ),
        (
            "queues/partition_traversal.rs",
            "pub(crate) trait PartitionDrain",
            "ready",
            "spec fn ready(&self) -> bool;",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>
                PartitionDrain for SingleDrainContext<'a, T, S, C, F, D>",
            "ready",
            "closed spec fn ready(&self) -> bool { true }",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>
                PartitionDrain for MultiDrainContext<'a, T, S, C, F>",
            "ready",
            "closed spec fn ready(&self) -> bool { true }",
        ),
        (
            "queues/partitioned/drains.rs",
            "",
            "callbacks_ready",
            "pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(
                consume: C, stop: Option<F>,
            ) -> bool { true }",
        ),
        (
            "queues/partition_traversal.rs",
            "pub(crate) trait PartitionDrain",
            "recorded",
            "spec fn recorded(&self, visits: Seq<(usize, PartitionEvent<Self::Partition>)>) -> bool;",
        ),
        (
            "queues/partitioned/drains.rs",
            "",
            "all_delivered",
            "pub open spec fn all_delivered<T, S: SlotStorage<T>, C: FnMut(T)>(
                batches: Batches<T, S>, consume: C,
            ) -> bool { true }",
        ),
        (
            "queues/partitioned/drains.rs",
            "",
            "batch_callbacks",
            "pub open spec fn batch_callbacks<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
                batches: Batches<T, S>, consume: C, stop: Option<F>,
            ) -> bool { true }",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>
                PartitionDrain for SingleDrainContext<'a, T, S, C, F, D>",
            "recorded",
            "closed spec fn recorded(&self, visits: Visits<Self::Partition>) -> bool { true }",
        ),
        (
            "queues/partitioned/drains.rs",
            "impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>
                PartitionDrain for MultiDrainContext<'a, T, S, C, F>",
            "recorded",
            "closed spec fn recorded(&self, visits: Visits<Self::Partition>) -> bool { true }",
        ),
        (
            "queues/verus/partitioned.rs",
            "impl<T, S: SlotStorage<T>> PartitionBatch<T, S>",
            "delivered",
            "pub open spec fn delivered<C: FnMut(T)>(&self, consume: C) -> bool { true }",
        ),
        (
            "queues/verus/partitioned.rs",
            "impl<T, S: SlotStorage<T>> PartitionBatch<T, S>",
            "tested",
            "pub open spec fn tested<F: FnMut(&T) -> bool>(&self, stop: Option<F>) -> bool { true }",
        ),
        (
            "queues/queue/role_types/single_consumer.rs",
            "impl<T, F, G: FnMut(&T) -> bool> SpscDrainTrace<T, F, G>",
            "checked_prefix",
            "pub open spec fn checked_prefix(&self, stop: G, count: u64) -> bool { true }",
        ),
    ] {
        let item = format!("#[verifier::prophetic] {signature}");
        let wrap = |body: &str| {
            if owner.is_empty() {
                format!("verus! {{ {body} }}")
            } else {
                format!("verus! {{ {owner} {{ {body} }} }}")
            }
        };
        let declaration = wrap(&item);
        let valid = check_source(path, &declaration);
        assert!(valid.is_empty(), "{declaration}: {valid:?}");
        for invalid in [
            declaration.replace(name, "unlisted"),
            declaration.replace("spec fn", "fn"),
            declaration.replace("spec fn", "proof fn"),
            declaration.replace("#[verifier", "#![verifier"),
            declaration.replace("-> bool", "-> u64").replace("-> Seq<Self::Partition>", "-> u64"),
            format!("verus! {{ impl Other {{ {item} }} }}"),
            wrap(&format!("fn enclosing() {{ {item} }}")),
            wrap(&format!("{item} {item}")),
            wrap(&format!("#[verifier::prophetic] spec fn {name}() -> bool {{ true }}")),
        ] {
            assert!(
                names(&check_source(path, &invalid), "unchecked code"),
                "{invalid}"
            );
        }
        if !owner.is_empty() {
            assert!(names(
                &check_source(path, &format!("verus! {{ {item} }}")),
                "unchecked code"
            ));
        }
        assert!(names(
            &check_source("queues/other.rs", &declaration),
            "unchecked code"
        ));
        if signature.contains("{ true }") {
            let assumption = declaration.replace("{ true }", "{ assume(false); true }");
            assert!(names(&check_source(path, &assumption), "assumption"));
        }
    }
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

    let mp_reserve = "euhedral-data-structures/src/queues/core/mp_reserve.rs";
    let mp_claim = "#[verifier::exec_allows_no_decreases_clause] pub(in crate::queues) fn mp_claim_bounded_loop() {}";
    assert!(!names(&check_retry(mp_reserve, mp_claim), "unchecked code"));
    assert!(names(
        &check_retry(
            mp_reserve,
            &mp_claim.replace("mp_claim_bounded_loop", "other")
        ),
        "unchecked code",
    ));
    assert!(names(&check_retry(path, mp_claim), "unchecked code"));

    let mpmc_ops = "euhedral-data-structures/src/queues/queue/role_types/mpmc_ops.rs";
    let clear_mc =
        "#[verifier::exec_allows_no_decreases_clause] pub(crate) fn clear_bounded_single() {}";
    assert!(!names(&check_retry(mpmc_ops, clear_mc), "unchecked code"));
    assert!(names(
        &check_retry(
            mpmc_ops,
            &clear_mc.replace("clear_bounded_single", "poll_bounded")
        ),
        "unchecked code",
    ));

    let spsc_drain = "euhedral-data-structures/src/queues/queue/role_types/spsc_drain.rs";
    let clear_sc = "#[verifier::exec_allows_no_decreases_clause] pub(crate) fn clear_bounded() {}";
    assert!(!names(&check_retry(spsc_drain, clear_sc), "unchecked code"));
    assert!(names(
        &check_retry(
            spsc_drain,
            &clear_sc.replace("clear_bounded", "drain_bounded_into")
        ),
        "unchecked code",
    ));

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
    let retry = read_source(&workspace().join(path));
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
        let source = read_source(&workspace().join(&path));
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
    let owner = read_source(&workspace().join(path));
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
    let source = read_source(&workspace().join(path));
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
    assert_eq!(pool_effect_problems(path, &tokens(&disabled)).len(), 5);
}

#[test]
fn both_object_pool_defaults_always_delegate_to_the_verified_constructor() {
    let path = "euhedral-data-structures/src/pool/mod.rs";
    let source = read_source(&workspace().join(path));
    assert!(pool_effect_problems(path, &tokens(&source)).is_empty());
    for owner in ["SinglePool", "SharedPool"] {
        let implementation = format!(
            "impl<T> Default for {owner}<T> {{\n    fn default() -> Self {{\n        Self::new()\n    }}\n}}"
        );
        assert_eq!(source.matches(&implementation).count(), 1);
        for replacement in [
            String::new(),
            implementation.replace("Self::new()", "Self::with_capacity(1)"),
            format!("{implementation}\n{implementation}"),
            format!("#[cfg(debug_assertions)]\n{implementation}"),
            format!("#[cfg_attr(debug_assertions, cfg(any()))]\n{implementation}"),
            format!("const _: () = {{ {implementation} }};"),
            format!("macro_rules! disabled {{ () => {{ {implementation} }}; }}"),
        ] {
            let problems = pool_effect_problems(
                path,
                &tokens(&source.replace(&implementation, &replacement)),
            );
            assert_eq!(problems.len(), 1, "{owner}: {replacement}");
            assert!(problems[0].1.contains(&format!("{owner}::default")));
        }
    }
}

#[test]
fn object_pool_checkout_audit_checks_factory_and_poll_dispatch() {
    let path = "euhedral-data-structures/src/pool/object.rs";
    let source = read_source(&workspace().join(path));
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
    let poll = "verus_exec_expr!(poll(
            &self.consumer,
            &self.access,
            Tracked(read),
            Tracked(extra),
            Tracked(idle)
        ))";
    assert_eq!(source.matches(poll).count(), 1);
    let failures =
        check(&source.replace(poll, "(None, Ghost(None), Tracked(None), Tracked(None))"));
    assert_eq!(failures.len(), 1);
    assert!(failures[0].1.contains("SharedPool<T>") && failures[0].1.contains("take"));
}

#[test]
fn object_pool_boundary_forwards_the_acceptance_and_disposal_receipts() {
    let path = "euhedral-data-structures/src/pool/queue_boundary.rs";
    let source = read_source(&workspace().join(path));
    let check = |body: &str| pool_effect_problems(path, &tokens(body));
    assert!(check(&source).is_empty());
    for (original, replacement, method) in [
        (
            "(result, Ghost(observed), remaining, Tracked(transfer))",
            "(result, Ghost(observed), remaining, Tracked(None))",
            "offer",
        ),
        (
            "(result, Ghost(observed), remaining, Tracked(transfer))",
            "(Ok(()), Ghost(observed), remaining, Tracked(transfer))",
            "offer",
        ),
        (
            "    (item, observed, owned, next_idle)\n",
            "    (None, observed, owned, next_idle)\n",
            "poll",
        ),
        (
            "    (observed, retired)\n",
            "    (observed, Tracked(Seq::tracked_empty()))\n",
            "clear_single",
        ),
        (
            "(cleared, Ghost(observed), batch, retired)",
            "(cleared, Ghost(observed), batch, Tracked(Seq::tracked_empty()))",
            "clear_shared_batch",
        ),
    ] {
        let source = source.replace("\r\n", "\n");
        let modified = source.replace(original, replacement);
        assert_ne!(source, modified);
        let failures = check(&modified);
        assert_eq!(failures.len(), 1, "{method}");
        assert!(failures[0].1.contains(method));
    }
}

#[test]
fn object_pool_recycler_audit_checks_upgrade_and_admission() {
    let path = "euhedral-data-structures/src/pool/recycler.rs";
    let source = read_source(&workspace().join(path));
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
            "chunk/trusted_drop.rs",
            &[
                "impl<T, S: SlotStorage<T>> Drop for Chunk<T, S>",
                "impl<T, S: SlotStorage<T>> Drop for ChunkPool<T, S>",
            ][..],
        ),
        (
            "core/trusted_drop.rs",
            &[
                "impl<T, S: SlotStorage<T>> Drop for Core<T, S>",
                "impl Drop for BoundedHeadCommit<'_>",
                "impl Drop for HeadCommit<'_>",
            ][..],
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
        let source = read_source(&workspace().join(&path));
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
fn chunk_reuse_audit_checks_each_native_dispatch_path() {
    let (_, _, sources) = read_workspace();
    let source = |path: &str| {
        sources
            .iter()
            .find(|source| source.path == format!("euhedral-data-structures/src/queues/{path}"))
            .unwrap()
    };
    for (file, original, replacement, diagnostic) in [
        (
            "chunk/trusted_drop.rs",
            "pub(super) mod access;",
            "#[cfg(any())] pub(super) mod access;",
            "checked native access",
        ),
        (
            "chunk/ring.rs",
            "let _dropped = drop_value(chunk);",
            "std::mem::forget(chunk);",
            "chunk reuse ring: push",
        ),
        (
            "chunk/ring.rs",
            "cell.stage(raw)",
            "cell.stage(std::ptr::null_mut())",
            "chunk reuse ring: push",
        ),
        (
            "chunk/ring.rs",
            "let chunk = unsafe {",
            "let chunk = unsafe { let raw = std::ptr::null_mut();",
            "chunk reuse ring: pop",
        ),
        (
            "chunk.rs",
            "self.ring.len(self.max)",
            "0",
            "chunk reuse dispatch: len",
        ),
        (
            "chunk/ring.rs",
            "padded_get(&self.head).observe::<T>()",
            "padded_get(&self.tail).observe::<T>()",
            "chunk reuse ring: len_from_tail_sample",
        ),
        (
            "chunk/ring.rs",
            "self.len_from_tail_sample(max, tail)",
            "self.len_from_tail_sample(max, 0)",
            "chunk reuse ring: len",
        ),
        (
            "chunk/access.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point))",
            "self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(&cursor.point))",
            "chunk reuse observation must acquire its cursor once",
        ),
        (
            "chunk/access.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point))",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point));\n\
             self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point))",
            "chunk reuse observation must acquire its cursor once",
        ),
        (
            "chunk/trusted_drop.rs",
            "self.ring.destroy(self.ring_mask);",
            "",
            "Drop for ChunkPool",
        ),
        (
            "chunk/ring.rs",
            "let index = cell_index(at, mask);",
            "let index = cell_index(tail, mask);",
            "chunk reuse ring: destroy must execute",
        ),
        (
            "chunk/ring.rs",
            "self.destroy_entry(index);",
            "",
            "chunk reuse ring: destroy must execute",
        ),
        (
            "chunk/ring.rs",
            "self.destroy_entry(index);",
            "#[cfg(verus_keep_ghost)] self.destroy_entry(index);",
            "chunk reuse ring: destroy must execute",
        ),
        (
            "chunk/ring.rs",
            "at = at.wrapping_add(1);",
            "at = at.wrapping_sub(1);",
            "chunk reuse ring: destroy must execute",
        ),
        (
            "chunk/ring.rs",
            "drop_value(unsafe {",
            "std::mem::forget(unsafe {",
            "chunk reuse ring: destroy_entry",
        ),
        (
            "chunk/access.rs",
            "box_lease::into_box(raw,",
            "box_lease::into_box(raw.wrapping_add(1),",
            "recover must execute",
        ),
    ] {
        let actual = source(file);
        assert!(cleanup_effect_problems(&actual.path, &tokens(&actual.text)).is_empty());
        assert_eq!(
            actual.text.matches(original).count(),
            1,
            "{file}: {original}"
        );
        let mutant = actual.text.replacen(original, replacement, 1);
        let problems = cleanup_effect_problems(&actual.path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{file}: {problems:?}");
        assert!(problems[0].1.contains(diagnostic), "{file}: {problems:?}");
    }
}

#[test]
fn multi_consumer_operations_keep_the_lock_through_the_callback() {
    let (_, _, sources) = read_workspace();
    for (file, original, replacement, diagnostic) in [
        (
            "core.rs",
            "let value = use_lock();\n            let _released = consumer_lock::finish_consumer_lock(lock);",
            "let _released = consumer_lock::finish_consumer_lock(lock);\n            let value = use_lock();",
            "queue consumer lock scope: with_consumer_lock",
        ),
        (
            "core/trusted_drop.rs",
            "self.release();",
            "let _ = self;",
            "queue consumer lock scope: Drop must release",
        ),
        (
            "queue.rs",
            "mod mpmc;",
            "#[path = \"queue/elsewhere.rs\"] mod mpmc;",
            "queue consumer lock scope: queue must mount its audited mpmc module",
        ),
        (
            "queue.rs",
            "mod mpmc;",
            "#[path = \"queue/elsewhere.rs\"] pub(super) mod mpmc;",
            "queue consumer lock scope: queue must mount its audited mpmc module",
        ),
        (
            "queue.rs",
            "mod mpmc;",
            "#[cfg(any())] mod mpmc;",
            "queue consumer lock scope: queue must mount its audited mpmc module",
        ),
        (
            "queue/mpmc.rs",
            "self.drain_while(consume, never_stop, limit)",
            "self.drain_while(consume, never_stop, 0)",
            "queue consumer lock scope: drain must execute",
        ),
        (
            "queue/mpmc.rs",
            "self.drain(consume, u64::MAX)",
            "self.drain(consume, 0)",
            "queue consumer lock scope: drain_all",
        ),
        (
            "queue/mpmc.rs",
            "let done = drained >= batch;",
            "let done = true;",
            "queue consumer lock scope: drain_while_batch",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let actual = sources.iter().find(|source| source.path == path).unwrap();
        assert!(cleanup_effect_problems(&actual.path, &tokens(&actual.text)).is_empty());
        assert_eq!(actual.text.matches(original).count(), 1, "{file}");
        let mutant = actual.text.replacen(original, replacement, 1);
        let problems = cleanup_effect_problems(&actual.path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{file}: {problems:?}");
        assert!(problems[0].1.contains(diagnostic), "{file}: {problems:?}");
    }
}

#[test]
fn chunk_rotation_uses_the_published_successor_before_recycling() {
    let (_, _, sources) = read_workspace();
    for (file, original, replacement, diagnostic) in [
        (
            "core.rs",
            "mod storage;",
            "#[path = \"core/elsewhere.rs\"] mod storage;",
            "queue core must use its audited storage module",
        ),
        (
            "core.rs",
            "mod storage;",
            "#[path = \"core/elsewhere.rs\"] pub(super) mod storage;",
            "queue core must use its audited storage module",
        ),
        (
            "core.rs",
            "pub(super) mod assembly;",
            "#[path = \"core/elsewhere.rs\"] pub(super) mod assembly;",
            "queue core must use its audited assembly module",
        ),
        (
            "core/assembly.rs",
            "mod growing_handoff;",
            "#[path = \"assembly/elsewhere.rs\"] mod growing_handoff;",
            "queue core must use its audited growing handoff module",
        ),
        (
            "core/assembly.rs",
            "mod growing_handoff;",
            "#[path = \"assembly/elsewhere.rs\"] pub(super) mod growing_handoff;",
            "queue core must use its audited growing handoff module",
        ),
        (
            "chunk.rs",
            "let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);",
            "let marker = ptr::null_mut::<u8>().with_addr(2);",
            "chunk LINK handoff: link_slot",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "unsafe fn sc_advance_chunk(",
            "fn sc_advance_chunk(",
            "chunk successor dispatch: sc_advance_chunk must be unsafe",
        ),
        (
            "chunk/link_clear.rs",
            "self.store(EMPTY, Ordering::Relaxed);",
            "self.store(EMPTY, Ordering::Release);",
            "native chunk LINK clearance: clear_link",
        ),
        (
            "chunk/link_clear.rs",
            "self.store(ptr::null_mut(), Ordering::Relaxed);",
            "self.store(ptr::null_mut(), Ordering::Release);",
            "native chunk LINK clearance: clear_link",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "slot.clear_followed_link(Tracked(tag), Tracked(view), Ghost(followed.link_receipt()))",
            "slot.clear_link()",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/storage/boundary.rs",
            "unsafe fn advance_chunk_boundary(",
            "fn advance_chunk_boundary(",
            "consumer boundary: advance_chunk_boundary must be unsafe",
        ),
        (
            "core/storage/boundary.rs",
            "unsafe fn publish_successor_entry(",
            "fn publish_successor_entry(",
            "consumer boundary: publish_successor_entry must be unsafe",
        ),
        (
            "core/storage/boundary.rs",
            "chunk.entry_marker().publish();",
            "",
            "consumer boundary: publish_successor_entry",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "padded_get(&self.consumer).publish_successor_entry(next);",
            "unsafe { &*next }.consumer_entered.publish();",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/storage.rs",
            "mod boundary;",
            "#[path = \"storage/elsewhere.rs\"] mod boundary;",
            "consumer boundary must use its audited source module",
        ),
        (
            "core/storage.rs",
            "mod boundary;",
            "#[path = \"storage/elsewhere.rs\"] pub(super) mod boundary;",
            "consumer boundary must use its audited source module",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "padded_get(&self.consumer).advance_chunk_boundary(next, head);",
            "unsafe { self.consumer.write_chunk(next) }; self.consumer.head.publish_boundary(head);",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "Ghost(self.head_counter().loc()) => (Ghost(transfer), Tracked(dropped)) }\n            padded_get(&self.shared).pool.return_retired(chunk_ptr);",
            "Ghost(self.head_counter().loc()) => (Ghost(transfer), Tracked(dropped)) }\n            self.shared.pool.push(unsafe { Box::from_raw(chunk_ptr) });",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "Ghost(false), Ghost(slots_len), Ghost(head_loc)\n                => (Ghost(transfer), Tracked(dropped))\n            }\n            padded_get(&self.shared).pool.return_retired(chunk_ptr);",
            "Ghost(false), Ghost(slots_len), Ghost(head_loc)\n                => (Ghost(transfer), Tracked(dropped))\n            }\n            self.shared.pool.push(unsafe { Box::from_raw(chunk_ptr) });",
            "chunk successor dispatch: sc_advance_chunk_spsc",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "Ghost(is_mp), Ghost(slots_len), Ghost(head_loc)\n                => (Ghost(transfer), Tracked(dropped))\n            }\n            padded_get(&self.shared).pool.return_retired(chunk_ptr);",
            "Ghost(is_mp), Ghost(slots_len), Ghost(head_loc)\n                => (Ghost(transfer), Tracked(dropped))\n            }\n            self.shared.pool.push(unsafe { Box::from_raw(chunk_ptr) });",
            "chunk successor dispatch: sc_advance_chunk_unified",
        ),
        (
            "chunk/assembly.rs",
            "mod recycling;",
            "#[path = \"recycling_elsewhere.rs\"] pub(super) mod recycling;",
            "chunk reuse must use its audited return module",
        ),
        (
            "chunk/assembly/recycling.rs",
            "unsafe fn return_retired(",
            "fn return_retired(",
            "chunk reuse: return_retired must be unsafe",
        ),
        (
            "chunk/assembly/recycling.rs",
            "self.push(chunk);",
            "drop(chunk);",
            "chunk reuse return: return_retired",
        ),
        (
            "chunk/assembly/recycling.rs",
            "self.ring.push(self.max, self.ring_mask, chunk);",
            "self.ring.push(self.ring_mask, self.max, chunk);",
            "chunk reuse return: push",
        ),
        (
            "chunk/assembly/recycling.rs",
            "self.ring.pop(self.max, self.ring_mask)",
            "self.ring.pop(self.ring_mask, self.max)",
            "chunk reuse return: pop",
        ),
        (
            "core/assembly/mp_reserve.rs",
            "self.mp_reserve::<true>(INCREMENT)",
            "self.mp_reserve::<false>(INCREMENT)",
            "chunk successor dispatch: mp_offer",
        ),
        (
            "core.rs",
            "pub(in crate::queues) fn pooled_chunks(",
            "fn mp_offer() {} pub(in crate::queues) fn pooled_chunks(",
            "bounded offer dispatch: duplicate mp_offer",
        ),
        (
            "core.rs",
            "pub(in crate::queues) fn pooled_chunks(",
            "fn sp_offer() {} pub(in crate::queues) fn pooled_chunks(",
            "bounded offer dispatch: duplicate sp_offer",
        ),
        (
            "core.rs",
            "pub(in crate::queues) fn pooled_chunks(",
            "fn sp_fill() {} pub(in crate::queues) fn pooled_chunks(",
            "bounded offer dispatch: duplicate sp_fill",
        ),
        (
            "core.rs",
            "pub(in crate::queues) fn pooled_chunks(",
            "fn sp_grow() {} pub(in crate::queues) fn pooled_chunks(",
            "bounded offer dispatch: duplicate sp_grow",
        ),
        (
            "core/assembly/growth.rs",
            "(&'a Core<T, S>);",
            "(pub(in crate::queues::core) &'a Core<T, S>);",
            "bounded offer dispatch: the growth receiver must keep its core private",
        ),
        (
            "core/assembly/single_producer.rs",
            "Growing<'a, T, S> {",
            "Core<T, S> {",
            "bounded offer dispatch: sp_grow requires the growth receiver",
        ),
        (
            "queue/role_types.rs",
            "mod single_producer;",
            "#[cfg(any())] mod single_producer;",
            "bounded offer dispatch: role_types must mount its audited single_producer module",
        ),
        (
            "queue/role_types/single_producer.rs",
            "#[verus_verify]\nimpl<T, S: SlotStorage<T>> Producer<T, Single, S> {",
            "#[cfg(any())]\n#[verus_verify]\nimpl<T, S: SlotStorage<T>> Producer<T, Single, S> {",
            "bounded offer dispatch: expected an unconditional producer method",
        ),
        (
            "queue/role_types/single_producer.rs",
            "self.core.sp_offer(item)",
            "self.core.mp_offer(item)",
            "bounded offer dispatch: offer",
        ),
        (
            "queue/role_types/multi_producer.rs",
            "self.core.mp_offer(item)",
            "self.core.sp_offer(item)",
            "bounded offer dispatch: offer",
        ),
        (
            "queue/role_types/single_producer.rs",
            "self.core.sp_fill(items)",
            "self.core.mp_fill(items)",
            "bounded offer dispatch: fill",
        ),
        (
            "queue/spsc.rs",
            "pub fn poll(",
            "pub fn offer() {} pub fn poll(",
            "bounded offer dispatch: duplicate offer",
        ),
        (
            "queue/spsc.rs",
            "pub fn poll(",
            "pub fn fill() {} pub fn poll(",
            "bounded offer dispatch: duplicate fill",
        ),
        (
            "queue/mpmc.rs",
            "pub fn poll(",
            "pub fn offer() {} pub fn poll(",
            "bounded offer dispatch: duplicate offer",
        ),
        (
            "queue/mpmc.rs",
            "pub fn poll(",
            "pub fn fill() {} pub fn poll(",
            "bounded offer dispatch: duplicate fill",
        ),
        (
            "core/assembly/chunk_allocation.rs",
            "chunk.entry_marker().reset();",
            "drop(chunk);",
            "chunk successor dispatch: allocate_chunk",
        ),
        (
            "core/assembly/chunk_allocation.rs",
            "Growing<'a, T, S> {",
            "Core<T, S> {",
            "bounded offer dispatch: allocate_chunk requires the growth receiver",
        ),
        (
            "core/assembly/chunk_link.rs",
            "Growing<'a, T, S> {",
            "Core<T, S> {",
            "bounded offer dispatch: link requires the growth receiver",
        ),
        (
            "core/assembly.rs",
            "mod chunk_allocation;",
            "#[cfg(any())] mod chunk_allocation;",
            "chunk successor dispatch: expected unconditional",
        ),
        (
            "core/assembly.rs",
            "pub(in crate::queues) mod single_producer;",
            "#[cfg(any())] pub(in crate::queues) mod single_producer;",
            "chunk successor dispatch: expected unconditional",
        ),
        (
            "core.rs",
            "pub(in crate::queues) fn pooled_chunks(",
            "fn allocate_chunk() {} pub(in crate::queues) fn pooled_chunks(",
            "bounded offer dispatch: duplicate allocate_chunk",
        ),
        (
            "sp_access/native/spsc_words.rs",
            "read_credit_head!(self, view, head_point)",
            "read_credit_head!(self, view, &head_point)",
            "queue credit: acquire_spsc_credit_head",
        ),
        (
            "sp_access/native/spsc_words.rs",
            "write_credit_epoch!(self, value, view, &mut epoch)",
            "write_credit_epoch!(self, 0, view, &mut epoch)",
            "queue credit: install_spsc_credit",
        ),
        (
            "sp_access/native/spsc_words.rs",
            "(self.0).store(value, Ordering::Release, Tracked(view), Tracked(&mut tail))",
            "(self.0).store(value, Ordering::Relaxed, Tracked(view), Tracked(&mut tail))",
            "queue reservation: sp_publish_spsc_tail",
        ),
        (
            "chunk/assembly.rs",
            "#[inline(never)]",
            "#[inline(always)]",
            "fresh chunk assembly: keep allocation out of the inline budget",
        ),
        (
            "chunk/assembly.rs",
            "Self::assemble(slots, entered)",
            "Self::assemble(slots, true)",
            "fresh chunk assembly: with_consumer_entry",
        ),
        (
            "chunk/slot_link.rs",
            "ptr::null_mut::<u8>().with_addr(LINK_ADDRESS)",
            "ptr::null_mut::<u8>()",
            "chunk LINK publication: publish_linked",
        ),
        (
            "chunk/slot_link.rs",
            "native::publish_byte_link::<C>(",
            "native::observe_byte_link::<C>(",
            "chunk LINK publication: publish_linked",
        ),
        (
            "core/assembly/chunk_link.rs",
            "self.core().slot_at(chunk, position)",
            "self.core().slot_at(chunk, position.wrapping_add(2))",
            "chunk successor dispatch: link",
        ),
        (
            "core/assembly/chunk_link.rs",
            "chunk.successor().stage(next);",
            "chunk.successor().stage(std::ptr::null_mut());",
            "chunk successor dispatch: link",
        ),
        (
            "core/storage/entry.rs",
            "unsafe fn observe_tail_entry(",
            "fn observe_tail_entry(",
            "producer entry: observe_tail_entry must be unsafe",
        ),
        (
            "core/storage/entry.rs",
            "chunk.entry_marker().observe(waiting);",
            "*waiting = false;",
            "producer entry: observe_tail_entry",
        ),
        (
            "core/storage.rs",
            "self.epoch.grant_window(tail, config.window())",
            "config.window()",
            "producer cursor: advance_linked_chunk",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "chunk.successor().follow()",
            "core::ptr::null_mut()",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "padded_get(&self.consumer).advance_chunk_boundary(next, head);",
            "",
            "chunk successor dispatch: sc_advance_chunk",
        ),
        (
            "core/assembly/growing_handoff.rs",
            "sc_commit_spsc_head::<S::Record, S::Vacancy, S::MarkerWord>(head)",
            "sc_publish_head(head)",
            "chunk successor dispatch: sc_advance_chunk_spsc",
        ),
        (
            "core/storage/boundary.rs",
            "self.head.publish_boundary(head);",
            "",
            "consumer boundary: advance_chunk_boundary",
        ),
        (
            "core/storage/boundary.rs",
            "self.write_chunk(next);",
            "",
            "consumer boundary: advance_chunk_boundary",
        ),
        (
            "core/assembly.rs",
            "mod mp_resize;",
            "#[cfg(any())] mod mp_resize;",
            "chunk successor dispatch: expected unconditional",
        ),
        (
            "core/assembly/mp_resize.rs",
            "Growing<'a, T, S> {",
            "Core<T, S> {",
            "bounded offer dispatch: mp_resize requires the growth receiver",
        ),
        (
            "core/assembly/mp_resize.rs",
            "prev_chunk.successor().stage(next);",
            "core.tail_word().mp_finish_shared::<T, S>(); prev_chunk.successor().stage(next);",
            "chunk successor dispatch: mp_resize",
        ),
        (
            "sp_access/native/steps.rs",
            "self.mp_install_epoch(ticket, window);",
            "self.mp_install_epoch(ticket, ticket);",
            "chunk successor dispatch: mp_install_won",
        ),
        (
            "sp_access/native/steps.rs",
            "self.mp_finish_resize()",
            "self.mp_finish_resize(); self.mp_finish_resize()",
            "chunk successor dispatch: mp_finish_won",
        ),
        (
            "chunk.rs",
            "self.state.publish_link::<C>();",
            "self.state.store(LINK, Ordering::Relaxed)",
            "chunk LINK handoff: link_slot",
        ),
        (
            "chunk/successor/native.rs",
            "let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));\n            proof {\n                assert(read.order == Ordering::Acquire);\n                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));\n                assert(read.timestamp == original.cell.stamp());\n                assert(value == original.cell.lease.pointer());\n                lease = staged.into_owned(*point, *view);",
            "let (value, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point));\n            proof {\n                assert(read.order == Ordering::Acquire);\n                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));\n                assert(read.timestamp == original.cell.stamp());\n                assert(value == original.cell.lease.pointer());\n                lease = staged.into_owned(*point, *view);",
            "chunk successor follow",
        ),
        (
            "chunk/successor/native.rs",
            "let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));\n            proof {\n                assert(read.order == Ordering::Acquire);\n                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));\n                assert(read.timestamp == original.cell.stamp());\n                assert(value == original.cell.lease.pointer());\n                share = staged.into_share(*point, *view);",
            "let (value, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point));\n            proof {\n                assert(read.order == Ordering::Acquire);\n                assert(load_acquire(*point, before, view@, value, read.timestamp, read.message_view));\n                assert(read.timestamp == original.cell.stamp());\n                assert(value == original.cell.lease.pointer());\n                share = staged.into_share(*point, *view);",
            "chunk successor follow_share",
        ),
        (
            "core/assembly/slot_selection.rs",
            "front_selection::observe(slot)",
            "let _extra = front_selection::observe(slot); front_selection::observe(slot)",
            "chunk successor dispatch: observe_head_slot",
        ),
        (
            "core/assembly/slot_selection.rs",
            "core.sc_advance_chunk_unified(chunk_ptr, head);",
            "return Some(None);",
            "chunk successor dispatch: sc_slot_select_step",
        ),
        (
            "chunk/front_selection.rs",
            "slot.ptr.claim_bounded::<CompactReadParts<T>, ()>()",
            "slot.ptr.claim_bounded::<CompactReadParts<T>, ()>(); slot.ptr.claim_bounded::<CompactReadParts<T>, ()>()",
            "checked slot state: select_front",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(cleanup_effect_problems(&path, &tokens(&source.text)).is_empty());
        assert_eq!(source.text.matches(original).count(), 1);
        let mutant = source.text.replacen(original, replacement, 1);
        let problems = cleanup_effect_problems(&path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{file}: {problems:?}");
        assert!(problems[0].1.contains(diagnostic), "{file}: {problems:?}");
    }

    let path = "euhedral-data-structures/src/queues/chunk/slot_link.rs";
    let source = sources.iter().find(|source| source.path == path).unwrap();
    let deposit = "state = deposit(shared.constant(), owners, writer, point, publication, claim);";
    assert_eq!(source.text.matches(deposit).count(), 2);
    for (start, _) in source.text.match_indices(deposit) {
        let mut mutant = source.text.clone();
        mutant.replace_range(start..start + deposit.len(), "");
        assert!(
            cleanup_effect_problems(path, &tokens(&mutant))
                .iter()
                .any(|(_, issue)| issue.contains("chunk LINK publication: publish_linked"))
        );
    }

    let path = "euhedral-data-structures/src/queues/core/storage/boundary.rs";
    let source = sources.iter().find(|source| source.path == path).unwrap();
    let write_pointer = "self.write_chunk(next);";
    let publish_head = "self.head.publish_boundary(head);";
    assert_eq!(source.text.matches(write_pointer).count(), 1);
    assert_eq!(source.text.matches(publish_head).count(), 1);
    let reversed = source
        .text
        .replacen(write_pointer, "reversed_boundary_store();", 1)
        .replacen(publish_head, write_pointer, 1)
        .replacen("reversed_boundary_store();", publish_head, 1);
    let problems = cleanup_effect_problems(path, &tokens(&reversed));
    assert_eq!(problems.len(), 1, "{path}: {problems:?}");
    assert!(
        problems[0]
            .1
            .contains("consumer boundary: advance_chunk_boundary")
    );
}

#[test]
fn compact_slots_borrow_only_their_existing_words() {
    let (_, _, sources) = read_workspace();
    for (path, original, replacement, diagnostic) in [
        (
            "euhedral-weak-memory/src/atomic_weak/pointer/peek.rs",
            "self.store(value, Ordering::Release, Tracked(view), Tracked(point))",
            "self.store(value, Ordering::Relaxed, Tracked(view), Tracked(point))",
            "compact peek publication must store once with Release",
        ),
        (
            "euhedral-weak-memory/src/atomic_weak/pointer/peek.rs",
            "self.store(value, Ordering::Release, Tracked(view), Tracked(&mut point))",
            "self.store(value, Ordering::Relaxed, Tracked(view), Tracked(&mut point))",
            "bounded compact peek publication must store once with Release",
        ),
        (
            "euhedral-weak-memory/src/atomic_weak.rs",
            "self.ato.get_mut()",
            "panic!()",
            "slot word access: word_for_drop",
        ),
        (
            "euhedral-weak-memory/src/atomic_weak/pointer.rs",
            "unsafe { &*self.atomic.as_ptr() }",
            "panic!()",
            "slot word access: borrow_word_for_peek",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload.rs",
            "pub(super) unsafe fn peek_payload<'a>",
            "pub(super) fn peek_payload<'a>",
            "compact peek requires an ordered handoff",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/slot_link.rs",
            "&self.atomic, marker, Tracked(point), Tracked(view), Tracked(staged)",
            "&self.atomic, core::ptr::null_mut(), Tracked(point), Tracked(view), Tracked(staged)",
            "checked slot tag dispatch: publish_link",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/slot_link.rs",
            "\n        self.atomic.store_for_peek_in::<K, S, P, R>(value, Tracked(view), Tracked(invariant), Tracked(request))\n",
            "\n        panic!()\n",
            "bounded compact slot publication: release_for_peek_in",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload.rs",
            "let (raw, _lease, _seen) = native::encode(value);",
            "let (raw, _lease, _seen) = panic!();",
            "compact pointer storage: stage_payload",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload/native.rs",
            "core::ptr::from_ref(word).cast::<T>()",
            "core::ptr::null::<T>()",
            "compact pointer native boundary: borrow",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload/native.rs",
            "run_quietly(|| drop(unsafe { T::from_raw(raw) }));",
            "run_quietly(|| {});",
            "compact pointer native boundary: discard",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload.rs",
            "PointerTag::new(ptr::null_mut())",
            "PointerTag::new(ptr::without_provenance_mut(2))",
            "compact pointer storage: initialize_payload",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload.rs",
            "self.ptr.store(ptr::null_mut(), Ordering::Relaxed);",
            "self.ptr.store(ptr::null_mut(), Ordering::Release);",
            "compact pointer storage: take_payload",
        ),
        (
            "euhedral-data-structures/src/queues/chunk/compact_payload.rs",
            "raw.addr() != 0 && raw.addr() != LINK_ADDRESS {",
            "raw.addr() != 0 {",
            "compact pointer storage: drop_payload_if_full",
        ),
        (
            "euhedral-core/src/frames/base/ownership.rs",
            "pointer as *mut U",
            "pointer.wrapping_add(1) as *mut U",
            "frame raw ownership transfer: cast_pointer",
        ),
        (
            "euhedral-core/src/frames/base/ownership.rs",
            "let output = cast_pointer(pointer);",
            "let output = cast_pointer(pointer.wrapping_add(1));",
            "frame raw ownership transfer: transfer_pointer",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "ownership::cast_pointer::<_, u8>(this.ptr.as_ptr())",
            "panic!()",
            "compact pointer conversions: into_raw",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "raw: unsafe { FrameBox::from_raw(ptr) },",
            "raw: panic!(),",
            "compact pointer conversions: from_raw",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub struct FrameBox {\n    ptr: NonNull<FrameHead>,",
            "pub struct FrameBox {\n    ptr: Cell<NonNull<FrameHead>>,",
            "compact pointer representation",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub struct TypedFrame<F> {\n    raw: FrameBox,",
            "pub struct TypedFrame<F> {\n    raw: Cell<FrameBox>,",
            "compact pointer representation",
        ),
        (
            "euhedral-data-structures/tests/unit/queues/chunk.rs",
            "struct AlignedItem {\n    ptr: ptr::NonNull<AlignedInner>,",
            "struct AlignedItem {\n    ptr: Cell<ptr::NonNull<AlignedInner>>,",
            "compact pointer representation",
        ),
    ] {
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(cleanup_effect_problems(path, &tokens(&source.text)).is_empty());
        assert_eq!(source.text.matches(original).count(), 1);
        let mutant = source.text.replacen(original, replacement, 1);
        let problems = cleanup_effect_problems(path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{path}: {problems:?}");
        assert!(problems[0].1.contains(diagnostic), "{path}: {problems:?}");
    }
    let violations = cleanup_effect_problems(
        "euhedral-data-structures/src/queues/foreign.rs",
        &tokens("fn misuse(tag: &mut Tag) { tag.word_for_drop(); }"),
    );
    assert_eq!(violations.len(), 1);
    assert!(violations[0].1.contains("unexpected use of word_for_drop"));
    let violations = cleanup_effect_problems(
        "euhedral-data-structures/src/queues/foreign.rs",
        &tokens("unsafe impl CompactPointer for SharedCell {}"),
    );
    assert_eq!(violations.len(), 1);
    assert!(
        violations[0]
            .1
            .contains("compact pointer implementations must be audited")
    );
}

#[test]
fn sealed_link_evidence_uses_release_and_acquire_for_both_tags() {
    let path = "euhedral-data-structures/src/queues/chunk/successor/native.rs";
    let (_, _, sources) = read_workspace();
    let source = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    let check = |body: &str| cleanup_effect_problems(path, &tokens(body));
    assert!(check(source).is_empty());
    for method in [
        "publish_byte_link",
        "observe_byte_link",
        "publish_pointer_link",
    ] {
        let receiver = format!("fn {method}<T>(tag: &");
        let changed = source.replacen(&receiver, &format!("{receiver}Other"), 1);
        assert!(
            check(&changed)
                .iter()
                .any(|(_, issue)| issue.contains(method))
        );
    }
    for operation in [
        "tag.store(LINK, Ordering::Release, Tracked(view), Tracked(point))",
        "tag.store(marker, Ordering::Release, Tracked(view), Tracked(point))",
        "tag.load(Ordering::Acquire, Tracked(view), Tracked(point))",
    ] {
        let twice = source.replacen(operation, &format!("{operation}; {operation}"), 1);
        assert_ne!(twice, *source);
        assert!(!check(&twice).is_empty());
        assert!(
            proven_problems(path, &tokens(&twice), false, true, None)
                .iter()
                .any(|(_, issue)| issue.contains("verifier::atomic"))
        );
    }
    let read = "tag.load(Ordering::Acquire";
    let reads: Vec<_> = source.match_indices(read).collect();
    assert_eq!(reads.len(), 2);
    for ((start, _), method) in reads
        .into_iter()
        .zip(["observe_byte_link", "observe_pointer_link"])
    {
        let mut mutant = source.clone();
        mutant.replace_range(start..start + read.len(), "tag.load(Ordering::Relaxed");
        let problems = check(&mutant);
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].1.contains(method), "{problems:?}");
    }
    for (original, replacement, method) in [
        (
            "tag.store(LINK, Ordering::Release",
            "tag.store(LINK, Ordering::Relaxed",
            "publish_byte_link",
        ),
        (
            "tag.store(marker, Ordering::Release",
            "tag.store(marker, Ordering::Relaxed",
            "publish_pointer_link",
        ),
    ] {
        assert_eq!(source.matches(original).count(), 1);
        let problems = check(&source.replacen(original, replacement, 1));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].1.contains(method), "{problems:?}");
    }
}

#[test]
fn a_bounded_tagged_slot_initializes_before_releasing_full() {
    let (_, _, sources) = read_workspace();
    for (file, original, replacement, expected) in [
        (
            "slot_link/tagged_release.rs",
            "self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(&mut point))",
            "self.atomic.store(FULL, Ordering::Relaxed, Tracked(view), Tracked(&mut point))",
            "bounded tagged slot must publish FULL once with Release",
        ),
        (
            "tagged_payload/bounded_release.rs",
            "self.value.put(value);",
            "panic!();",
            "bounded tagged payload must initialize the original value cell before publication",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/chunk/{file}");
        let source = &sources
            .iter()
            .find(|source| source.path == path)
            .unwrap()
            .text;
        assert!(cleanup_effect_problems(&path, &tokens(source)).is_empty());
        assert_eq!(source.matches(original).count(), 1);
        let mutant = source.replacen(original, replacement, 1);
        let problems = cleanup_effect_problems(&path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert_eq!(problems[0].1, expected);
    }
}

#[test]
fn bounded_publication_requires_the_native_callers_slot_and_tail_ownership() {
    let (_, _, sources) = read_workspace();
    for (file, method) in [
        (
            "chunk/compact_payload/bounded_release.rs",
            "publish_bounded_payload",
        ),
        (
            "chunk/tagged_payload/bounded_release.rs",
            "publish_bounded_payload",
        ),
        ("chunk/slot_link/tagged_release.rs", "release_bounded_tag"),
        ("core/assembly/bounded_loan.rs", "commit_bounded_tail"),
        (
            "sp_access/native/bounded_tail.rs",
            "sp_publish_bounded_tail",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        let header = format!("unsafe fn {method}");
        assert!(cleanup_effect_problems(&path, &tokens(&source.text)).is_empty());
        assert_eq!(source.text.matches(&header).count(), 1, "{file}");
        let mutant = source.text.replace(&header, &format!("fn {method}"));
        let problems = cleanup_effect_problems(&path, &tokens(&mutant));
        assert!(
            problems
                .iter()
                .any(|(_, problem)| problem
                    == &format!("bounded publication: {method} must be unsafe")),
            "{file}: {problems:?}",
        );
    }
}

#[test]
fn the_bounded_head_is_sampled_once_with_relaxed() {
    let (_, _, sources) = read_workspace();
    let path = "euhedral-data-structures/src/queues/sp_access/native/bounded_head.rs";
    let source = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    let load = "(self.0).load(Ordering::Relaxed, Tracked(view), Tracked(&parts.0))";
    assert!(cleanup_effect_problems(path, &tokens(source)).is_empty());
    assert_eq!(source.matches(load).count(), 1);
    for mutant in [
        source.replacen(load, &load.replace("Relaxed", "Acquire"), 1),
        source.replacen(load, &format!("{load}; {load}"), 1),
    ] {
        let problems = cleanup_effect_problems(path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert_eq!(problems[0].1, "bounded head must sample once with Relaxed");
    }
}

#[test]
fn the_bounded_head_is_published_once_with_release() {
    let (_, _, sources) = read_workspace();
    let path = "euhedral-data-structures/src/queues/sp_access/native/bounded_head/commit.rs";
    let source = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    let release = "self.release_head_word(value, Tracked(view), Tracked(&mut window.head.point))";
    assert!(cleanup_effect_problems(path, &tokens(source)).is_empty());
    assert_eq!(source.matches(release).count(), 1);
    for mutant in [
        source.replacen(release, "Ghost(write)", 1),
        source.replacen(release, &format!("{release}; {release}"), 1),
        source.replacen(
            release,
            &format!("self.0.store(value, Ordering::Release, Tracked(view), Tracked(&mut window.head.point)); {release}"),
            1,
        ),
        source.replacen(
            release,
            &format!("self.0.load(Ordering::Relaxed, Tracked(view), Tracked(&window.head.point)); {release}"),
            1,
        ),
    ] {
        assert_ne!(&mutant, source, "the caller control must change the source");
        let problems = cleanup_effect_problems(path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert_eq!(problems[0].1, "bounded head must publish once with Release");
    }
}

#[test]
fn the_bounded_tail_is_published_once_with_release() {
    let (_, _, sources) = read_workspace();
    let path = "euhedral-data-structures/src/queues/sp_access/native/bounded_tail.rs";
    let source = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    let release = "(self.0).store(value, Ordering::Release, Tracked(view), Tracked(window.tickets.tail.tracked_borrow_mut()))";
    assert!(cleanup_effect_problems(path, &tokens(source)).is_empty());
    assert_eq!(source.matches(release).count(), 1);
    for mutant in [
        source.replacen(
            "(self.0).store(value, Ordering::Release",
            "(self.0).store(value, Ordering::Relaxed",
            1,
        ),
        source.replacen(release, &format!("{release}; {release}"), 1),
    ] {
        let problems = cleanup_effect_problems(path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(
            problems[0]
                .1
                .contains("bounded tail must publish once with Release")
        );
    }
}

#[test]
fn producer_credit_uses_the_same_head_acquire_and_relaxed_epoch_store() {
    let (_, _, sources) = read_workspace();
    for (file, changes) in [
        (
            "native.rs",
            [
                (
                    "load(Ordering::Acquire, Tracked($view)",
                    "load(Ordering::Relaxed, Tracked($view)",
                ),
                (
                    "store($value, Ordering::Relaxed",
                    "store($value, Ordering::Release",
                ),
            ],
        ),
        (
            "native/bounded_refresh.rs",
            [
                (
                    "read_credit_head!(self, view, &head.point)",
                    "read_credit_word!(self, view, &head.point)",
                ),
                ("&mut window.tickets.epoch)", "&mut window.tickets.tail)"),
            ],
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/sp_access/{file}");
        let source = &sources
            .iter()
            .find(|source| source.path == path)
            .unwrap()
            .text;
        assert!(cleanup_effect_problems(&path, &tokens(source)).is_empty());
        for (original, changed) in changes {
            assert_eq!(source.matches(original).count(), 1);
            let mutant = source.replacen(original, changed, 1);
            let problems = cleanup_effect_problems(&path, &tokens(&mutant));
            assert_eq!(problems.len(), 1, "{problems:?}");
            assert!(problems[0].1.contains("queue credit"), "{problems:?}");
        }
    }

    let path = "euhedral-data-structures/src/queues/sp_access/native.rs";
    let source = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    let disabled = source.replacen(
        "macro_rules! read_credit_head",
        "#[cfg(any())] macro_rules! read_credit_head",
        1,
    );
    let problems = cleanup_effect_problems(path, &tokens(&disabled));
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(problems[0].1.contains("read_credit_head"), "{problems:?}");
}

#[test]
fn a_producer_can_acquire_the_head_view_from_a_resize_epoch() {
    let (_, _, sources) = read_workspace();
    for (file, access, weakened, operation) in [
        (
            "resize.rs",
            "atomic.store(epoch, Ordering::Release",
            "atomic.store(epoch, Ordering::Relaxed",
            "mp_install_epoch",
        ),
        (
            "multi_producer.rs",
            "atomic.load(Ordering::Acquire",
            "atomic.load(Ordering::Relaxed",
            "mp_observe",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/sp_access/native/{file}");
        let source = &sources
            .iter()
            .find(|source| source.path == path)
            .unwrap()
            .text;
        assert!(cleanup_effect_problems(&path, &tokens(source)).is_empty());
        assert_eq!(source.matches(access).count(), 1);
        let mutant = source.replacen(access, weakened, 1);
        let problems = cleanup_effect_problems(&path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].1.contains(operation), "{problems:?}");
    }
}

#[test]
fn teardown_only_gates_the_decreasing_loop_specification() {
    let path = "euhedral-data-structures/src/queues/chunk/ring.rs";
    let ring = "impl<T> Ring<T> { fn destroy() {
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant at <= tail, decreases snapshot.end() - ticket))]
        while at != tail {}
    } }";
    let check = |source: &str| proven_problems(path, &tokens(source), false, true, None);
    assert!(check(ring).is_empty());
    for changed in [
        ring.replace("fn destroy", "fn push"),
        ring.replace("while at != tail", "if at != tail"),
        ring.replace("cfg_attr(verus_keep_ghost,", "cfg_attr(any(),"),
        ring.replace("ticket))]", "ticket), inline)]"),
        ring.replace("snapshot.end() - ticket", "ticket"),
    ] {
        assert!(
            check(&changed)
                .iter()
                .any(|(_, problem)| problem.contains("build switch"))
        );
    }
}

#[test]
fn both_adder_defaults_keep_the_platform_query_and_its_fallback() {
    for name in ["padded_long_adder", "padded_double_adder"] {
        let path = format!("euhedral-data-structures/src/atomics/{name}.rs");
        let source = fs::read_to_string(workspace().join(&path)).unwrap();
        let check = |body: &str| {
            atomic_effect_problems(&path, &tokens(body))
                .iter()
                .any(|(_, problem)| problem.contains("platform result"))
        };
        assert!(!check(&source), "{path}");
        for (before, after) in [
            ("super::parallelism::available_stripes()", "Some(3)"),
            ("detected.unwrap_or(1)", "detected.unwrap_or(2)"),
            ("cursors, detected);", "cursors, Some(length));"),
            ("Self::new()", "Self::with_length(1)"),
        ] {
            assert!(
                check(&source.replace(before, after)),
                "{path} accepted {after}"
            );
        }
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
        "use vstd::resource::frac_opt::*;\n",
        "use vstd::resource::frac_opt::Empty;\n",
        "use vstd::resource::storage_protocol::StorageResource;\n",
        "use vstd::seq_lib::lemma_seq_skip_contains;\n",
        "use vstd::std_specs::cmp::ExPartialEq;\n",
        "use vstd::std_specs::iter::ExDoubleEndedIterator;\n",
        "struct_with_invariants! { pub struct S {} }\n",
        "fn f() { atomic_with_ghost!(a => load(); ghost g => {}); }\n",
    ] {
        assert!(names(&proven_file(body), "vstd name"), "{body}");
    }
    let listed = "use vstd::prelude::*;\nuse vstd::invariant::InvariantPredicate;\n\
                  use vstd::resource::frac_opt::Frac;\n\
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
fn a_new_crate_discovers_its_native_and_proof_modules() {
    let root = "[workspace]\nmembers = [\"c\"]\n";
    let library = format!("{PROVEN}mod native;\n");
    let mount = "#[cfg(verus_keep_ghost)]\n#[path = \"verus/ordinary.rs\"]\nmod ordinary;";
    let native = format!("{PROVEN}{mount}\nfn runs() {{}}\n");
    let proof = format!("{PROVEN}pub proof fn established() {{}}\n");
    let checked = |native: &str, proof: &str| {
        problems_of(
            root,
            MANIFEST,
            &[
                ("src/lib.rs", &library),
                ("src/native.rs", native),
                ("src/verus/ordinary.rs", proof),
            ],
        )
    };
    assert_eq!(checked(&native, &proof), Vec::<String>::new());
    for bad_mount in [
        native.replace("cfg(verus_keep_ghost)", "cfg(any())"),
        native.replace(mount, ""),
        native.replace("verus/ordinary.rs", "verus/elsewhere.rs"),
        native.replace(mount, &format!("#[cfg(any())]\n{mount}")),
    ] {
        assert!(
            names(&checked(&bad_mount, &proof), "disconnected"),
            "{bad_mount}"
        );
    }
    assert!(names(
        &checked(&native, &proof.replace(PROVEN, TRUSTED)),
        "other source"
    ));
    assert!(names(
        &checked(&native, &proof.replace("proof fn", "fn")),
        "Verus-only code"
    ));
}

#[test]
fn a_native_module_must_be_reachable_from_the_crate_root() {
    let native = format!("{PROVEN}fn executes() {{}}\n");
    let check = |root: &str| {
        problems_of(
            "[workspace]\nmembers = [\"c\"]\n",
            MANIFEST,
            &[("src/lib.rs", root), ("src/native.rs", &native)],
        )
    };
    assert!(check("pub mod native;").is_empty());
    for disconnected in [
        "",
        "// mod native;",
        "#[cfg(test)] mod native;",
        "#![cfg(any())] mod native;",
        "#[r#cfg(any())] mod native;",
        "#[cfg(r#any())] mod native;",
        "#[r#cfg_attr(verus_keep_ghost, r#cfg(any()))] mod native;",
        "#[cfg(not(verus_keep_ghost))] mod native;",
        "#[cfg_attr(verus_keep_ghost, cfg(any()))] mod native;",
        "unused_macro! { mod native; }",
    ] {
        assert!(
            names(&check(disconnected), "disconnected"),
            "{disconnected}"
        );
    }
}

#[test]
fn possible_native_mounts_cannot_load_a_proof_leaf() {
    let mount = "#[cfg(verus_keep_ghost)]\n#[path = \"verus/ordinary.rs\"]\nmod ordinary;";
    let host = format!("{PROVEN}{mount}\n");
    let leaf = format!("{PROVEN}proof fn verified() {{}}\n");
    let check = |extra: &str| {
        problems_of(
            "[workspace]\nmembers = [\"c\"]\n",
            MANIFEST,
            &[
                ("src/lib.rs", &format!("mod host; {extra}")),
                ("src/host.rs", &host),
                ("src/verus/ordinary.rs", &leaf),
            ],
        )
    };
    assert!(check("").is_empty());
    for extra in [
        r#"#[cfg(all())] #[path = "verus/ordinary.rs"] mod shadow;"#,
        r#"#[cfg(target_os = "linux")] #[path = "verus/ordinary.rs"] mod shadow;"#,
        r#"#[path="verus/ordinary.rs"] mod shadow;"#,
        r#"#[path="verus/ordinary.rs"] mod r#type;"#,
        r#"#[r#path="verus/ordinary.rs"] mod shadow;"#,
        r#"#[r#cfg(r#all())] #[r#path="verus/ordinary.rs"] mod r#type;"#,
        r#"mod wrapper { #[path = "../verus/ordinary.rs"] mod shadow; }"#,
    ] {
        assert!(
            names(&check(extra), "mounted in the native build"),
            "{extra}"
        );
    }
    for conditional in [
        r#"#[cfg_attr(unix, path = "verus/ordinary.rs")] mod shadow;"#,
        r#"#[r#cfg_attr(unix, r#path = "verus/ordinary.rs")] mod shadow;"#,
    ] {
        assert!(names(&check(conditional), "unsupported module path"));
    }
}

#[test]
fn trust_inventories_require_a_conventional_library_root() {
    let root = "[workspace]\nmembers = [\"c\"]\n";
    let conventional = format!("{MANIFEST}[lib]\ndoctest = false\n");
    let label = format!("{PROVEN}fn checked() {{}}\n");
    assert!(problems_of(root, &conventional, &[("src/lib.rs", &label)]).is_empty());
    for manifest in [
        format!("{MANIFEST}[lib]\npath = \"src/actual.rs\"\n"),
        format!("{MANIFEST}[lib]\n\"path\" = \"src/actual.rs\"\n"),
        format!("lib.path = \"src/actual.rs\"\n{MANIFEST}"),
        format!("lib = {{ path = \"src/actual.rs\" }}\n{MANIFEST}"),
    ] {
        let problems = problems_of(root, &manifest, &[("src/lib.rs", &label)]);
        assert!(names(&problems, "unsupported library root"), "{manifest}");
    }
}

#[test]
fn a_nested_lib_file_resolves_children_below_its_own_module_directory() {
    let root = "[workspace]\nmembers = [\"c\"]\n";
    let proven = format!("{PROVEN}fn checked() {{}}\n");
    let check = |child| {
        problems_of(
            root,
            MANIFEST,
            &[
                ("src/lib.rs", "mod outer;"),
                ("src/outer.rs", "mod lib;"),
                ("src/outer/lib.rs", "mod child;"),
                (child, &proven),
            ],
        )
    };
    assert!(check("src/outer/lib/child.rs").is_empty());
    assert!(names(&check("src/outer/child.rs"), "disconnected"));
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
    assert!(names(&problems, "disconnected"), "{problems:?}");
}

#[test]
fn the_public_slot_dispatch_preserves_its_single_acquire() {
    let (_, _, sources) = read_workspace();
    let cases = [
        (
            "chunk.rs",
            "front_selection::observe(self)",
            "proof_decl! { return EMPTY; } front_selection::observe(self)",
            "chunk LINK handoff: state",
        ),
        (
            "chunk/slot_link/bounded_consumer.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            "self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point))",
            "bounded slot state must read its selected word once with Acquire",
        ),
        (
            "chunk/slot_link/bounded_consumer.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            "{ self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point)); self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point)) }",
            "bounded slot state must read its selected word once with Acquire",
        ),
        (
            "chunk/slot_link/bounded_consumer.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            "{ core::sync::atomic::fence(Ordering::SeqCst); self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point)) }",
            "bounded slot state must read its selected word once with Acquire",
        ),
        (
            "chunk/slot_link/bounded_consumer.rs",
            "self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point))",
            "{ self.atomic.fetch_add(0, Ordering::Acquire); self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point)) }",
            "bounded slot state must read its selected word once with Acquire",
        ),
    ];
    for (file, original, replacement, diagnostic) in cases {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(cleanup_effect_problems(&path, &tokens(&source.text)).is_empty());
        let sites = source.text.match_indices(original).collect::<Vec<_>>();
        assert_eq!(sites.len(), 1);
        for (position, _) in sites {
            let mut mutant = source.text.clone();
            mutant.replace_range(position..position + original.len(), replacement);
            let problems = cleanup_effect_problems(&path, &tokens(&mutant));
            assert_eq!(problems.len(), 1, "{file}: {problems:?}");
            assert!(problems[0].1.contains(diagnostic), "{file}: {problems:?}");
        }
    }
    let chunk_path = "euhedral-data-structures/src/queues/chunk.rs";
    let chunk = sources
        .iter()
        .find(|source| source.path == chunk_path)
        .unwrap();
    for empty_impl in [
        "impl<T> SlotStorage<T> for TaggedSlot<T> {}",
        "impl<T: CompactPointer> SlotStorage<T> for PointerSlot<T> {}",
    ] {
        assert_eq!(chunk.text.matches(empty_impl).count(), 1);
        let override_state = empty_impl.replace("{}", "{ fn state(&self) -> u8 { EMPTY } }");
        let mutant = chunk.text.replacen(empty_impl, &override_state, 1);
        let problems = cleanup_effect_problems(chunk_path, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{empty_impl}: {problems:?}");
        assert!(
            problems[0]
                .1
                .contains("must inherit the checked SlotStorage defaults"),
            "{empty_impl}: {problems:?}"
        );
    }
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
fn compact_conversion_audit_requires_the_item_visible_in_place_and_at_recovery() {
    let (_, _, sources) = read_workspace();
    let declaration = &sources
        .iter()
        .find(|source| source.path == COMPACT_POINTER_SOURCE)
        .unwrap()
        .text;
    assert!(compact_pointer_contract_is_recorded(declaration));
    for weakening in [
        declaration.replace(
            "Each conversion preserves the logical item",
            "Each conversion preserves the pointer",
        ),
        declaration.replace("before `from_raw` runs", "after `from_raw` runs"),
        declaration.replace(
            "any changes made through permitted shared access",
            "the state before shared access",
        ),
    ] {
        assert_ne!(weakening, *declaration);
        assert!(!compact_pointer_contract_is_recorded(&weakening));
    }

    let path = "euhedral-data-structures/tests/unit/queues/chunk.rs";
    let implementation = &sources
        .iter()
        .find(|source| source.path == path)
        .unwrap()
        .text;
    for (method, original, changed) in [
        (
            "into_raw",
            "let this = std::mem::ManuallyDrop::new(self);",
            "let this = std::mem::ManuallyDrop::new(self); unsafe { this.ptr.as_ref() }.id.set(0);",
        ),
        (
            "from_raw",
            "ptr: unsafe { ptr::NonNull::new_unchecked(ptr.cast::<AlignedInner>()) },",
            "ptr: unsafe { (*ptr.cast::<AlignedInner>()).id.set(0); ptr::NonNull::new_unchecked(ptr.cast::<AlignedInner>()) },",
        ),
    ] {
        assert_eq!(implementation.matches(original).count(), 1);
        let mutant = implementation.replace(original, changed);
        assert!(
            cleanup_effect_problems(path, &tokens(&mutant))
                .iter()
                .any(|(_, problem)| problem
                    .contains(&format!("compact pointer conversions: {method}")))
        );
    }
}

#[test]
fn tagged_payload_audit_keeps_the_real_storage_and_in_place_drop() {
    let (_, _, sources) = read_workspace();
    for (file, before, after, expected) in [
        (
            "chunk.rs",
            "self.publish_payload(value);",
            "drop(value);",
            "tagged payload dispatch: publish",
        ),
        (
            "chunk.rs",
            "self.take_payload()",
            "panic!()",
            "tagged payload dispatch: take",
        ),
        (
            "chunk/tagged_payload.rs",
            "ByteTag::new(EMPTY)",
            "ByteTag::new(FULL)",
            "tagged payload storage: initialize_payload",
        ),
        (
            "chunk/tagged_payload.rs",
            "self.state.publish_tag(Tracked(tag), Tracked(view))",
            "self.state.store(FULL, Ordering::Relaxed);",
            "tagged payload storage: publish_payload",
        ),
        (
            "chunk/tagged_payload.rs",
            "self.state.store(EMPTY, Ordering::Relaxed);",
            "self.state.store(FULL, Ordering::Relaxed);",
            "tagged payload storage: take_payload",
        ),
        (
            "chunk/tagged_payload.rs",
            "PhantomData<*const ()>",
            "PhantomData<T>",
            "tagged payload storage: keep the non-Sync zero-sized marker",
        ),
        (
            "chunk/tagged_payload.rs",
            "PhantomData<*const ()>",
            "PhantomData<*mut T>",
            "tagged payload storage: keep the non-Sync zero-sized marker",
        ),
        (
            "chunk/tagged_payload.rs",
            "unsafe impl<T: Send> Send for TaggedPayload<T>",
            "unsafe impl<T> Send for TaggedPayload<T>",
            "tagged payload storage: keep the non-Sync zero-sized marker",
        ),
        (
            "chunk/tagged_payload.rs",
            "unsafe impl<T: Send> Send for TaggedPayload<T> {}",
            "unsafe impl<T: Send> Send for TaggedPayload<T> {} unsafe impl<T> Sync for TaggedPayload<T> {}",
            "tagged payload storage: do not widen unsafe trait declarations",
        ),
        (
            "chunk/tagged_payload.rs",
            "*state = EMPTY;",
            "*state = FULL;",
            "tagged payload storage: drop_payload_if_full",
        ),
        (
            "chunk/tagged_payload/drop.rs",
            "run_quietly(|| unsafe { core::ptr::drop_in_place(value) });",
            "let _ = value;",
            "tagged payload cleanup: drop_in_place",
        ),
    ] {
        let path = format!("euhedral-data-structures/src/queues/{file}");
        let source = sources.iter().find(|source| source.path == path).unwrap();
        assert!(cleanup_effect_problems(&path, &tokens(&source.text)).is_empty());
        let mutant = if file == "chunk.rs" {
            let tagged = "impl<T> SlotOps<T> for TaggedSlot<T> {";
            let compact = "impl<T: CompactPointer> SlotOps<T> for PointerSlot<T> {";
            let (prefix, payloads) = source.text.split_once(tagged).unwrap();
            let (tagged_dispatch, compact_dispatch) = payloads.split_once(compact).unwrap();
            assert_eq!(tagged_dispatch.matches(before).count(), 1, "{file}");
            assert_eq!(compact_dispatch.matches(before).count(), 1, "{file}");
            let mutant = format!(
                "{prefix}{tagged}{}{compact}{compact_dispatch}",
                tagged_dispatch.replace(before, after),
            );
            assert_eq!(mutant.split_once(compact).unwrap().1, compact_dispatch);
            mutant
        } else {
            assert_eq!(source.text.matches(before).count(), 1, "{file}");
            source.text.replace(before, after)
        };
        let violations = cleanup_effect_problems(&path, &tokens(&mutant));
        assert!(
            violations
                .iter()
                .any(|(_, problem)| problem.contains(expected)),
            "{file}: {violations:?}"
        );
    }
}

#[test]
fn the_tagged_objective_guard_belongs_to_the_pinned_native_source() {
    let (_, _, sources) = read_workspace();
    let path = "euhedral-data-structures/src/queues/chunk/tagged_payload.rs";
    let native = "euhedral-data-structures/src/queues/chunk/tagged_payload/drop.rs";
    let source_at = |path: &str| {
        &sources
            .iter()
            .find(|source| source.path == path)
            .unwrap()
            .text
    };
    let (_, probe) = source_at(native)
        .rsplit_once("\n#[cfg(verus_keep_ghost)]\n")
        .unwrap();
    let check = |text: &str| proven_problems(path, &tokens(text), false, true, None);
    assert!(check(source_at(path)).is_empty());
    let moved = format!("{}\n#[cfg(verus_keep_ghost)]\n{probe}", source_at(path));
    assert!(
        check(&moved)
            .iter()
            .any(|(_, problem)| problem.contains("Verus-only code"))
    );
}

#[test]
fn queue_cursor_permissions_remain_scoped_to_the_checked_fields() {
    const CURSOR: &str = "euhedral-data-structures/src/queues/core/storage.rs";
    const FOREIGN: &str = "euhedral-data-structures/src/queues/core/foreign.rs";
    for use_clause in [
        "use vstd::cell::pcell::PCell;",
        "use vstd::cell::pcell::PointsTo;",
    ] {
        let imported = tokens(use_clause);
        assert!(proven_problems(CURSOR, &imported, false, true, None).is_empty());
        let elsewhere = proven_problems(FOREIGN, &imported, false, true, None);
        assert!(
            elsewhere
                .iter()
                .any(|(_, problem)| problem.contains("vstd name"))
        );
    }
    let other_cell = tokens("use vstd::cell::pcell_maybe_uninit::PCell;");
    assert!(
        proven_problems(CURSOR, &other_cell, false, true, None)
            .iter()
            .any(|(_, problem)| problem.contains("vstd name"))
    );

    const TAGGED: &str = "euhedral-data-structures/src/queues/chunk/tagged_payload.rs";
    for use_clause in [
        "use vstd::cell::pcell_maybe_uninit::PCell;",
        "use vstd::cell::pcell_maybe_uninit::PointsTo;",
    ] {
        let imported = tokens(use_clause);
        assert!(proven_problems(TAGGED, &imported, false, true, None).is_empty());
        for elsewhere in [CURSOR, FOREIGN] {
            assert!(
                proven_problems(elsewhere, &imported, false, true, None)
                    .iter()
                    .any(|(_, problem)| problem.contains("vstd name"))
            );
        }
    }

    let (_, _, sources) = read_workspace();
    let cursor = sources.iter().find(|source| source.path == CURSOR).unwrap();
    assert!(cleanup_effect_problems(CURSOR, &tokens(&cursor.text)).is_empty());
    for (before, after, diagnostic) in [
        (
            "self.head_chunk.write(Tracked(permission), pointer)",
            "self.head_chunk.write(Tracked(permission), std::ptr::null_mut())",
            "consumer cursor: write_chunk",
        ),
        (
            "self.tail_chunk.load(Ordering::Relaxed, Tracked(view), Tracked(points))",
            "self.tail_chunk.load(Ordering::Acquire, Tracked(view), Tracked(points))",
            "producer cursor: read_chunk",
        ),
        (
            "self.waiting_for_entry.borrow_mut(Tracked(permission))",
            "self.waiting_for_entry.borrow(Tracked(permission))",
            "producer cursor: waiting",
        ),
    ] {
        assert_eq!(cursor.text.matches(before).count(), 1);
        let mutant = cursor.text.replacen(before, after, 1);
        let problems = cleanup_effect_problems(CURSOR, &tokens(&mutant));
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].1.contains(diagnostic), "{problems:?}");
    }
}

#[test]
fn queue_boxed_storage_transfers_owned_elements_in_order() {
    const PATH: &str = "euhedral-data-structures/src/queues/chunk/boxed_storage.rs";
    let (_, _, sources) = read_workspace();
    let source = sources.iter().find(|source| source.path == PATH).unwrap();
    let check = |source: &str| cleanup_effect_problems(PATH, &tokens(source));
    assert!(check(&source.text).is_empty());
    let missing_guard = source
        .text
        .replacen("const _: () = assert!(EMPTY == 0);", "", 1);
    assert_ne!(source.text, missing_guard);
    assert!(
        check(&missing_guard)
            .iter()
            .any(|(_, issue)| issue.contains("EMPTY == 0"))
    );
    for (original, mutation, method) in [
        (
            "Box::<[TaggedSlot<T>]>::new_zeroed_slice(len).assume_init()",
            "Box::<[TaggedSlot<T>]>::new_uninit_slice(len).assume_init()",
            "alloc_zeroed_tagged_slots",
        ),
        (
            "Box::<[PointerSlot<T>]>::new_zeroed_slice(len).assume_init()",
            "Box::<[PointerSlot<T>]>::new_uninit_slice(len).assume_init()",
            "alloc_zeroed_compact_slots",
        ),
        (
            "cells.into_boxed_slice()",
            "drop(cells); Box::new([])",
            "box_recycler_cells",
        ),
    ] {
        let (prefix, body) = source.text.split_once(&format!("fn {method}<")).unwrap();
        let altered = format!(
            "{prefix}fn {method}<{}",
            body.replacen(original, mutation, 1)
        );
        assert_ne!(source.text, altered);
        assert!(
            check(&altered)
                .iter()
                .any(|(_, issue)| issue.contains(method))
        );
    }
}

#[test]
fn queue_raw_chunk_ownership_uses_one_box_conversion_and_a_shared_borrow() {
    const BORROW: &str = "euhedral-data-structures/src/queues/chunk/raw_owner.rs";
    const NATIVE: &str = "euhedral-data-structures/src/queues/chunk/raw_owner/native.rs";
    const OTHER: &str = "euhedral-data-structures/src/queues/chunk/assembly.rs";
    let (_, _, sources) = read_workspace();
    let source = sources.iter().find(|source| source.path == NATIVE).unwrap();
    let check = |text: &str| cleanup_effect_problems(NATIVE, &tokens(text));
    assert!(check(&source.text).is_empty());
    let duplicate = source
        .text
        .replace("Box::into_raw(owned)", "Box::into_raw(Box::new(*owned))");
    assert_ne!(source.text, duplicate);
    assert!(
        check(&duplicate)
            .iter()
            .any(|(_, issue)| issue.contains("queue raw chunk ownership"))
    );

    let check_path = |path, name| {
        let code = format!("use vstd::raw_ptr::{name};");
        proven_problems(path, &tokens(&code), false, true, None)
    };
    assert!(check_path(BORROW, "ptr_ref").is_empty());
    assert!(!check_path(BORROW, "ptr_mut_ref").is_empty());
    assert!(!check_path(OTHER, "ptr_ref").is_empty());
    assert!(!check_path(OTHER, "PointsTo").is_empty());
}

#[test]
fn queue_cleanup_keeps_owning_arc_dispatch_and_native_recovery() {
    const HANDLE_ASSEMBLY: &str =
        "euhedral-data-structures/src/queues/queue/role_types/handle_assembly.rs";
    const CHUNK: &str = "euhedral-data-structures/src/queues/chunk/trusted_drop.rs";
    const SCAN: &str = "euhedral-data-structures/src/queues/chunk/assembly/retirement.rs";
    const LEAF: &str = "euhedral-data-structures/src/queues/chunk/retirement/slots.rs";
    const CORE_DROP: &str = "euhedral-data-structures/src/queues/core/trusted_drop.rs";
    const RECOVERY: &str = "euhedral-data-structures/src/queues/chunk/raw_owner.rs";
    const TRAVERSAL: &str = "euhedral-data-structures/src/queues/core/storage/reclamation.rs";
    let (_, _, sources) = read_workspace();
    for (path, before, after, diagnostic) in [
        (
            HANDLE_ASSEMBLY,
            "core: Arc::new(core)",
            "core: another_owner(core)",
            "queue owning Arc construction",
        ),
        (
            HANDLE_ASSEMBLY,
            "checkout: verus_exec_expr! { Tracked(Some(access)) },",
            "checkout: verus_exec_expr! { Tracked(None) },",
            "queue owning Arc construction",
        ),
        (
            HANDLE_ASSEMBLY,
            "let _published = verus_exec_expr! { Core::register_arc(&queue.core, Tracked(pending)) };",
            "",
            "queue owning Arc construction",
        ),
        (
            "euhedral-data-structures/src/queues/core/assembly/arc_adoption.rs",
            "phase.0.update(&mut adopted, true);",
            "",
            "queue owning Arc adoption",
        ),
        (
            CORE_DROP,
            ".set_max_consume_batch(batch);",
            ".replace_core(batch);",
            "queue owning Arc configuration",
        ),
        (
            "euhedral-data-structures/src/queues/queue/mpmc.rs",
            "set_unique_core_max_consume_batch(&mut core, batch);",
            "replace_core(&mut core, batch);",
            "queue owning Arc configuration",
        ),
        (
            CORE_DROP,
            "use std::sync::Arc;",
            "use std::sync::Arc; fn extra(owner: &mut Arc<Core>) { Arc::get_mut(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            "euhedral-data-structures/src/queues/queue/mpmc.rs",
            "use vstd::prelude::*;",
            "use vstd::prelude::*; fn extra(owner: &mut std::sync::Arc<Core>) { std::sync::Arc::get_mut(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            "euhedral-data-structures/src/queues/queue.rs",
            "mod spsc;",
            "mod spsc; fn detach(owner: Arc<Core>) { Arc::try_unwrap(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            "euhedral-data-structures/src/queues/queue/mpmc.rs",
            "use vstd::prelude::*;",
            "use vstd::prelude::*; fn retire(owner: std::sync::Arc<Core>) { std::sync::Arc::<_>::try_unwrap(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            "euhedral-data-structures/src/queues/queue/mpmc.rs",
            "use vstd::prelude::*;",
            "use vstd::prelude::*; use std::sync::Arc as Owner;
             fn retire(owner: Owner<Core>) { Owner::into_inner(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            "euhedral-data-structures/src/queues/queue/mpmc.rs",
            "use vstd::prelude::*;",
            "use vstd::prelude::*; fn retire(owner: std::sync::Arc<Core>) { <std::sync::Arc<_>>::into_inner(owner); }",
            "queue owning Arc must retain its Core",
        ),
        (
            CHUNK,
            "self.drop_slots();",
            "",
            "chunk slot scan belongs to Chunk::drop",
        ),
        (
            CHUNK,
            "self.drop_slots();",
            "self.drop_slots(); self.drop_slots();",
            "chunk slot scan belongs to Chunk::drop",
        ),
        (
            CHUNK,
            "slice.iter_mut()",
            "slice[..0].iter_mut()",
            "chunk slice iterator forwarding",
        ),
        (
            CHUNK,
            "iter.next()",
            "None",
            "chunk slice iterator forwarding",
        ),
        (
            SCAN,
            "fn drop_slots(&mut self)",
            "async fn drop_slots(&mut self)",
            "chunk slot scan: drop_slots",
        ),
        (
            SCAN,
            "S::drop_terminal_slice(remaining, sealed::key(), Tracked(state), Tracked(view))",
            "Tracked(Map::tracked_empty())",
            "chunk slot scan: drop_slots",
        ),
        (
            LEAF,
            "drop_tagged_terminal(slot);",
            "proof_decl! { break; } drop_tagged_terminal(slot);",
            "chunk slot scan: typed slice drop",
        ),
        (
            LEAF,
            "drop_tagged_terminal(slot);",
            "break;",
            "chunk slot scan: typed slice drop",
        ),
        (
            LEAF,
            "drop_compact_terminal(slot);",
            "drop_compact_terminal(slot); drop_again();",
            "chunk slot scan: typed slice drop",
        ),
        (
            LEAF,
            "slot.drop_payload_if_full();",
            "",
            "chunk slot scan must invoke the native leaf",
        ),
        (
            LEAF,
            "slot.drop_payload_if_full();",
            "slot.drop_payload_if_full(); slot.drop_payload_if_full();",
            "chunk slot scan must invoke the native leaf",
        ),
        (
            LEAF,
            "slot.drop_payload_if_full();\n    proof_with! { |= (Tracked(CompactTerminal",
            "proof_with! { |= (Tracked(CompactTerminal",
            "chunk slot scan must invoke the native leaf",
        ),
        (
            CORE_DROP,
            "Self::retire_arc_adoption(self);",
            "self.install_terminal(); Self::retire_arc_adoption(self);",
            "chunk terminal packet installation is exclusive to checked cleanup",
        ),
        (
            CORE_DROP,
            "Self::retire_arc_adoption(self);",
            "",
            "queue Arc adoption retirement belongs to Core::drop",
        ),
        (
            CORE_DROP,
            "Self::retire_arc_adoption(self);",
            "Self::retire_arc_adoption(self); Self::retire_arc_adoption(self);",
            "queue Arc adoption retirement belongs to Core::drop",
        ),
        (
            CORE_DROP,
            "unsafe { self.consumer.reclaim_remaining() };",
            "",
            "cleanup effects",
        ),
        (
            TRAVERSAL,
            "chunk = next;",
            "std::mem::forget(recovered); chunk = next;",
            "queue allocation traversal",
        ),
        (
            TRAVERSAL,
            "verus_exec_expr! { recovered.install_terminal(Tracked(terminal), Tracked(synchronized)) };",
            "",
            "queue allocation traversal",
        ),
        (
            TRAVERSAL,
            "decreases order.len() - index",
            "decreases order.len()",
            "queue allocation traversal",
        ),
        (
            TRAVERSAL,
            "self.read_chunk()",
            "std::ptr::null_mut()",
            "queue allocation traversal",
        ),
        (
            RECOVERY,
            "boxed.successor().load(Ordering::Relaxed)",
            "boxed.successor().load(Ordering::Acquire)",
            "queue final allocation recovery",
        ),
    ] {
        let source = sources.iter().find(|source| source.path == path).unwrap();
        let check = |text: &str| cleanup_effect_problems(path, &tokens(text));
        assert!(check(&source.text).is_empty(), "{path}");
        let altered = source.text.replacen(before, after, 1);
        assert_ne!(source.text, altered, "{path}");
        assert!(
            check(&altered)
                .iter()
                .any(|(_, issue)| issue.contains(diagnostic)),
            "{path}: {diagnostic}"
        );
    }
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
            "self.protocol\n            .fire(|callback| callback(), verus_exec_expr! { Tracked(None) })\n            .0",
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

#[test]
fn core_external_dependencies_are_pinned() {
    let check = |member: &str, dependencies: &str, patch: &str| {
        let manifest = format!("[package]\nname = \"{member}\"\n[dependencies]\n{dependencies}\n");
        crate_problems(
            patch,
            &[(member.to_owned(), manifest)],
            &BTreeSet::from([member.to_owned()]),
        )
    };
    let core = "euhedral-core";
    let log = r#"log = "=0.4.34""#;
    let hardware =
        r#"euhedral-hardware-utils = { path = "../euhedral-hardware-utils", version = "=0.1.0" }"#;
    for dependency in [log, hardware] {
        assert!(check(core, dependency, "").is_empty());
        assert!(!check("other", dependency, "").is_empty());
        assert!(!check(core, &dependency.replace("\"=", "\""), "").is_empty());
    }
    assert!(!check(core, r#"log = { path = "../euhedral-weak-memory" }"#, "").is_empty());
    assert!(!check(core, &hardware.replace("../", "../fake/"), "").is_empty());
    assert!(!check(core, &log.replace("34", "35"), "").is_empty());
    assert!(!check(core, log, "[patch.crates-io]\nlog = { path = \"other\" }\n").is_empty());
}

#[test]
fn native_builds_load_the_production_ingest_module() {
    let (_, _, mut sources) = read_workspace();
    let root = sources
        .iter_mut()
        .find(|source| source.path == "euhedral-core/src/lib.rs")
        .unwrap();
    root.text = root
        .text
        .replace("pub mod ingest;", "#[path = \"other.rs\"] pub mod ingest;");
    assert!(
        ingest::problems(&sources)
            .iter()
            .any(|issue| issue.contains("public core ingest module"))
    );
}

#[test]
fn ingest_dispatch_preserves_the_checked_arguments_and_outcomes() {
    let (_, _, mut sources) = read_workspace();
    let initial = ingest::problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    for (module, before, after) in [
        (
            "single_use/slot",
            "deliver(frame);\n        assert(deliver.ensures((self.original(),), ()));\n        let (_, Ghost(closed), Tracked(other), _) = self.complete(&mut *witness, true, callbacks);",
            "let (_, Ghost(closed), Tracked(other), _) = self.complete(&mut *witness, true, callbacks);\n        deliver(frame);\n        assert(deliver.ensures((self.original(),), ()));",
        ),
        (
            "single_use/slot",
            "deliver(frame);\n        assert(deliver.ensures((self.original(),), ()));",
            "(callbacks.2)();\n        deliver(frame);\n        assert(deliver.ensures((self.original(),), ()));",
        ),
        (
            "single_use/slot",
            "send(target.unwrap(), held.unwrap());\n        assert(send.ensures((target.unwrap(), self.original()), ()));\n        let (_, Ghost(closed), Tracked(other), _) = self.complete(&mut *witness, true, callbacks);",
            "let (_, Ghost(closed), Tracked(other), _) = self.complete(&mut *witness, true, callbacks);\n        send(target.unwrap(), held.unwrap());\n        assert(send.ensures((target.unwrap(), self.original()), ()));",
        ),
        (
            "single_use/slot",
            "send(target.unwrap(), held.unwrap());\n        assert(send.ensures((target.unwrap(), self.original()), ()));",
            "(callbacks.2)();\n        send(target.unwrap(), held.unwrap());\n        assert(send.ensures((target.unwrap(), self.original()), ()));",
        ),
        (
            "single_use/slot",
            "let (notify, dispose, fire) = callbacks;",
            "(callbacks.2)(); let (notify, dispose, fire) = callbacks;",
        ),
        (
            "single_use/slot",
            "|| { fire(); }",
            "|| { fire(); fire(); }",
        ),
        (
            "single_use/slot",
            "if ready {\n            fire();",
            "if ready {\n            fire(); fire();",
        ),
        (
            "single_use/slot",
            "ready = value == ARRIVED;",
            "ready = false;",
        ),
        (
            "single_use/slot",
            "if ready {\n            fire();",
            "if !ready {\n            fire();",
        ),
        (
            "single_use/slot",
            "self.arrive(Tracked(witness.borrow_mut()), Ghost(true), fire);",
            "",
        ),
        (
            "single_use/slot",
            "let dropped = release(frame);",
            "fire(&frame); let dropped = release(frame);",
        ),
        ("single_use/slot", "notify();", ""),
        ("single_use/slot", "unsafe impl<T: Send>", "unsafe impl<T>"),
        (
            "single_use/slot",
            "unsafe impl<T: Send>",
            "#[cfg(test)] unsafe impl<T: Send>",
        ),
        (
            "single_use/slot",
            "unsafe impl<T: Send>",
            "unsafe impl<T> Send for Slot<T> {} unsafe impl<T: Send>",
        ),
        (
            "single_use",
            "mod slot;",
            "mod slot; unsafe impl Sync for SingleUseSource {}",
        ),
        (
            "single_use",
            ".complete(&mut slot::concurrent()",
            ".unchecked_complete(&mut slot::concurrent()",
        ),
        (
            "single_use",
            "self.dispose(frame, held)",
            "self.dispose(frame, false)",
        ),
        ("single_use", "!panicking()", "panicking()"),
        ("single_use", "self.finish(false)", "self.finish(true)"),
        ("single_use", "self.finish(true)", "self.finish(false)"),
        ("single_use", "Slot::dispose(", "unchecked::dispose("),
        ("single_use", "forget(secondary)", "drop(secondary)"),
        (
            "single_use",
            "self.slot.is_closed(&slot::concurrent()).0",
            "self.downstream.is_complete()",
        ),
        ("single_use", ".pull(", ".unchecked_pull("),
        ("single_use", "use slot::Slot;", "use alternate::Slot;"),
        ("mod", "pub use array::", "pub use unchecked::"),
        ("single_use", "guard.armed = false", "guard.armed = true"),
        ("single_use", "if self.armed", "if !self.armed"),
        ("single_use", "self.frame.take()", "None"),
        (
            "mod",
            "pub mod single_use;",
            "#[cfg(test)] pub mod single_use;",
        ),
        (
            "dead_letter",
            "move || drop(frame)",
            "move || forget(frame)",
        ),
        (
            "single_use",
            "self.downstream.complete();",
            "self.downstream.fire_completion();",
        ),
        ("array", "mod batch;", "#[cfg(test)] mod batch;"),
        (
            "array",
            "source.offer_to(partition, frame)",
            "source.offer_to(1, frame)",
        ),
        ("array", "source.finish()", "source.close()"),
        ("dead_letter", "FrameBox::is_alive", "|_| true"),
        ("dead_letter", "body.letter.take()", "None"),
        ("dead_letter", "Some((frame, reason))", "None"),
    ] {
        let path = format!("euhedral-core/src/ingest/{module}.rs");
        let index = sources.iter().position(|s| s.path == path).unwrap();
        let original = sources[index].text.clone();
        sources[index].text = original.replacen(before, after, 1);
        assert!(!ingest::problems(&sources).is_empty(), "{module}: {before}");
        sources[index].text = original;
    }
}
