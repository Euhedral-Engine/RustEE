//! Keep the native generic interfaces bound to the checked operations.

use super::labels::{Label, label};
use super::rules::{
    close_of, unconditional_item_start, unconditional_module_item, unique_item_start,
};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const ROOT: &str = "euhedral-core/src/generics/";
const EXECUTION: &str = "euhedral-core/src/generics/base/execution.rs";

// Include imports, path literals, erased arguments, callbacks and unwind handlers.
const BINDINGS: &[(&str, &str)] = &[
    (
        "mod.rs",
        "70a5380b7099727d5a5dde63591a9363bd6c01d3c7480d208fbcccec3f04764f",
    ),
    (
        "lattice.rs",
        "9e14e222ada0bccac5ac460c707b94c2f864ba808ef32cfe29360295c725db25",
    ),
    (
        "lattice/interceptor.rs",
        "bc221173f1fee3bd10ecbe1467cf83b69edf454f795129588f2541da75f29538",
    ),
    (
        "lattice/receiver.rs",
        "1d5ff2e44050915733477051b2ca2db5b08305eeb99943f6cb31a8f74f586cad",
    ),
    (
        "lattice/source.rs",
        "7ce01d8e7eae9180faf0a87a123f431110fd1237d2206566035954a84882abef",
    ),
    (
        "lattice/terminal.rs",
        "223b7366d4fb1bef79f1136d4da6285d61b51b230a64f057511a312d9c4476d6",
    ),
    (
        "cloneable.rs",
        "2d88fb4fb4a424879a7094678e0f2eaa4a5f998eb3e679347c0523020262bf7a",
    ),
    (
        "frame_pusher.rs",
        "1857e8a1600e9c4ecc534d6fe130643dc46794833f9c27919aa7220b21bb39fa",
    ),
    (
        "frame_sink.rs",
        "8e386820d78841733d5890135e26a542a2b8222b4822e2e547ee751ad08fca77",
    ),
    (
        "executor.rs",
        "0025328147eb2cf15c5fd96f542d2a1c636666ecf42a239988bcd392474e696f",
    ),
    (
        "base/defaults.rs",
        "850778a66e8fae38836ca87b08aa91eee4c9a29b5ec593993e97a8e888731aae",
    ),
    (
        "base/execution.rs",
        "16470eb7ca517a5e3c1520cda42f0f471e5c945b4897a18f6aad43fa00bbd38f",
    ),
    (
        "base/batch.rs",
        "859798af40b05eeec515de4994e087bdf3928a8fe0437d82ccfed6ebbccbf71f",
    ),
    (
        "drain_count.rs",
        "9a8c9e1c50eaaf4536820c46502e504a3af3b9f20d31709aff8534357cb7c027",
    ),
    (
        "drain_count/state.rs",
        "e5b1bd47d683898b57859e680d702f795d7abdbb6bc154a374229868a44be766",
    ),
    (
        "source_cell.rs",
        "0027a72fb907b5b9b758bb748d9b082a67098f3de28cb476a861c835d0d54bec",
    ),
    (
        "source_cell/claim.rs",
        "6aff90d2b6f66d0ac14305267fec92472b4199b5a244bbeaff303212021dc00b",
    ),
    (
        "key_slot.rs",
        "99efad090f0996089e8664577cab78c6d196f1c5e88ec560dcc8dbba2ea58025",
    ),
    (
        "key_slot/home.rs",
        "8480bd24a3a0e30169c839adbbe840eea734fe8f5e856fa8daa398cea229ae82",
    ),
    (
        "key_slot/pacing.rs",
        "3fba9373e7d39c63bf48e45e6e089054cd8ad654dcce44f81fcab38926a00cc0",
    ),
    (
        "downstream_slot.rs",
        "5dd006254a13682717dede497ad54ab36079153294f68a498eaffe42ab3e01e9",
    ),
    (
        "downstream_slot/publication.rs",
        "80a8e70819f0591b70a6e627a189c5c626cc1753b83ff963cc3a6382909cf48e",
    ),
];

pub(super) fn allows_dispatch_prophecy(path: &str, body: &[Token], start: usize) -> bool {
    if path != EXECUTION {
        return false;
    }
    let declaration =
        tokens("verus! { #[verifier::prophetic] pub(super) open spec fn dispatched<F, R>(");
    unconditional_item_start(body, &declaration).is_some_and(|at| start == at + 3)
}

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let source = |path: &str| sources.iter().find(|source| source.path == path);
    let mut problems = Vec::new();
    if !source("euhedral-core/src/lib.rs").is_some_and(|root| {
        let body = tokens(&root.text);
        let mut items = body.as_slice();
        while let [hash, bang, open, ..] = items
            && hash.text == "#"
            && bang.text == "!"
            && open.text == "["
        {
            items = &items[close_of(items, 2) + 1..];
        }
        unconditional_item_start(
            items,
            &tokens("#[cfg(not(verus_keep_ghost))] pub mod generics;"),
        )
        .is_some()
            && unique_item_start(items, &tokens("mod generics;")).is_some()
            && unconditional_module_item(
                items, "#[cfg(verus_keep_ghost)] pub mod generic_ordering {",
                "pub mod downstream {
                    pub use crate::verus::downstream_publication::{Finish, Notice, Post, Publication, Writer, actual, order, sc_write,};
                }
                pub mod drain {
                    pub use crate::verus::drain_state::{CLOSED, Change, Decision, ResultOfChange, State, permitted,};
                }
                pub mod key { pub use crate::verus::key_home::{Exchange, Home, Update, owns}; }
                pub mod pacing {
                    pub use crate::verus::key_pacing::{Backoff, Pacing, Reset, clamp, deadline, duration, initial, nanos, ready, valid, window, wrote,};
                }
                pub mod source { pub use crate::verus::source_claim::{Attempt, Gate, Permit, Release}; }
                pub use euhedral_weak_memory::thread_view::ViewSeen; }",
            )
    }) {
        problems
            .push("euhedral-core/src/lib.rs:1: expected the native generics module and its public proof handles".to_owned());
    }
    let proof_root = "euhedral-core/src/verus/mod.rs";
    if !source(proof_root).is_some_and(|root| {
        let body = tokens(&root.text);
        [
            "use frame_ownership::{discard, dispatch_owner};",
            "use runnable_task::run as invoke;",
        ]
        .iter()
        .all(|binding| unconditional_item_start(&body, &tokens(binding)).is_some())
    }) {
        problems.push(format!(
            "{proof_root}:1: generics must import the checked frame operations"
        ));
    }
    for (file, digest) in BINDINGS {
        let path = format!("{ROOT}{file}");
        if !source(&path).is_some_and(|source| sha256(source.text.as_bytes()) == *digest) {
            problems.push(format!(
                "{path}:1: generic operation differs from its reviewed bindings"
            ));
        }
    }
    for source in sources
        .iter()
        .filter(|source| source.path.starts_with(ROOT))
    {
        if label(&source.text).0 == Label::Trusted {
            problems.push(format!(
                "{}:1: generic operations may not introduce trust",
                source.path
            ));
        }
    }
    problems
}

#[test]
fn generic_dispatch_uses_the_checked_interfaces_and_callbacks() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    for (file, before, after) in [
        (
            "lib.rs",
            "pub mod generics;",
            "#[path = \"other.rs\"] pub mod generics;",
        ),
        (
            "lib.rs",
            "pub mod generics;",
            "mod other { use crate::frames; #[cfg(not(verus_keep_ghost))] pub mod generics; }",
        ),
        (
            "lib.rs",
            "pub mod generic_ordering {",
            "mod generic_ordering {",
        ),
        (
            "lib.rs",
            "use crate::verus::downstream_publication::",
            "use crate::verus::other::",
        ),
        ("generics/mod.rs", "base/execution.rs", "base/copy.rs"),
        (
            "generics/mod.rs",
            "pub use frame_sink::FrameSink;",
            "pub use other::FrameSink;",
        ),
        (
            "generics/lattice.rs",
            "mod source;",
            "#[cfg(test)] mod source;",
        ),
        (
            "generics/lattice/source.rs",
            "defaults::refuse(callback)",
            "Ok(())",
        ),
        (
            "generics/lattice/interceptor.rs",
            "defaults::ignore(upstream);",
            "",
        ),
        (
            "generics/lattice/receiver.rs",
            "defaults::invoke(action);",
            "drop(action);",
        ),
        (
            "generics/frame_pusher.rs",
            "defaults::forward(frame, self)",
            "drop(frame)",
        ),
        ("generics/cloneable.rs", "defaults::ready()", "false"),
        (
            "generics/drain_count.rs",
            "change::<false, true>()",
            "change::<false, false>()",
        ),
        (
            "generics/drain_count.rs",
            "previous == CLOSED | 1",
            "previous == 1",
        ),
        (
            "generics/drain_count.rs",
            "self.state.read(Ordering::Acquire)",
            "self.state.read(Ordering::Relaxed)",
        ),
        (
            "generics/drain_count/state.rs",
            "self.word.compare_exchange_weak(",
            "other.compare_exchange_weak(",
        ),
        (
            "generics/source_cell.rs",
            "self.inside.claim(token)",
            "Ok(())",
        ),
        (
            "generics/source_cell.rs",
            "cell.inside.release_seq_cst();",
            "cell.inside.release();",
        ),
        ("generics/source_cell.rs", "self.cell.inside.release();", ""),
        (
            "generics/source_cell/claim.rs",
            "0, token, Ordering::SeqCst",
            "0, token, Ordering::Relaxed",
        ),
        (
            "generics/key_slot.rs",
            "self.home.take()",
            "std::ptr::null_mut()",
        ),
        (
            "generics/key_slot.rs",
            "self.home.put(key.into_raw())",
            "std::ptr::null_mut()",
        ),
        (
            "generics/key_slot.rs",
            "drop(unsafe { TypedFrame::<K>::from_raw(previous) });",
            "",
        ),
        ("generics/key_slot.rs", "disarm(&mut key);", ""),
        (
            "generics/key_slot.rs",
            "self.home.take_for_drop()",
            "std::ptr::null_mut()",
        ),
        ("generics/key_slot.rs", "self.state.delay(", "other.delay("),
        (
            "generics/key_slot/home.rs",
            "self.word.compare_exchange(",
            "other.compare_exchange(",
        ),
        ("generics/key_slot/pacing.rs", "deadline(now, wait)", "now"),
        (
            "generics/downstream_slot.rs",
            "if !self.publication.admit()",
            "if false",
        ),
        (
            "generics/downstream_slot.rs",
            "if self.publication.publish()",
            "if false",
        ),
        (
            "generics/downstream_slot.rs",
            "if self.publication.observe()",
            "if true",
        ),
        (
            "generics/downstream_slot.rs",
            "receiver.add_upstream(source);",
            "",
        ),
        (
            "generics/downstream_slot.rs",
            "executor.run_batch(frames)",
            "frames.clear()",
        ),
        (
            "generics/downstream_slot/publication.rs",
            "self.complete.read(Ordering::Acquire",
            "self.complete.read(Ordering::Relaxed",
        ),
        (
            "generics/downstream_slot/publication.rs",
            "self.live.store_event(true, Ordering::SeqCst",
            "self.live.store_event(false, Ordering::Relaxed",
        ),
        (
            "generics/downstream_slot/publication.rs",
            "self.live.swap_sc_event(false,",
            "self.live.swap_sc_event(true,",
        ),
        (
            "generics/downstream_slot/publication.rs",
            "self.word.compare_exchange_sc_event(",
            "other.compare_exchange_sc_event(",
        ),
        ("generics/executor.rs", "FrameBox::is_alive", "|_| true"),
        (
            "generics/executor.rs",
            "FrameError::is_cancelled",
            "|_| false",
        ),
        (
            "generics/executor.rs",
            "time_execute(|| self.execute(live))",
            "Ok(())",
        ),
        (
            "generics/executor.rs",
            "frames.drain(..)",
            "frames.drain(1..)",
        ),
        (
            "generics/executor.rs",
            "execution::recover(",
            "other::recover(",
        ),
        (
            "generics/executor.rs",
            "catch_unwind(AssertUnwindSafe(finalizer))",
            "Ok(())",
        ),
        ("generics/executor.rs", "drop(payload)", "forget(payload)"),
        (
            "generics/executor.rs",
            "TypeId::of::<E>()",
            "TypeId::of::<DefaultExecutor>()",
        ),
        ("generics/base/execution.rs", "dead(frame);", "drop(frame);"),
        ("generics/base/batch.rs", "iter.next()", "None"),
        (
            "generics/base/defaults.rs",
            "dispatch_owner as forward",
            "other as forward",
        ),
        (
            "generics/base/defaults.rs",
            "ignore(deadline);",
            "drop(deadline);",
        ),
        (
            "generics/mod.rs",
            "use crate::frames::runnable::invoke;",
            "use crate::frames::other::invoke;",
        ),
        (
            "verus/mod.rs",
            "use runnable_task::run as invoke;",
            "use alternate::run as invoke;",
        ),
        (
            "verus/mod.rs",
            "use frame_ownership::{discard, dispatch_owner};",
            "use alternate::{discard, dispatch_owner};",
        ),
    ] {
        let path = format!("euhedral-core/src/{file}");
        let index = sources.iter().position(|s| s.path == path).unwrap();
        let original = sources[index].text.clone();
        assert!(original.contains(before), "{path}: {before}");
        sources[index].text = original.replacen(before, after, 1);
        assert!(
            problems(&sources)
                .iter()
                .any(|issue| issue.starts_with(&path)),
            "{path}: {before}"
        );
        sources[index].text = original;
    }
}

#[test]
fn generic_annotations_belong_only_to_their_checked_operations() {
    for (path, attribute, signature) in [
        (EXECUTION, "prophetic", "spec fn dispatched"),
        (
            "euhedral-core/src/generics/drain_count/state.rs",
            "exec_allows_no_decreases_clause",
            "fn retry",
        ),
    ] {
        let text = super::workspace::read_source(&super::workspace::workspace().join(path));
        let rejected = |path: &str, text: &str| {
            super::rules::proven_problems(path, &tokens(text), false, true, None)
                .iter()
                .any(|(_, issue)| issue.contains(attribute))
        };
        assert!(!rejected(path, &text));
        assert!(rejected("another.rs", &text));
        assert!(rejected(path, &text.replace(signature, "fn alternate")));
    }
}

#[test]
fn an_extra_generic_helper_cannot_introduce_unchecked_code() {
    let (_, _, mut sources) = super::read_workspace();
    let path = format!("{ROOT}verus/extra.rs");
    sources.push(Source {
        path: path.clone(),
        member: "euhedral-core".to_owned(),
        text: format!("{}fn extra() {{}}", super::TRUSTED),
    });
    assert!(
        problems(&sources)
            .iter()
            .any(|issue| issue.starts_with(&path))
    );
}

#[test]
fn key_permissions_and_clock_arithmetic_are_confined_to_their_own_modules() {
    for (allowed, import) in [
        ("home", "vstd::raw_ptr::PointsTo"),
        ("pacing", "vstd::std_specs::bits::axiom_u128_leading_zeros"),
        ("pacing", "vstd::std_specs::bits::u128_leading_zeros"),
    ] {
        let body = tokens(&format!("use {import};"));
        for module in ["home", "pacing"] {
            let path = format!("{ROOT}key_slot/{module}.rs");
            let issues = super::rules::proven_problems(&path, &body, false, true, None);
            assert_eq!(
                issues.is_empty(),
                module == allowed,
                "{path}: {import}, {issues:?}"
            );
        }
    }
}
