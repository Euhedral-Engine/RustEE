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

// Keep the stock receiver on AbstractExecutor's run and run_batch defaults.
const DEFAULT_EXECUTOR: &str = "45daca776f2dcc23f32163b734bb564749cc4d66dd5f8178ee43e699801bbf4a";

// The executor and the pool depend on these native unwind boundaries.
const UNWIND_BINDINGS: &[(&str, &str)] = &[
    (
        "euhedral-core/src/utils/mod.rs",
        "82fcfaf186dd224fbaa05b7d432c54ecb6b1a2d98cbb4c9ad479740844c558a1",
    ),
    (
        "euhedral-core/src/utils/task_pool.rs",
        "19ab14d5aa6b56fb843d100f591681e8437b4e6234ff58b4cfa8b9778b963640",
    ),
];

// Pin native calls, erased arguments and each client of the checked operations.
const BINDINGS: &[(&str, &str)] = &[
    (
        "mod.rs",
        "31d6d9c8bd78967c39429ee02c20fac925925c65830a20ecae4a25fbc97d5504",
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
        "82b26b9ff455d05559fdf608adb21ea4a05a3a18314e0a2ac1ef2595070e8f53",
    ),
    (
        "lattice/source.rs",
        "546925df555eeb3fc526bcdfedc083e043cef720d6fd2cf8e7cd52069fe5cb39",
    ),
    (
        "lattice/terminal.rs",
        "223b7366d4fb1bef79f1136d4da6285d61b51b230a64f057511a312d9c4476d6",
    ),
    (
        "cloneable.rs",
        "9f5a5ffeafa000eee9098dd6ad77124965f78f9de4eaab1f273aaf6845b7281d",
    ),
    (
        "frame_pusher.rs",
        "5f6b4228255c8b1e5e24e076e5718359638abf91e8a62ef2378f3b6376eb90a1",
    ),
    (
        "frame_sink.rs",
        "6ff7ec1275d6965f38aaa95b9927a46d9b1ff3c816e0d701a516507772c66ab8",
    ),
    (
        "executor.rs",
        "16b3f44a76f7096b38f6bf6544ea0728726fed9cea1df8585e7036d962ca84cf",
    ),
    (
        "base/defaults.rs",
        "850778a66e8fae38836ca87b08aa91eee4c9a29b5ec593993e97a8e888731aae",
    ),
    (
        "base/execution.rs",
        "7b9aefebf40f77a71dab39b54ee5982ff5419b32dbb8eaa0cd3b11d712b392a9",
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
        "879910a6840bb66895909337379c57d8df4bb450310bb397cc7aae1ce267d154",
    ),
    (
        "source_cell.rs",
        "3bb555e3036be9db6a652c12c213b9a894cda5508cff967aebde24b05d3cfa45",
    ),
    (
        "source_cell/claim.rs",
        "3bfabe3344cc9ccbeb565444c20b6a0bec2f461dfbbe67698efbf168cf313b83",
    ),
    (
        "key_slot.rs",
        "99efad090f0996089e8664577cab78c6d196f1c5e88ec560dcc8dbba2ea58025",
    ),
    (
        "key_slot/home.rs",
        "08c30f53da643fd5d73ffbab033e0d72dc82b6f7849ac40bd6301107c0a5a055",
    ),
    (
        "key_slot/pacing.rs",
        "468ddd5f80ebe8e51926be96faa3c9be682d0b7a8790c5d0f0e2644f90e30f9e",
    ),
    (
        "downstream_slot.rs",
        "7ce744625280797560211744c6ecf562d1ed20e17862b009be28212e7d141b97",
    ),
    (
        "downstream_slot/publication.rs",
        "789eef0f41287fd68d60b175a6920327be3cb3cc7dfa3654dd02df5cba6911ee",
    ),
    (
        "verus/interfaces.rs",
        "210a9176e8805f1fd3a45919584bd03eefe79b7ba5747fae27219515871db56c",
    ),
    (
        "verus/executor.rs",
        "bf389188932e2e3fe61e22006adc7bcdae6ab117d01bb6f4add8a89b455ebb44",
    ),
    (
        "downstream_slot/verus/order.rs",
        "2655dd5abd1bf18d905d9673ad4253f43e816b4c38a91019ec38a78e7a2088e9",
    ),
    (
        "drain_count/verus/history.rs",
        "ff0cf8e0177dbcb48c8783c5e5569efdf67e3ecd94cba9669f6e780ebe6f7a8f",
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
            && unconditional_item_start(items, &tokens("#[cfg(not(verus_keep_ghost))] pub mod impls;")).is_some()
            && unique_item_start(items, &tokens("mod impls;")).is_some()
            && unconditional_item_start(items, &tokens("#[cfg(not(verus_keep_ghost))] pub mod utils;")).is_some()
            && unique_item_start(items, &tokens("mod utils;")).is_some()
            && unconditional_module_item(
                items, "#[cfg(verus_keep_ghost)] pub mod generic_ordering {",
                "pub mod downstream {
                    pub use crate::verus::downstream_publication::{Finish, Notice, Post, Publication, Writer, actual, order, sc_write,};
                }
                pub mod drain {
                    pub use crate::verus::drain_state::{CLOSED, Change, Decision, ResultOfChange, State, acquires, permitted,};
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
            .push("euhedral-core/src/lib.rs:1: expected the native generics, impls and utils modules and public proof handles".to_owned());
    }
    let impls = "euhedral-core/src/impls/mod.rs";
    if !source(impls).is_some_and(|root| {
        let body = tokens(&root.text);
        unconditional_item_start(&body, &tokens("pub mod default_executor;")).is_some()
            && unique_item_start(&body, &tokens("mod default_executor;")).is_some()
            && unconditional_item_start(
                &body,
                &tokens("pub use default_executor::DefaultExecutor;"),
            )
            .is_some()
    }) {
        problems.push(format!(
            "{impls}:1: expected the stock DefaultExecutor export"
        ));
    }
    let executor = "euhedral-core/src/impls/default_executor.rs";
    if !source(executor).is_some_and(|s| sha256(s.text.as_bytes()) == DEFAULT_EXECUTOR) {
        problems.push(format!(
            "{executor}:1: stock dispatch must inherit the checked run and run_batch defaults"
        ));
    }
    let proof_root = "euhedral-core/src/verus/mod.rs";
    if !source(proof_root).is_some_and(|root| {
        let body = tokens(&root.text);
        [
            "use frame_ownership::{discard, dispatch_owner, on_error};",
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
    for (path, digest) in UNWIND_BINDINGS {
        if !source(path).is_some_and(|source| sha256(source.text.as_bytes()) == *digest) {
            problems.push(format!(
                "{path}:1: native unwind recovery differs from its reviewed bindings"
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
            "pub mod utils;",
            "#[path = \"other.rs\"] pub mod utils;",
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
            "if !self.publication.reserve()",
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
            "AbstractExecutor::run(executor.as_ref(), frame)",
            "executor.run(frame)",
        ),
        (
            "generics/downstream_slot.rs",
            "AbstractExecutor::run_batch(executor.as_ref(), frames)",
            "executor.run_batch(frames)",
        ),
        (
            "generics/downstream_slot.rs",
            "AbstractExecutor::run(executor, frame)",
            "executor.run(frame)",
        ),
        (
            "generics/downstream_slot.rs",
            "AbstractExecutor::run_batch(executor.as_ref(), frames)",
            "frames.clear()",
        ),
        (
            "generics/downstream_slot/publication.rs",
            "out = (done, event, thread);",
            "out = (!done, event, thread);",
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
        (
            "generics/base/execution.rs",
            "use super::on_error as report_unwind;",
            "use super::other as report_unwind;",
        ),
        (
            "generics/executor.rs",
            "finalize(|| finish_error_unchecked(frame, error))",
            "finish_error_unchecked(frame, error)",
        ),
        (
            "generics/executor.rs",
            r#"contain_unwind(|| log::error!("{message}"))"#,
            r#"log::error!("{message}")"#,
        ),
        (
            "generics/executor.rs",
            "discard_panic_payload(payload);",
            "drop(payload);",
        ),
        ("utils/mod.rs", "drop(payload)", "forget(payload)"),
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
            "use frame_ownership::{discard, dispatch_owner, on_error};",
            "use alternate::{discard, dispatch_owner, on_error};",
        ),
        (
            "lib.rs",
            "pub mod impls;",
            "#[path = \"alternate.rs\"] pub mod impls;",
        ),
        (
            "impls/mod.rs",
            "pub mod default_executor;",
            "#[path = \"alternate.rs\"] pub mod default_executor;",
        ),
        (
            "impls/mod.rs",
            "pub use default_executor::DefaultExecutor;",
            "pub use other::DefaultExecutor;",
        ),
        (
            "impls/default_executor.rs",
            "impl AbstractExecutor for DefaultExecutor {",
            "impl AbstractExecutor for DefaultExecutor { fn run(&self, frame: FrameBox) { drop(frame); }",
        ),
        (
            "impls/default_executor.rs",
            "impl AbstractExecutor for DefaultExecutor {",
            "impl AbstractExecutor for DefaultExecutor { fn run_batch(&self, frames: &mut Vec<FrameBox>) { frames.clear(); }",
        ),
        (
            "generics/downstream_slot/verus/order.rs",
            "pub proof fn notification_owner",
            "pub(crate) proof fn notification_owner",
        ),
    ] {
        rejects_change(&mut sources, file, before, after);
    }
}

fn rejects_change(sources: &mut [Source], file: &str, before: &str, after: &str) {
    let path = format!("euhedral-core/src/{file}");
    let index = sources.iter().position(|s| s.path == path).unwrap();
    let original = sources[index].text.clone();
    assert!(original.contains(before), "{path}: {before}");
    sources[index].text = original.replacen(before, after, 1);
    assert!(
        problems(sources)
            .iter()
            .any(|issue| issue.starts_with(&path)),
        "{path}: {before}"
    );
    sources[index].text = original;
}

#[test]
fn each_generic_client_keeps_its_proof_obligations() {
    let (_, _, mut sources) = super::read_workspace();
    let initial = problems(&sources);
    assert!(initial.is_empty(), "{initial:?}");
    for (file, proof) in [
        (
            "generics/verus/interfaces.rs",
            "proof fn serialization_runs_the_supplied_action",
        ),
        (
            "generics/verus/executor.rs",
            "proof fn an_error_retains_its_frame_and_payload",
        ),
        (
            "generics/downstream_slot/verus/order.rs",
            "pub proof fn notification_owner",
        ),
        (
            "generics/drain_count/verus/history.rs",
            "pub proof fn acquires",
        ),
    ] {
        let path = format!("euhedral-core/src/{file}");
        let text = &sources.iter().find(|s| s.path == path).unwrap().text;
        let definition = &text[text.find(proof).unwrap()..];
        let end = definition.find("\n}\n").unwrap() + 3;
        let deleted = definition[..end].to_owned();
        rejects_change(&mut sources, file, &deleted, "");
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

#[test]
fn publication_resources_stay_with_their_checked_owners() {
    for (file, resource, algebra) in [
        ("downstream_slot/publication.rs", true, true),
        ("downstream_slot/verus/order.rs", false, true),
        ("drain_count/verus/history.rs", false, false),
    ] {
        let path = format!("{ROOT}{file}");
        for (name, allowed) in [("Resource", resource), ("ResourceAlgebra", algebra)] {
            let body = tokens(&format!("use vstd::resource::algebra::{name};"));
            let issues = super::rules::proven_problems(&path, &body, false, true, None);
            assert_eq!(issues.is_empty(), allowed, "{path}: {name}, {issues:?}");
        }
    }
}
