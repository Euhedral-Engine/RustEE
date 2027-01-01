//! Keep the native generic interfaces bound to the checked operations.

use super::labels::{Label, label};
use super::rules::{unconditional_item_start, unique_item_start};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const ROOT: &str = "euhedral-core/src/generics/";
const EXECUTION: &str = "euhedral-core/src/generics/base/execution.rs";

// Include imports, path literals, erased arguments, callbacks and unwind handlers.
const BINDINGS: &[(&str, &str)] = &[
    (
        "mod.rs",
        "7f0660c39c289299421ff6571b73eee518c9f06432571118a69558b491e8a3ec",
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
        "482e4cc98d48316745ffa201f9a76f8c49db1f48b58729705f0e1f2ba1b1c804",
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
        "02719a2026b697a8a78836c41b505d57758ba41b8f99fff9d349d2256aa941bf",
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
        "c130d0694231538c7ddff0e38d69a27d7cacd8a9b8bbc0178f52d50fa8355fe5",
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
        "3c7d6db02defbb5d6460ad9cb464165bfd075d3212136f6ca5d9e1f64124499c",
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
        unique_item_start(
            &body,
            &tokens("; #[cfg(not(verus_keep_ghost))] pub mod generics;"),
        )
        .is_some()
            && unique_item_start(&body, &tokens("mod generics;")).is_some()
    }) {
        problems
            .push("euhedral-core/src/lib.rs:1: missing public native generics module".to_owned());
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
        ("generics/base/defaults.rs", "action();", "drop(action);"),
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
