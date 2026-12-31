//! Check the native actors and closures that bind frame proofs to the runtime.

use super::rules::{
    method_sha, unconditional_item_start, unconditional_module_item, unconditional_private_module,
    unique_item_body, unique_item_start,
};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const BATCH: &str = "euhedral-core/src/frames/batch.rs";

// The adapters bind imports, dispatch implementations, and callback effects.
const ADAPTERS: &[(&str, &str)] = &[
    (
        "array.rs",
        "26eff9fc2888ad029512a257e519c1deb68fc3525420b3b17774ecf1de7dbca7",
    ),
    (
        "collection.rs",
        "5072529e1844b2734baddb5807240dc871e4b6786c5a0478625fc5a947ce616d",
    ),
    (
        "benchmark.rs",
        "87f490dcdb9b330f1b36518d3d78d0d92eeb8915a51ab94da9b06e4328c7b59b",
    ),
    (
        "callback.rs",
        "5a5bc0dfbe41ac0c48bbe8597e344ecfe3b8a2357843cf251aba20a0e96a112e",
    ),
    (
        "once.rs",
        "3a27fa4bf736a6b80371792042c0416b5ebef4d93d022ab8208e4a4d4f702803",
    ),
    (
        "runnable.rs",
        "cc948ff602237449fd02f852bb3d8eaaf2e19fec407d49556f23001b640c0d72",
    ),
    (
        "pipeline.rs",
        "0010b8ae9e1c4e91586ea4bd576002f77cf9c77fe84929daf761ec0b30570786",
    ),
    (
        "step.rs",
        "14febecb207121207834ab0cc99e0a9c5c46ba14738e3e99f68aa2ae0ee97cc4",
    ),
];
const ADVANCE: &str = "d745e659afae51664f05ef175991078d160034493503807077b73be1826c4f2a";

pub(super) fn allows_batch_annotation(
    path: &str,
    body: &[Token],
    start: usize,
    attribute: &str,
) -> bool {
    if path != BATCH {
        return false;
    }
    let verus_head = "verus! {";
    let head = tokens(verus_head);
    let Some(verus_start) = unconditional_item_start(body, &head) else {
        return false;
    };
    let Some(verus) = unique_item_body(body, verus_head) else {
        return false;
    };
    let verus_start = verus_start + head.len();
    let at = |scope: &[Token], offset: usize, signature: &str, prefix: &str| {
        let declaration = tokens(&format!("{prefix} #[verifier::{attribute}] {signature}"));
        unconditional_item_start(scope, &declaration)
            .is_some_and(|index| offset + index + tokens(prefix).len() == start)
    };
    match attribute {
        "exec_allows_no_decreases_clause" => at(
            verus,
            verus_start,
            "pub(super) fn execute<I: Iterator, E>(",
            "#[inline]",
        ),
        "prophetic" => {
            if at(
                verus,
                verus_start,
                "pub(super) closed spec fn valid<I: Iterator, E>(",
                "",
            ) {
                return true;
            }
            let cursor_head = "mod cursor {";
            let impl_head =
                "impl<I: Iterator, E, S: Fn(I::Item) -> Option<Result<(), E>>> Cursor<I, E, S> {";
            let Some(cursor_start) = unconditional_item_start(verus, &tokens(cursor_head)) else {
                return false;
            };
            let Some(cursor) = unique_item_body(verus, cursor_head) else {
                return false;
            };
            let Some(impl_start) = unconditional_item_start(cursor, &tokens(impl_head)) else {
                return false;
            };
            unique_item_body(cursor, impl_head).is_some_and(|implementation| {
                at(
                    implementation,
                    verus_start
                        + cursor_start
                        + tokens(cursor_head).len()
                        + impl_start
                        + tokens(impl_head).len(),
                    "pub(super) closed spec fn matches(&self, initial: &I, step: S) -> bool {",
                    "",
                )
            })
        }
        _ => false,
    }
}

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let source = |path: &str| sources.iter().find(|source| source.path == path);
    let mut problems = Vec::new();
    if !source("euhedral-core/src/lib.rs").is_some_and(|source| {
        unique_item_start(
            &tokens(&source.text),
            &tokens("; #[cfg(not(verus_keep_ghost))] pub mod frames;"),
        )
        .is_some()
    }) {
        problems.push("euhedral-core/src/lib.rs:1: missing public native frame module".to_owned());
    }
    for (file, expected) in ADAPTERS {
        let path = format!("euhedral-core/src/frames/{file}");
        if !source(&path).is_some_and(|source| sha256(source.text.as_bytes()) == *expected) {
            problems.push(format!(
                "{path}:1: frame adapter differs from its reviewed native bindings"
            ));
        }
    }
    if !source("euhedral-core/src/frames/mod.rs").is_some_and(|source| {
        let body = tokens(&source.text);
        ADAPTERS.iter().all(|(file, _)| {
            let module = file.trim_end_matches(".rs");
            unconditional_item_start(&body, &tokens(&format!("pub mod {module};"))).is_some()
        })
            && unconditional_private_module(&body, "mod batch;")
            && unconditional_module_item(
                &body,
                "#[allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: batch Frame::execute helper for ArrayFrame and CollectionFrame\")] fn execute_all<'a>(frames: impl IntoIterator<Item = &'a mut FrameBox>) -> Result<(), FrameError> {",
                "batch::execute(frames.into_iter(), |frame| { batch::execute_live(frame, |frame| frame.is_alive(), |frame| frame.execute()) }).0 }",
            )
    }) {
        problems.push("euhedral-core/src/frames/mod.rs:1: execute_all must dispatch live frames through batch".to_owned());
    }
    if !source(BATCH).is_some_and(|source| {
        method_sha(
            &source.text.lines().collect::<Vec<_>>(),
            &tokens(&source.text),
            "advance",
            Some(","),
        )
        .as_deref()
            == Some(ADVANCE)
    }) {
        problems.push(format!(
            "{BATCH}:1: Cursor::advance must take one next and at most one step"
        ));
    }
    problems
}

#[test]
fn native_frame_bindings_reject_missing_or_redirected_calls() {
    let (_, _, mut sources) = super::read_workspace();
    assert!(problems(&sources).is_empty(), "{:?}", problems(&sources));
    for (file, before, after) in [
        ("array.rs", "execute_all(self.frames.iter_mut())", "Ok(())"),
        (
            "collection.rs",
            "execute_all(&mut self.frames)",
            "execute_all(&mut [])",
        ),
        ("mod.rs", "frame.execute()", "Ok(())"),
        (
            "mod.rs",
            "pub mod array;",
            "#[path = \"copy.rs\"] pub mod array;",
        ),
        ("mod.rs", "pub mod collection;", ""),
        ("pipeline.rs", "report(", "discard("),
        ("step.rs", "retire(", "drop("),
        (
            "batch.rs",
            "let next = self.iter.next();",
            "self.iter.next(); let next = self.iter.next();",
        ),
        (
            "batch.rs",
            "let result = (self.step)(frame);",
            "(self.step)(frame); let result = (self.step)(frame);",
        ),
        (
            "batch.rs",
            "let next = self.iter.next();",
            "let next = None;",
        ),
    ] {
        let path = format!("euhedral-core/src/frames/{file}");
        let target = sources
            .iter_mut()
            .find(|source| source.path == path)
            .unwrap();
        assert!(target.text.contains(before), "{path}: {before}");
        let altered = target.text.replace(before, after);
        let saved = std::mem::replace(&mut target.text, altered);
        assert!(!problems(&sources).is_empty(), "{path}: {before}");
        sources
            .iter_mut()
            .find(|source| source.path == path)
            .unwrap()
            .text = saved;
    }
}

#[test]
fn frame_batch_annotations_belong_only_to_the_original_declarations() {
    let (_, _, sources) = super::read_workspace();
    let batch = &sources
        .iter()
        .find(|source| source.path == BATCH)
        .unwrap()
        .text;
    for (attribute, replacement) in [
        (
            "exec_allows_no_decreases_clause",
            ("fn execute<I:", "fn bypass<I:"),
        ),
        ("prophetic", ("spec fn valid<I:", "spec fn bypass<I:")),
        (
            "prophetic",
            ("spec fn matches(&self", "spec fn bypass(&self"),
        ),
    ] {
        let (before, after) = replacement;
        assert!(batch.contains(before));
        let changed = batch.replace(before, after);
        let issues = super::rules::proven_problems(BATCH, &tokens(&changed), false, true, None);
        assert!(issues.iter().any(|(_, issue)| issue.contains(attribute)));
    }
}
