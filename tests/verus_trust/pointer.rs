//! Pin the trusted pointer operations to their native atomics and order arguments.

use super::rules::unconditional_item_start;
use super::{read_source, sha256, tokens, workspace};

const POINTER: &str = "353dbb82d825538f8f0dd89977b602156506fc3602828fd687946925f4a5a6a9";

fn matches_binding(model: &str, pointer: &str) -> bool {
    let items = tokens(model);
    let mount = "#[path = \"atomic_weak/pointer.rs\"]\nmod pointer;";
    unconditional_item_start(&items, &tokens(mount)).is_some_and(|start| {
        model
            .lines()
            .skip(items[start].line - 1)
            .take(2)
            .eq(mount.lines())
    }) && unconditional_item_start(
        &items,
        &tokens("pub use pointer::{PAtomicWeakPtr, PeekPublication};"),
    )
    .is_some()
        && sha256(pointer.as_bytes()) == POINTER
}

#[test]
fn pointer_exchange_preserves_the_observed_pointer_and_the_requested_order() {
    let model = read_source(&workspace().join("euhedral-weak-memory/src/atomic_weak.rs"));
    let pointer = read_source(&workspace().join("euhedral-weak-memory/src/atomic_weak/pointer.rs"));
    assert!(matches_binding(&model, &pointer));
    assert!(!matches_binding(
        &model.replace("atomic_weak/pointer.rs", "other.rs"),
        &pointer
    ));
    for (before, after) in [
        (
            "self.atomic.swap(value, order)",
            "self.atomic.swap(value, Ordering::Relaxed)",
        ),
        (
            "self.atomic.compare_exchange(expected, value",
            "self.atomic.compare_exchange_weak(expected, value",
        ),
        (
            "expected, value, Ordering::AcqRel, Ordering::Relaxed",
            "expected, value, Ordering::Release, Ordering::Relaxed",
        ),
        (
            "previous.addr() != expected.addr()",
            "previous.addr() == expected.addr()",
        ),
        ("update@.weak == Some(false)", "update@.weak == Some(true)"),
    ] {
        assert!(pointer.contains(before), "{before}");
        assert!(
            !matches_binding(&model, &pointer.replacen(before, after, 1)),
            "{before}"
        );
    }
}
