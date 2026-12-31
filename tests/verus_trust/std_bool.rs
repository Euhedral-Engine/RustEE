//! The standard Boolean and its proof must select the same operation and arguments.

use super::rules::unconditional_item_start;
use super::{read_source, sha256, tokens, workspace};

const MODEL: &str = "euhedral-weak-memory/src/atomic_weak.rs";
const BRIDGE: &str = "euhedral-weak-memory/src/atomic_weak/std_bool.rs";

// The generated manifest can be refreshed. Review the two builds together before changing this pin.
const BINDING: &str = "c71151b377a84eeffaaa649fe6fc504078fb7c1eed9e3d3e65b3575c5665212a";

fn matches_binding(model: &str, bridge: &str) -> bool {
    let items = tokens(model);
    unconditional_item_start(&items, &tokens("pub mod std_bool;")).is_some()
        && items.iter().filter(|t| t.text == "std_bool").count() == 1
        && sha256(bridge.as_bytes()) == BINDING
}

#[test]
fn standard_boolean_access_preserves_the_location_value_and_order() {
    let model = read_source(&workspace().join(MODEL));
    let bridge = read_source(&workspace().join(BRIDGE));
    assert!(
        matches_binding(&model, &bridge),
        "review the standard Boolean binding"
    );
    for (expected, altered) in [
        (
            "core::sync::atomic::AtomicBool",
            "core::sync::atomic::AtomicU8",
        ),
        ("super::PAtomicWeakBool", "super::PAtomicWeakU8"),
        ("#[verus_spec(atomic =>", "#[verus_spec(replaced =>"),
        ("proof_with! { |= read }", "proof_with! { |= other }"),
        ("proof_with! { |= write }", "proof_with! { |= other }"),
        ("AtomicBool::new(value)", "AtomicBool::new(!value)"),
        ("atomic.load(order)", "other.load(order)"),
        ("atomic.load(order)", "atomic.load(Ordering::Relaxed)"),
        ("atomic.store(value, order)", "atomic.store(!value, order)"),
        (
            "atomic.store(value, order)",
            "atomic.store(value, Ordering::Relaxed)",
        ),
        ("atomic.load(order, Tracked", "other.load(order, Tracked"),
        (
            "atomic.store(value, order, Tracked",
            "atomic.store(!value, order, Tracked",
        ),
    ] {
        let changed = bridge.replacen(expected, altered, 1);
        assert!(!matches_binding(&model, &changed), "accepted {altered}");
    }
    for altered in [
        r#"#[path = "other.rs"] pub mod std_bool;"#,
        r#"/* pub mod std_bool; */ #[path = "other.rs"] pub mod  std_bool;"#,
        r#"/* pub mod std_bool; */ #[path = "other.rs"] pub mod r#std_bool;"#,
        r#"pub mod std_bool; #[cfg(test)] pub mod r#std_bool;"#,
        "mod alternate { pub mod std_bool; }",
    ] {
        let redirected = model.replace("pub mod std_bool;", altered);
        assert!(!matches_binding(&redirected, &bridge), "accepted {altered}");
    }
}
