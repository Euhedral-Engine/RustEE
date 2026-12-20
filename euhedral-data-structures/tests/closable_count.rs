use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use std::panic::{self, AssertUnwindSafe};

/// Names one item for every type, and a second one for `Sync` types, so naming it for a `Sync` type is ambiguous and
/// does not compile.
trait AmbiguousIfSync<Which> {
    fn some_item() {}
}

impl<T: ?Sized> AmbiguousIfSync<()> for T {}

impl<T: ?Sized + Sync> AmbiguousIfSync<u8> for T {}

fn assert_send<T: Send>() {}

// A `Leaving` is for one thread at a time: it may move to another thread but is not `Sync`.
const _: fn() = || {
    assert_send::<Leaving<'static>>();
    let _ = <Leaving<'static> as AmbiguousIfSync<_>>::some_item;
};

#[test]
fn a_guard_leaves_what_it_holds_once_when_dropped() {
    let count = ClosableCount::new();
    for _ in 0..3 {
        assert!(count.enter());
    }
    {
        let leaving = Leaving::new(&count);
        leaving.add(1);
        leaving.add(1);
        assert_eq!(leaving.held(), 2);
        assert_eq!(count.count(), 3);
    }
    assert_eq!(count.count(), 1);
}

#[test]
fn a_guard_leaves_when_it_unwinds() {
    let count = ClosableCount::new();
    assert!(count.enter());
    let unwound = panic::catch_unwind(AssertUnwindSafe(|| {
        let leaving = Leaving::new(&count);
        leaving.add(1);
        panic!("the holder failed");
    }));
    assert!(unwound.is_err());
    assert_eq!(count.count(), 0);
    assert!(count.close_if_empty());
}

#[test]
fn a_guard_leaves_early_once_and_a_kept_guard_leaves_nothing() {
    let count = ClosableCount::new();
    assert!(count.enter());
    assert!(count.enter());
    let leaving = Leaving::new(&count);
    leaving.add(1);
    leaving.leave_now();
    assert_eq!(leaving.held(), 0);
    assert_eq!(count.count(), 1);
    leaving.add(1);
    leaving.keep();
    drop(leaving);
    assert_eq!(count.count(), 1, "kept entries stay in");
}
