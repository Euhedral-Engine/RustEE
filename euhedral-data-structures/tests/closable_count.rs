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
fn entries_count_in_and_out() {
    let count = ClosableCount::new();
    assert_eq!(count.count(), 0);
    assert!(count.enter());
    assert!(count.enter());
    assert_eq!(count.count(), 2);
    count.leave(1);
    assert_eq!(count.count(), 1);
    count.leave(0);
    assert_eq!(count.count(), 1);
    assert!(!count.is_closed());
}

#[test]
fn close_if_empty_closes_only_at_zero() {
    let count = ClosableCount::new();
    assert!(count.enter());
    assert!(!count.close_if_empty(), "one entry is in");
    assert!(!count.is_closed());
    count.leave(1);
    assert!(count.close_if_empty());
    assert!(count.is_closed());
    assert!(!count.close_if_empty(), "already closed");
}

#[test]
fn a_refused_entry_is_not_undone_and_the_count_stays_closed() {
    let count = ClosableCount::new();
    assert!(count.close_if_empty());
    assert!(!count.enter());
    assert!(!count.enter());
    assert!(count.is_closed());
    assert_eq!(count.count(), 2);
}

#[test]
fn close_keeps_the_entries_and_leaving_them_stays_closed() {
    let count = ClosableCount::new();
    assert!(count.enter());
    assert!(count.enter());
    count.close();
    assert!(count.is_closed());
    assert_eq!(count.count(), 2);
    count.leave(2);
    assert!(count.is_closed());
    assert_eq!(count.count(), 0);
    assert!(!count.enter());
    assert!(!count.close_if_empty());
}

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
