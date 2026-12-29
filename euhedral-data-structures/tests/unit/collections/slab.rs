use super::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn a_slab_is_empty_and_reusable_if_clear_unwinds() {
    struct Value(bool);

    impl Drop for Value {
        fn drop(&mut self) {
            assert!(!self.0, "the value's destructor failed");
        }
    }

    let mut slab = Slab::with_capacity(2);
    let vacant = slab.insert(Value(false)).ok().expect("reserved slot");
    assert!(slab.insert(Value(true)).is_ok());
    drop(slab.remove(vacant));

    let clear = catch_unwind(AssertUnwindSafe(|| slab.clear()));
    assert!(clear.is_err());
    assert!(slab.is_empty());
    assert_eq!(slab.next_index(), 0);
    assert_eq!(slab.insert(Value(false)).ok(), Some(0));
}

#[test]
fn dropping_a_partial_drain_leaves_reserved_slots_reusable_during_unwind() {
    struct Payload(bool);

    impl Drop for Payload {
        fn drop(&mut self) {
            assert!(!self.0, "payload destructor unwound");
        }
    }

    let mut slab = Slab::with_capacity(3);
    assert!(slab.insert(Payload(false)).is_ok());
    assert!(slab.insert(Payload(true)).is_ok());
    assert!(slab.insert(Payload(false)).is_ok());

    let failure = catch_unwind(AssertUnwindSafe(|| {
        let mut drain = slab.drain();
        assert_eq!(drain.next().map(|(index, _)| index), Some(0));
        assert_eq!(drain.size_hint(), (2, Some(2)));
    }));
    assert!(failure.is_err());
    assert!(slab.is_empty());
    assert_eq!(slab.capacity(), 3);
    assert_eq!(slab.insert(Payload(false)).ok(), Some(0));
}

#[test]
fn a_panicking_constructor_leaves_the_same_vacancy_available() {
    let mut slab = Slab::with_capacity(2);
    let first = slab.insert(10).unwrap();
    let second = slab.insert(20).unwrap();
    assert_eq!(slab.remove(first), Some(10));

    let failure = catch_unwind(AssertUnwindSafe(|| {
        let _ = slab.insert_with(|index| std::panic::panic_any(index));
    }))
    .unwrap_err();

    assert_eq!(failure.downcast_ref::<usize>(), Some(&first));
    assert_eq!(slab.len(), 1);
    assert_eq!(slab.get(second), Some(&20));
    assert_eq!(slab.insert(30), Ok(first));
}
