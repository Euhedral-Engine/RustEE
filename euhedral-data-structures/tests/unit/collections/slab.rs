use super::*;
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

#[test]
fn empty_slab_returns_none_for_lookups_and_removals() {
    let mut slab = Slab::<u32>::new();
    assert!(slab.is_empty());
    assert_eq!(slab.len(), 0);
    assert_eq!(slab.get(0), None);
    assert_eq!(slab.get_mut(0), None);
    assert_eq!(slab.remove(0), None);
    assert!(!slab.contains(0));
    assert_eq!(slab.iter().count(), 0);
}

#[test]
fn insert_remove_reuses_slots_lifo_without_reallocating() {
    let mut slab = Slab::with_capacity(4);
    let cap = slab.capacity();
    let a = slab.insert("a").expect("reserved slot");
    let b = slab.insert("b").expect("reserved slot");
    let c = slab.insert("c").expect("reserved slot");
    let d = slab.insert("d").expect("reserved slot");
    assert_eq!([a, b, c, d], [0, 1, 2, 3]);
    assert_eq!(slab.len(), 4);

    assert_eq!(slab.remove(b), Some("b"));
    assert_eq!(slab.remove(b), None);
    assert_eq!(slab.remove(d), Some("d"));
    assert_eq!(slab.len(), 2);
    assert!(!slab.contains(b));
    assert!(!slab.contains(d));
    assert_eq!(slab.get(a), Some(&"a"));
    assert_eq!(slab.get(c), Some(&"c"));

    // Reuses d then b (LIFO) with zero reallocations.
    assert_eq!(slab.insert("d2").ok(), Some(d));
    assert_eq!(slab.insert("b2").ok(), Some(b));
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.get(d), Some(&"d2"));
    assert_eq!(slab.get(b), Some(&"b2"));
}

#[test]
fn insert_with_supplies_assigned_index_and_is_panic_safe() {
    let mut slab = Slab::with_capacity(4);
    let first = slab
        .insert_with(|idx| (idx, 10))
        .ok()
        .expect("reserved slot");
    let second = slab
        .insert_with(|idx| (idx, 20))
        .ok()
        .expect("reserved slot");
    assert_eq!(slab.get(first), Some(&(0, 10)));
    assert_eq!(slab.get(second), Some(&(1, 20)));
    assert_eq!(slab.remove(first), Some((0, 10)));

    let capacity = slab.capacity();
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = slab.insert_with(|idx| {
            assert_eq!(idx, 0);
            panic!("constructor failed");
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(slab.capacity(), capacity);
    // Slot 0 remained vacant and the slab stayed consistent.
    assert_eq!(slab.len(), 1);
    assert!(!slab.contains(0));
    assert_eq!(slab.insert_with(|idx| (idx, 99)).ok(), Some(0));
    assert_eq!(slab.get(0), Some(&(0, 99)));
}

#[test]
fn iter_iter_mut_and_partial_drain_drop_remaining_items_once() {
    struct DropCount(usize, Rc<Cell<usize>>);
    impl Drop for DropCount {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    let drops = Rc::new(Cell::new(0));
    let mut slab = Slab::with_capacity(8);
    let i0 = slab
        .insert(DropCount(0, Rc::clone(&drops)))
        .ok()
        .expect("reserved slot");
    let i1 = slab
        .insert(DropCount(1, Rc::clone(&drops)))
        .ok()
        .expect("reserved slot");
    let i2 = slab
        .insert(DropCount(2, Rc::clone(&drops)))
        .ok()
        .expect("reserved slot");
    let i3 = slab
        .insert(DropCount(3, Rc::clone(&drops)))
        .ok()
        .expect("reserved slot");
    let cap = slab.capacity();

    assert!(slab.remove(i1).is_some());
    assert_eq!(drops.get(), 1);

    let seen: Vec<(usize, usize)> = slab.iter().map(|(i, v)| (i, v.0)).collect();
    assert_eq!(seen, vec![(i0, 0), (i2, 2), (i3, 3)]);

    let mut iter = slab.iter();
    assert_eq!(iter.size_hint(), (3, Some(3)));
    assert_eq!(
        iter.next().map(|(index, value)| (index, value.0)),
        Some((i0, 0))
    );
    assert_eq!(iter.len(), 2);
    assert_eq!(
        iter.next().map(|(index, value)| (index, value.0)),
        Some((i2, 2))
    );
    assert_eq!(iter.len(), 1);

    let mut iter = slab.iter_mut();
    assert_eq!(iter.size_hint(), (3, Some(3)));
    for (expected, (index, item)) in [i0, i2, i3].into_iter().zip(&mut iter) {
        assert_eq!(index, expected);
        item.0 += 10;
    }
    assert_eq!(iter.size_hint(), (0, Some(0)));
    assert_eq!(slab.get(i2).map(|value| value.0), Some(12));

    {
        let mut drain = slab.drain();
        assert_eq!(drain.size_hint(), (3, Some(3)));
        let first = drain.next().unwrap();
        assert_eq!((first.0, first.1.0), (i0, 10));
        assert_eq!(drain.len(), 2);
        drop(first);
        assert_eq!(drops.get(), 2);
        // Drop `drain` early: remaining two occupied items must be dropped once.
    }
    assert_eq!(drops.get(), 4);
    assert!(slab.is_empty());
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.insert(DropCount(99, Rc::clone(&drops))).ok(), Some(0));
    drop(slab);
    assert_eq!(drops.get(), 5);
}

#[test]
fn clear_drops_occupied_items_and_retains_capacity() {
    let mut slab = Slab::with_capacity(6);
    for v in 0..6 {
        assert!(slab.insert(v).is_ok());
    }
    let cap = slab.capacity();
    slab.clear();
    assert!(slab.is_empty());
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.insert(42).ok(), Some(0));
    assert_eq!(slab.len(), 1);
}

#[test]
fn reserve_accounts_for_vacant_slots() {
    let mut slab = Slab::with_capacity(4);
    let cap = slab.capacity();
    for i in 0..4 {
        assert!(slab.insert(i).is_ok());
    }
    slab.remove(1);
    slab.remove(2);
    assert!(slab.reserve(2).is_ok());
    assert_eq!(slab.capacity(), cap);
}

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

    let clear = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| slab.clear()));
    assert!(clear.is_err());
    assert!(slab.is_empty());
    assert_eq!(slab.next_index(), 0);
    assert_eq!(slab.insert(Value(false)).ok(), Some(0));
}

#[test]
fn an_unreservable_capacity_leaves_the_slab_contents_and_free_slots_intact() {
    let mut slab = Slab::with_capacity(2);
    let first = slab.insert("live").expect("reserved slot");
    let vacant = slab.insert("removed").expect("reserved slot");
    assert_eq!(slab.remove(vacant), Some("removed"));
    let capacity = slab.capacity();

    assert!(slab.reserve(usize::MAX).is_err());
    assert_eq!(slab.capacity(), capacity);
    assert_eq!(slab.len(), 1);
    assert_eq!(slab.get(first), Some(&"live"));
    assert_eq!(slab.next_index(), vacant);
    assert_eq!(slab.insert("reused").ok(), Some(vacant));
    assert_eq!(slab.capacity(), capacity);
}

#[test]
fn a_full_slab_returns_the_value_and_the_uncalled_constructor() {
    let mut slab = Slab::new();
    assert_eq!(slab.insert("first"), Err("first"));
    assert!(slab.reserve(1).is_ok());
    let capacity = slab.capacity();
    for index in 0..capacity {
        assert_eq!(slab.insert("first"), Ok(index));
    }

    let calls = Cell::new(0);
    let result = slab.insert_with(|index| {
        calls.set(calls.get() + 1);
        assert_eq!(index, 0);
        "second"
    });
    let constructor = match result {
        Err(constructor) => constructor,
        Ok(_) => panic!("full slab accepted a constructor"),
    };
    assert_eq!(slab.insert("second"), Err("second"));
    assert_eq!(calls.get(), 0);
    assert_eq!(slab.capacity(), capacity);
    assert_eq!(slab.len(), capacity);
    assert!(slab.iter().all(|(_, value)| *value == "first"));

    assert_eq!(slab.remove(0), Some("first"));
    assert_eq!(slab.insert_with(constructor).ok(), Some(0));
    assert_eq!(calls.get(), 1);
    assert_eq!(slab.get(0), Some(&"second"));
    assert_eq!(slab.capacity(), capacity);
}

#[test]
fn a_cloned_slab_keeps_its_reserved_slots() {
    let mut slab = Slab::with_capacity(4);
    assert_eq!(slab.insert(5), Ok(0));
    assert!(slab.reserve(7).is_ok());
    assert_eq!(slab.capacity(), 8);

    let mut clone = slab.clone();
    assert_eq!(clone.capacity(), 8);
    assert!(clone.slots.capacity() >= 8);
    assert_eq!(clone.get(0), Some(&5));
    for index in 1..clone.capacity() {
        assert_eq!(clone.insert(index), Ok(index));
    }
    assert_eq!(clone.insert(10), Err(10));
    assert_eq!(slab.len(), 1);
}

#[test]
fn a_sparse_clone_keeps_each_live_value_and_the_vacancy_order() {
    let mut slab = Slab::with_capacity(6);
    for value in [17, 28, 39, 41] {
        assert!(slab.insert(value).is_ok());
    }
    assert_eq!(slab.remove(1), Some(28));
    assert_eq!(slab.remove(3), Some(41));

    let mut clone = slab.clone();
    assert_eq!(clone.get(0), Some(&17));
    assert_eq!(clone.get(1), None);
    assert_eq!(clone.get(2), Some(&39));
    assert_eq!(clone.get(3), None);
    assert_eq!(clone.insert(53), Ok(3));
    assert_eq!(clone.insert(67), Ok(1));
    assert_eq!(slab.get(1), None);
    assert_eq!(slab.get(3), None);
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
