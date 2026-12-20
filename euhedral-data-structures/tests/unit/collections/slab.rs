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
    let a = slab.insert("a");
    let b = slab.insert("b");
    let c = slab.insert("c");
    let d = slab.insert("d");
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
    assert_eq!(slab.insert("d2"), d);
    assert_eq!(slab.insert("b2"), b);
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.get(d), Some(&"d2"));
    assert_eq!(slab.get(b), Some(&"b2"));
}

#[test]
fn insert_with_supplies_assigned_index_and_is_panic_safe() {
    let mut slab = Slab::with_capacity(4);
    let first = slab.insert_with(|idx| (idx, 10));
    let second = slab.insert_with(|idx| (idx, 20));
    assert_eq!(slab.get(first), Some(&(0, 10)));
    assert_eq!(slab.get(second), Some(&(1, 20)));
    assert_eq!(slab.remove(first), Some((0, 10)));

    let panicked = catch_unwind(AssertUnwindSafe(|| {
        slab.insert_with(|idx| {
            assert_eq!(idx, 0);
            panic!("constructor failed");
        });
    }));
    assert!(panicked.is_err());
    // Slot 0 remained vacant and the slab stayed consistent.
    assert_eq!(slab.len(), 1);
    assert!(!slab.contains(0));
    assert_eq!(slab.insert_with(|idx| (idx, 99)), 0);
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
    let i0 = slab.insert(DropCount(0, Rc::clone(&drops)));
    let i1 = slab.insert(DropCount(1, Rc::clone(&drops)));
    let i2 = slab.insert(DropCount(2, Rc::clone(&drops)));
    let i3 = slab.insert(DropCount(3, Rc::clone(&drops)));
    let cap = slab.capacity();

    assert!(slab.remove(i1).is_some());
    assert_eq!(drops.get(), 1);

    let seen: Vec<(usize, usize)> = slab.iter().map(|(i, v)| (i, v.0)).collect();
    assert_eq!(seen, vec![(i0, 0), (i2, 2), (i3, 3)]);

    for (_, item) in slab.iter_mut() {
        item.0 += 10;
    }
    assert_eq!(slab.get(i2).map(|value| value.0), Some(12));

    {
        let mut drain = slab.drain();
        assert_eq!(drain.len(), 3);
        let first = drain.next().unwrap();
        assert_eq!((first.0, first.1.0), (i0, 10));
        drop(first);
        assert_eq!(drops.get(), 2);
        // Drop `drain` early: remaining two occupied items must be dropped once.
    }
    assert_eq!(drops.get(), 4);
    assert!(slab.is_empty());
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.insert(DropCount(99, Rc::clone(&drops))), 0);
    drop(slab);
    assert_eq!(drops.get(), 5);
}

#[test]
fn clear_drops_occupied_items_and_retains_capacity() {
    let mut slab = Slab::with_capacity(6);
    for v in 0..6 {
        slab.insert(v);
    }
    let cap = slab.capacity();
    slab.clear();
    assert!(slab.is_empty());
    assert_eq!(slab.capacity(), cap);
    assert_eq!(slab.insert(42), 0);
    assert_eq!(slab.len(), 1);
}

#[test]
fn reserve_accounts_for_vacant_slots() {
    let mut slab = Slab::with_capacity(4);
    let cap = slab.capacity();
    for i in 0..4 {
        slab.insert(i);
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

    let mut slab = Slab::new();
    let vacant = slab.insert(Value(false));
    slab.insert(Value(true));
    drop(slab.remove(vacant));

    let clear = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| slab.clear()));
    assert!(clear.is_err());
    assert!(slab.is_empty());
    assert_eq!(slab.next_index(), 0);
    assert_eq!(slab.insert(Value(false)), 0);
}

#[test]
fn an_unreservable_capacity_leaves_the_slab_contents_and_free_slots_intact() {
    let mut slab = Slab::with_capacity(2);
    let first = slab.insert("live");
    let vacant = slab.insert("removed");
    assert_eq!(slab.remove(vacant), Some("removed"));
    let capacity = slab.capacity();

    assert!(slab.reserve(usize::MAX).is_err());
    assert_eq!(slab.capacity(), capacity);
    assert_eq!(slab.len(), 1);
    assert_eq!(slab.get(first), Some(&"live"));
    assert_eq!(slab.next_index(), vacant);
    assert_eq!(slab.insert("reused"), vacant);
    assert_eq!(slab.capacity(), capacity);
}
