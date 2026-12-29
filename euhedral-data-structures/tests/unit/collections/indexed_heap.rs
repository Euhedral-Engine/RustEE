use super::*;
use std::cmp::Reverse;
use std::fmt::Debug;
use std::mem::size_of;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn assert_invariants<K: Ord + Debug>(heap: &IndexedHeap<K>) {
    for (idx, (slot, key)) in heap.entries.iter().enumerate() {
        assert_eq!(
            heap.positions[*slot], idx,
            "position mismatch for slot {slot}"
        );
        if idx > 0 {
            let parent = (idx - 1) >> 1;
            assert!(
                heap.entries[parent].1 <= *key,
                "heap order violated between parent {parent} and child {idx}"
            );
        }
    }
    let present = heap.positions.iter().filter(|&&pos| pos != NONE).count();
    assert_eq!(present, heap.entries.len());
}

#[test]
fn empty_heap_behaves_cleanly() {
    let mut heap = IndexedHeap::<u64>::new();
    assert!(heap.is_empty());
    assert_eq!(heap.len(), 0);
    assert_eq!(heap.peek(), None);
    assert_eq!(heap.pop(), None);
    assert_eq!(heap.remove(0), None);
    assert_eq!(heap.remove(usize::MAX), None);
    assert_eq!(heap.get(0), None);
    assert_eq!(heap.get(usize::MAX), None);
    assert!(!heap.contains(0));
    assert!(!heap.contains(usize::MAX));
    assert_eq!(heap.update(0, 10), Err(10));
    heap.clear();
    assert!(heap.is_empty());
}

#[test]
fn reverse_keys_provide_max_heap_order() {
    let mut heap = IndexedHeap::with_capacity(4);
    assert_eq!(heap.push(0, Reverse(10u32)), Ok(()));
    assert_eq!(heap.push(1, Reverse(50u32)), Ok(()));
    assert_eq!(heap.push(2, Reverse(30u32)), Ok(()));
    assert_eq!(heap.update(0, Reverse(60u32)), Ok(Reverse(10u32)));
    assert_eq!(heap.pop(), Some((0, Reverse(60u32))));
    assert_eq!(heap.pop(), Some((1, Reverse(50u32))));
    assert_eq!(heap.pop(), Some((2, Reverse(30u32))));
}

#[test]
fn insertions_return_the_unchanged_key_if_the_slot_cannot_fit() {
    let mut heap = IndexedHeap::with_capacity(2);
    assert_eq!(heap.push(0, String::from("present")), Ok(()));
    let entry_capacity = heap.capacity();
    let slot_capacity = heap.slot_capacity();

    for slot in [isize::MAX as usize / size_of::<usize>(), usize::MAX] {
        let key = String::from("push");
        let identity = key.as_ptr();
        let refused = heap.push(slot, key).unwrap_err();
        assert_eq!(refused.as_ptr(), identity);
        assert_eq!(refused, "push");

        let key = String::from("set");
        let identity = key.as_ptr();
        let refused = heap.set(slot, key).unwrap_err();
        assert_eq!(refused.as_ptr(), identity);
        assert_eq!(refused, "set");
    }

    assert_eq!(heap.len(), 1);
    assert_eq!(
        heap.peek().map(|(slot, key)| (slot, key.as_str())),
        Some((0, "present"))
    );
    assert_eq!(heap.capacity(), entry_capacity);
    assert_eq!(heap.slot_capacity(), slot_capacity);
    assert_invariants(&heap);
}

#[test]
fn clear_is_panic_safe_when_key_drop_panics() {
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct PanicOnDropKey {
        value: u64,
        panic_on_drop: bool,
    }

    impl Drop for PanicOnDropKey {
        fn drop(&mut self) {
            if self.panic_on_drop {
                panic!("key drop panicked");
            }
        }
    }

    let mut heap = IndexedHeap::with_capacity(8);
    assert_eq!(
        heap.push(
            0,
            PanicOnDropKey {
                value: 10,
                panic_on_drop: true,
            }
        ),
        Ok(())
    );
    assert_eq!(
        heap.push(
            1,
            PanicOnDropKey {
                value: 20,
                panic_on_drop: false,
            }
        ),
        Ok(())
    );
    assert_eq!(
        heap.push(
            2,
            PanicOnDropKey {
                value: 30,
                panic_on_drop: false,
            }
        ),
        Ok(())
    );

    let result = catch_unwind(AssertUnwindSafe(|| {
        heap.clear();
    }));
    assert!(result.is_err());

    assert!(heap.is_empty());
    assert_eq!(heap.len(), 0);
    assert_eq!(heap.peek(), None);
    for slot in [0, 1, 2] {
        assert!(!heap.contains(slot));
        assert_eq!(heap.get(slot), None);
    }
    assert_invariants(&heap);

    // Heap remains reusable after catching the unwind.
    assert_eq!(
        heap.push(
            1,
            PanicOnDropKey {
                value: 50,
                panic_on_drop: false,
            }
        ),
        Ok(())
    );
    assert_eq!(
        heap.push(
            0,
            PanicOnDropKey {
                value: 5,
                panic_on_drop: false,
            }
        ),
        Ok(())
    );
    assert_eq!(heap.pop().map(|(s, k)| (s, k.value)), Some((0, 5)));
    assert_eq!(heap.pop().map(|(s, k)| (s, k.value)), Some((1, 50)));
    assert!(heap.is_empty());
    assert_invariants(&heap);
}

#[test]
fn insertion_accepts_only_the_explicitly_reserved_slot_range() {
    let mut heap = IndexedHeap::new();
    let key = String::from("slot zero");
    let identity = key.as_ptr();
    let refused = heap.push(0, key).unwrap_err();
    assert_eq!(refused.as_ptr(), identity);

    heap.reserve_slots(1).unwrap();
    assert_eq!(heap.slot_capacity(), 1);
    assert_eq!(heap.push(0, refused), Ok(()));

    // The backing vector can reserve more than one position at a time.
    let key = String::from("slot one");
    let identity = key.as_ptr();
    let refused = heap.set(1, key).unwrap_err();
    assert_eq!(refused.as_ptr(), identity);
    assert_eq!(heap.get(1), None);

    heap.reserve_slots(2).unwrap();
    heap.reserve_slots(1).unwrap();
    assert_eq!(heap.slot_capacity(), 2);
    assert_eq!(heap.capacity(), 2);
    assert_eq!(heap.set(1, refused), Ok(None));
    assert_eq!(heap.get(0).map(String::as_str), Some("slot zero"));
    assert!(heap.contains(1));
}

#[test]
fn a_failed_reservation_preserves_bounds_and_contents() {
    let mut heap = IndexedHeap::with_capacity(2);
    assert_eq!(heap.push(1, 7), Ok(()));
    assert!(heap.reserve_slots(usize::MAX).is_err());

    assert_eq!(heap.slot_capacity(), 2);
    assert_eq!(heap.capacity(), 2);
    assert_eq!(heap.peek(), Some((1, &7)));
    assert_eq!(heap.push(2, 8), Err(8));
    assert_eq!(heap.push(0, 9), Ok(()));
    assert_eq!(heap.pop(), Some((1, 7)));
    assert_eq!(heap.pop(), Some((0, 9)));
}

#[test]
fn clone_preserves_keys_at_sparse_slots() {
    let mut heap = IndexedHeap::with_capacity(16);
    for (slot, key) in [(12, "third"), (9, "first"), (3, "second")] {
        assert_eq!(heap.push(slot, String::from(key)), Ok(()));
    }

    let mut cloned = heap.clone();
    assert_eq!(cloned.slot_capacity(), 16);
    assert_eq!(cloned.len(), 3);
    assert_eq!(cloned.get(3).map(String::as_str), Some("second"));
    assert_eq!(cloned.get(9).map(String::as_str), Some("first"));
    assert_eq!(cloned.get(12).map(String::as_str), Some("third"));
    assert_eq!(cloned.get(8), None);

    assert_eq!(
        heap.update(9, String::from("replaced")),
        Ok(String::from("first"))
    );
    assert_eq!(cloned.pop(), Some((9, String::from("first"))));
    assert_eq!(cloned.pop(), Some((3, String::from("second"))));
    assert_eq!(cloned.pop(), Some((12, String::from("third"))));
    assert!(cloned.is_empty());
    assert_eq!(heap.get(9).map(String::as_str), Some("replaced"));
}
