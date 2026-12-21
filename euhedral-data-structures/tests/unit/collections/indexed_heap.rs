use super::*;
use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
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
fn push_refuses_duplicate_slot_and_returns_key() {
    let mut heap = IndexedHeap::with_capacity(4);
    assert_eq!(heap.push(2, 50), Ok(()));
    assert_eq!(heap.push(2, 10), Err(10));
    assert_eq!(heap.get(2), Some(&50));
    assert_eq!(heap.len(), 1);
    assert_invariants(&heap);
}

#[test]
fn update_and_set_adjust_key_in_both_directions() {
    let mut heap = IndexedHeap::with_capacity(8);
    assert_eq!(heap.set(0, 30), Ok(None));
    assert_eq!(heap.set(1, 20), Ok(None));
    assert_eq!(heap.set(2, 10), Ok(None));
    assert_eq!(heap.peek(), Some((2, &10)));

    // Decrease key of slot 0 below current min.
    assert_eq!(heap.update(0, 5), Ok(30));
    assert_eq!(heap.peek(), Some((0, &5)));
    assert_invariants(&heap);

    // Increase key of slot 0 above all others.
    assert_eq!(heap.set(0, 40), Ok(Some(5)));
    assert_eq!(heap.peek(), Some((2, &10)));
    assert_invariants(&heap);

    // Equal key replacement is a clean no-op on order.
    assert_eq!(heap.update(1, 20), Ok(20));
    assert_invariants(&heap);

    // Absent slot update returns Err(key) without inserting.
    assert_eq!(heap.update(7, 1), Err(1));
    assert!(!heap.contains(7));
    assert_invariants(&heap);
}

#[test]
fn remove_middle_root_and_last_preserves_heap_order() {
    let mut heap = IndexedHeap::with_capacity(16);
    let keys = [50, 10, 40, 20, 30, 5, 25, 15];
    for (slot, &key) in keys.iter().enumerate() {
        assert_eq!(heap.push(slot, key), Ok(()));
        assert_invariants(&heap);
    }

    // Remove root, middle, and tail slots.
    assert_eq!(heap.remove(5), Some(5));
    assert_invariants(&heap);
    assert_eq!(heap.remove(3), Some(20));
    assert_invariants(&heap);
    assert_eq!(heap.remove(7), Some(15));
    assert_invariants(&heap);
    assert_eq!(heap.remove(3), None);

    let mut popped = Vec::new();
    while let Some((slot, key)) = heap.pop() {
        popped.push((slot, key));
        assert_invariants(&heap);
    }
    assert_eq!(popped, vec![(1, 10), (6, 25), (4, 30), (2, 40), (0, 50)]);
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
fn clear_resets_only_active_slots_and_preserves_capacity() {
    let mut heap = IndexedHeap::with_capacity(16);
    for slot in [0, 3, 7, 15] {
        assert_eq!(heap.push(slot, 100 - slot as u64), Ok(()));
    }
    let entries_cap = heap.capacity();
    let slots_cap = heap.slot_capacity();
    heap.clear();
    assert!(heap.is_empty());
    assert_eq!(heap.capacity(), entries_cap);
    assert_eq!(heap.slot_capacity(), slots_cap);
    for slot in 0..16 {
        assert!(!heap.contains(slot));
    }
    // Re-inserting all slots within capacity allocates nothing.
    for slot in 0..16 {
        assert_eq!(heap.push(slot, slot as u64), Ok(()));
    }
    assert_eq!(heap.capacity(), entries_cap);
    assert_eq!(heap.slot_capacity(), slots_cap);
    assert_invariants(&heap);
}

#[test]
fn model_matches_btree_across_deterministic_churn() {
    let mut heap = IndexedHeap::with_capacity(32);
    let mut model = BTreeMap::<usize, u64>::new();
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let next_rand = |s: &mut u64| -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    };

    let steps = if cfg!(miri) { 120 } else { 2000 };
    for _ in 0..steps {
        let op = next_rand(&mut state) % 5;
        let slot = (next_rand(&mut state) % 32) as usize;
        let key = next_rand(&mut state) % 50;
        match op {
            0 => {
                let expected = model.insert(slot, key);
                assert_eq!(heap.set(slot, key), Ok(expected));
            }
            1 => {
                if let Entry::Vacant(entry) = model.entry(slot) {
                    entry.insert(key);
                    assert_eq!(heap.push(slot, key), Ok(()));
                } else {
                    assert_eq!(heap.push(slot, key), Err(key));
                }
            }
            2 => {
                if let Some(prev) = model.get_mut(&slot) {
                    let old = replace(prev, key);
                    assert_eq!(heap.update(slot, key), Ok(old));
                } else {
                    assert_eq!(heap.update(slot, key), Err(key));
                }
            }
            3 => {
                assert_eq!(heap.remove(slot), model.remove(&slot));
            }
            _ => {
                if let Some((popped_slot, popped_key)) = heap.pop() {
                    let min_key = *model.values().min().unwrap();
                    assert_eq!(popped_key, min_key);
                    assert_eq!(model.remove(&popped_slot), Some(popped_key));
                } else {
                    assert!(model.is_empty());
                }
            }
        }
        assert_eq!(heap.len(), model.len());
        assert_eq!(heap.contains(slot), model.contains_key(&slot));
        assert_eq!(heap.get(slot), model.get(&slot));
        if let Some((_, min_key)) = heap.peek() {
            assert_eq!(min_key, model.values().min().unwrap());
        } else {
            assert!(model.is_empty());
        }
        assert_invariants(&heap);
    }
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

#[test]
fn iterator_reports_exact_remaining_length() {
    let mut heap = IndexedHeap::with_capacity(8);
    assert_eq!(heap.iter().size_hint(), (0, Some(0)));
    assert_eq!(heap.push(2, 10), Ok(()));
    assert_eq!(heap.push(7, 20), Ok(()));
    let mut iter = heap.iter();

    assert_eq!(iter.size_hint(), (2, Some(2)));
    assert!(iter.next().is_some());
    assert_eq!(iter.size_hint(), (1, Some(1)));
    assert!(iter.next().is_some());
    assert_eq!(iter.size_hint(), (0, Some(0)));
    assert_eq!(iter.next(), None);
}
