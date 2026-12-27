use super::*;
use std::cmp::Reverse;
use std::fmt::Debug;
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
