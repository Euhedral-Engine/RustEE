//! Smoke test for `euhedral_data_structures::pool::FreeIndexStack`.

#![forbid(unsafe_code)]

use euhedral_data_structures::pool::FreeIndexStack;

#[test]
fn a_zero_capacity_empty_stack_is_usable() {
    let stack = FreeIndexStack::new_empty(0).unwrap();
    assert_eq!(stack.capacity(), 0);
    assert!(stack.is_empty());
    assert_eq!(stack.pop(), None);
}

#[test]
fn new_full_pops_ascending_across_word_boundaries() {
    for capacity in [0u32, 1, 64, 65, 200] {
        let stack = FreeIndexStack::new_full(capacity).unwrap();
        assert_eq!(stack.capacity(), capacity);
        assert_eq!(stack.is_empty(), capacity == 0);

        for expected in 0..capacity {
            assert!(!stack.is_empty());
            assert_eq!(stack.pop(), Some(expected));
        }
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);

        for idx in 0..capacity {
            assert!(
                stack.push(idx),
                "push({idx}) should succeed for cap {capacity}"
            );
        }
        assert_eq!(stack.is_empty(), capacity == 0);
        for expected in (0..capacity).rev() {
            assert_eq!(stack.pop(), Some(expected));
        }
        assert!(stack.is_empty());
        assert_eq!(stack.pop(), None);
    }
}
