use super::*;
use std::cell::UnsafeCell;
use std::mem::{align_of, offset_of, size_of};
use std::sync::atomic::AtomicPtr;

struct NativeConsumer<C> {
    head: QueueWord,
    head_chunk: UnsafeCell<*mut C>,
}

struct NativeProducer<C> {
    epoch: QueueWord,
    tail_chunk: AtomicPtr<C>,
    waiting_for_entry: UnsafeCell<bool>,
}

#[test]
fn cursor_fields_keep_the_native_layout() {
    assert_eq!(
        size_of::<ConsumerState<u64>>(),
        size_of::<NativeConsumer<u64>>()
    );
    assert_eq!(
        align_of::<ConsumerState<u64>>(),
        align_of::<NativeConsumer<u64>>()
    );
    assert_eq!(
        offset_of!(ConsumerState<u64>, head),
        offset_of!(NativeConsumer<u64>, head)
    );
    assert_eq!(
        offset_of!(ConsumerState<u64>, head_chunk),
        offset_of!(NativeConsumer<u64>, head_chunk)
    );
    assert_eq!(
        size_of::<ProducerState<u64>>(),
        size_of::<NativeProducer<u64>>()
    );
    assert_eq!(
        align_of::<ProducerState<u64>>(),
        align_of::<NativeProducer<u64>>()
    );
    assert_eq!(
        offset_of!(ProducerState<u64>, epoch),
        offset_of!(NativeProducer<u64>, epoch)
    );
    assert_eq!(
        offset_of!(ProducerState<u64>, tail_chunk),
        offset_of!(NativeProducer<u64>, tail_chunk)
    );
    assert_eq!(
        offset_of!(ProducerState<u64>, waiting_for_entry),
        offset_of!(NativeProducer<u64>, waiting_for_entry)
    );
}
