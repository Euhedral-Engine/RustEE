use super::{Chunk, DetachedChunk, SlotStorage};
use std::mem::{align_of, size_of};
use std::sync::atomic::{AtomicUsize, Ordering};

struct DropCount<'a>(&'a AtomicUsize);

impl Drop for DropCount<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn the_recovered_chunk_keeps_its_address_and_drops_its_item_once() {
    let drops = AtomicUsize::new(0);
    let boxed = Chunk::<DropCount<'_>>::new(8);
    let original = std::ptr::from_ref(boxed.as_ref());

    // SAFETY: The initialized slot is empty and this test has the only chunk owner.
    unsafe { boxed.slots[0].publish(DropCount(&drops)) };
    let detached = DetachedChunk::from_box(boxed);
    assert_eq!(
        size_of::<DetachedChunk<u64>>(),
        size_of::<*mut Chunk<u64>>()
    );
    assert_eq!(
        align_of::<DetachedChunk<u64>>(),
        align_of::<*mut Chunk<u64>>()
    );
    {
        let borrowed = detached.borrow();
        assert!(std::ptr::eq(original, std::ptr::from_ref(borrowed)));
        assert_eq!(borrowed.slots.len(), 8);
    }
    let boxed = detached.recover();
    assert!(std::ptr::eq(original, std::ptr::from_ref(boxed.as_ref())));
    assert_eq!(drops.load(Ordering::Relaxed), 0);
    drop(boxed);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}
