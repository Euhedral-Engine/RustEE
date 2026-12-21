use super::{
    AcqRel, Acquire, BankedLifo, CLOSED, COHORT, FROZEN, LAST_STAMP, Relaxed, UNINITIALIZED, cursor,
};

#[test]
fn a_paused_guarded_bank_allows_other_bank_then_cohort_progress() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    head.tagged.store(cursor(0, LAST_STAMP << 1), Relaxed);
    let (stale, paused_first) = lifo.guarded_head(&head).unwrap();
    let stale_next = lifo.successor(0);
    assert_eq!(lifo.pop(&head), Some(0));
    lifo.push(&head, 0);
    assert_eq!((head.tagged.load(Acquire) >> 32) as u32 & 1, 1);
    assert_ne!(head.banks[0].load(Acquire), CLOSED);
    assert_eq!(BankedLifo::current(&head), UNINITIALIZED);

    head.tagged.store(cursor(0, (LAST_STAMP << 1) | 1), Relaxed);
    let (_, paused_second) = lifo.guarded_head(&head).unwrap();
    assert_eq!(lifo.pop(&head), Some(0));
    lifo.push(&head, 0);
    assert_eq!((head.tagged.load(Acquire) >> 32) as u32, COHORT);
    assert!(!BankedLifo::replace_guarded(
        &head,
        &paused_first,
        stale,
        stale_next
    ));
    for expected in 0..4 {
        assert_eq!(lifo.pop(&head), Some(expected));
    }
    assert!(lifo.is_empty(&head));
    drop(paused_second);
    drop(paused_first);
}

#[test]
fn quiescent_banks_reuse_across_multiple_stamp_ranges() {
    let lifo = BankedLifo::new(2, true).unwrap();
    let head = lifo.head(true);
    for _ in 0..6 {
        let bank = (head.tagged.load(Acquire) >> 32) as u32 & 1;
        head.tagged
            .store(cursor(0, (LAST_STAMP << 1) | bank), Relaxed);
        let slot = lifo.pop(&head).unwrap();
        assert_eq!(slot, 0);
        lifo.push(&head, slot);
    }
    assert_eq!(BankedLifo::current(&head), UNINITIALIZED);
    assert_eq!(lifo.detach(&head), 0);
    assert_eq!(lifo.successor(0), 1);
    assert!(lifo.is_empty(&head));
}

#[test]
fn a_paused_freezer_leaves_the_other_bank_and_then_the_cohort_available() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    head.tagged.store(cursor(1, FROZEN), Relaxed);

    lifo.push(&head, 0);
    assert_eq!((head.tagged.load(Acquire) >> 32) as u32 & 1, 1);
    assert_eq!(head.banks[0].load(Acquire), 0);
    head.tagged.store(cursor(0, (LAST_STAMP << 1) | 1), Relaxed);
    let (_, paused) = lifo.guarded_head(&head).unwrap();
    assert_eq!(lifo.detach(&head), 0);
    assert!(lifo.is_empty(&head));
    for slot in (0..4).rev() {
        lifo.push(&head, slot);
    }
    assert_eq!((head.tagged.load(Acquire) >> 32) as u32, COHORT);
    head.banks[0].fetch_or(CLOSED, AcqRel);
    drop(paused);

    assert_eq!(lifo.detach(&head), 0);
    lifo.push(&head, 0);
    assert_eq!(lifo.pop(&head), Some(0));
    for slot in 1..3 {
        assert_eq!(lifo.successor(slot), slot + 1);
    }
    assert!(lifo.is_empty(&head));
}

#[cfg(target_pointer_width = "64")]
#[test]
fn the_head_encoding_preserves_the_largest_logical_capacity() {
    use super::{Encoding, FIRST_EPOCH};

    let capacity = u32::MAX - 1;
    let encoding = Encoding::new(capacity);
    for available in [capacity, capacity - 1, capacity / 2, 1, 0] {
        let bound = encoding.bound(available);
        for id in [0, bound - 1, FIRST_EPOCH] {
            let word = encoding.pack(available, id);
            assert_ne!(word, UNINITIALIZED);
            assert_eq!(encoding.unpack(word), (available, id));
        }
    }
    let empty = capacity as usize * 2;
    assert_eq!(encoding.unpack(encoding.pack(0, empty)), (0, empty));
}

#[cfg(target_pointer_width = "32")]
#[test]
fn a_metadata_layout_that_cannot_fit_is_refused_before_initialization() {
    assert!(BankedLifo::new(u32::MAX - 1, true).is_err());
}
