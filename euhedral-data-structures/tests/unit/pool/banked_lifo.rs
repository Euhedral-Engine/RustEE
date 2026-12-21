use super::{
    AcqRel, Acquire, BankedLifo, CLOSED, COHORT, FIRST_EPOCH, FROZEN, LAST_STAMP, Relaxed, Release,
    UNINITIALIZED, cursor,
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
    use super::Encoding;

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
    use crate::pool::{FreeIndexStack, SizeClassPool};

    const ENTRIES: u32 = 29_826_162;
    assert!(BankedLifo::checked_lengths(ENTRIES - 1).is_ok());
    let free_index = FreeIndexStack::new_full(ENTRIES).unwrap_err();
    assert_eq!(free_index.requested, ENTRIES);
    assert_eq!(
        free_index.to_string(),
        "cannot fit storage for 29826162 free indices on this target"
    );
    let size_class = SizeClassPool::<1>::with_max_entries(ENTRIES as usize).unwrap_err();
    assert_eq!(size_class.requested, ENTRIES as usize);
    assert_eq!(
        size_class.to_string(),
        "cannot fit storage for 29826162 size-class entries on this target"
    );
}

#[test]
fn released_drain_slots_can_be_reused_while_admitted_pops_keep_the_prefix() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    head.tagged.store(cursor(0, COHORT), Release);
    lifo.prepare_cohort(&head, head.tagged.load(Acquire));
    for available in [4, 3] {
        assert!(BankedLifo::replace(
            &head,
            lifo.encoding.pack(available, FIRST_EPOCH),
            lifo.encoding.pack(available - 1, FIRST_EPOCH),
        ));
    }

    let drained = lifo.detach(&head);
    assert_eq!(drained, 2);
    let next = lifo.successor(drained);
    assert_eq!(next, 3);
    assert_eq!(lifo.successor(next), super::END);
    lifo.push(&head, drained);
    lifo.push(&head, next);

    assert_eq!(lifo.pop_detached(&head, FIRST_EPOCH), 0);
    assert_eq!(lifo.pop_detached(&head, FIRST_EPOCH), 1);
    assert_eq!(lifo.pop(&head), Some(3));
    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.pop(&head), None);
}

#[test]
fn canceling_a_proposal_leaves_the_predecessor_owned_by_the_stack() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    head.banks[0].store(CLOSED - 1, Relaxed);
    assert_eq!(lifo.pop(&head), None);
    lifo.push(&head, 0);
    let expected = BankedLifo::current(&head);
    let (_, predecessor) = lifo.encoding.unpack(expected);
    assert!(lifo.pin(&head, expected, predecessor));
    let candidate = lifo
        .free_records
        .take_below(lifo.encoding.bound(2))
        .unwrap();
    lifo.write_record(candidate, 1, lifo.record_epoch(predecessor), 2, predecessor);
    let candidate_refs = &lifo.records[candidate].refs;
    assert_eq!(
        candidate_refs.compare_exchange(3, 4, AcqRel, Acquire),
        Ok(3)
    );

    lifo.push(&head, 2);
    assert!(!BankedLifo::replace(
        &head,
        expected,
        lifo.encoding.pack(2, candidate)
    ));
    lifo.release_record(candidate, 3);
    lifo.release_record(predecessor, 1);

    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.pop(&head), Some(0));
    assert_eq!(candidate_refs.load(Acquire), 1);
    lifo.release_record(candidate, 1);
    for record in &lifo.records {
        assert_eq!(record.refs.load(Acquire), 0);
    }
    for epoch in &lifo.epochs {
        assert_eq!(epoch.refs.load(Acquire), 0);
    }
}
