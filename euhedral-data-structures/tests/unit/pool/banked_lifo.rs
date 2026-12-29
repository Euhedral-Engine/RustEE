use super::{
    BankedLifo, CLOSED, COHORT, FIRST_EPOCH, FROZEN, LAST_STAMP, LifoHead, NO_DEBT, UNINITIALIZED,
    cursor,
};
use std::sync::atomic::Ordering::Acquire;

#[test]
fn a_paused_guarded_bank_allows_other_bank_then_cohort_progress() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    stage(&head, cursor(0, LAST_STAMP << 1));
    let (stale, paused_first) = head.fast.guard_current().ok().unwrap();
    let stale_next = lifo.successor(0);
    assert_eq!(lifo.pop(&head), Some(0));
    lifo.push(&head, 0);
    assert_eq!((head.fast.tagged.load() >> 32) as u32 & 1, 1);
    assert_ne!(head.fast.banks[0].load(), CLOSED);
    assert_eq!(head.fast.tagged.read_cohort(), UNINITIALIZED);

    stage(&head, cursor(0, (LAST_STAMP << 1) | 1));
    let (_, paused_second) = head.fast.guard_current().ok().unwrap();
    assert_eq!(lifo.pop(&head), Some(0));
    lifo.push(&head, 0);
    assert_eq!((head.fast.tagged.load() >> 32) as u32, COHORT);
    assert!(!head.fast.replace_guarded(&paused_first, stale, stale_next));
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
        let bank = (head.fast.tagged.load() >> 32) as u32 & 1;
        stage(&head, cursor(0, (LAST_STAMP << 1) | bank));
        let slot = lifo.pop(&head).unwrap();
        assert_eq!(slot, 0);
        lifo.push(&head, slot);
    }
    assert_eq!(head.fast.tagged.read_cohort(), UNINITIALIZED);
    assert_eq!(lifo.detach(&head), 0);
    assert_eq!(lifo.successor(0), 1);
    assert!(lifo.is_empty(&head));
}

#[test]
fn a_paused_freezer_leaves_the_other_bank_and_then_the_cohort_available() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    stage(&head, cursor(1, FROZEN));

    lifo.push(&head, 0);
    assert_eq!((head.fast.tagged.load() >> 32) as u32 & 1, 1);
    assert_eq!(head.fast.banks[0].load(), 0);
    stage(&head, cursor(0, (LAST_STAMP << 1) | 1));
    let (_, paused) = head.fast.guard_current().ok().unwrap();
    assert_eq!(lifo.detach(&head), 0);
    assert!(lifo.is_empty(&head));
    for slot in (0..4).rev() {
        lifo.push(&head, slot);
    }
    assert_eq!((head.fast.tagged.load() >> 32) as u32, COHORT);
    head.fast.banks[0].close();
    drop(paused);

    assert_eq!(lifo.detach(&head), 0);
    lifo.push(&head, 0);
    assert_eq!(lifo.pop(&head), Some(0));
    for slot in 1..3 {
        assert_eq!(lifo.successor(slot), slot + 1);
    }
    assert!(lifo.is_empty(&head));
}

#[test]
fn the_head_encoding_preserves_the_largest_logical_capacity() {
    use super::encoding::Encoding;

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

#[test]
fn released_drain_slots_can_be_reused_while_admitted_pops_keep_the_prefix() {
    let lifo = BankedLifo::new(4, true).unwrap();
    let head = lifo.head(true);
    stage(&head, cursor(0, COHORT));
    lifo.prepare_cohort(&head, head.fast.tagged.load());
    for available in [4, 3] {
        assert!(lifo.claim_pop(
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
    stage(&head, cursor(super::END, COHORT));
    assert_eq!(lifo.pop(&head), None);
    lifo.push(&head, 0);
    let expected = head.fast.tagged.current();
    let (_, predecessor) = lifo.encoding.unpack(expected);
    assert!(lifo.pin(&head, expected, predecessor));
    let candidate = lifo
        .free_records
        .take_below(lifo.encoding.bound(2))
        .unwrap();
    lifo.write_record(candidate, 1, lifo.record_epoch(predecessor), 2, predecessor);
    let candidate_refs = &lifo.records[candidate].refs;
    assert_eq!(candidate_refs.try_pin(3), Ok(3));

    lifo.push(&head, 2);
    assert!(!lifo.claim_push(&head, expected, lifo.encoding.pack(2, candidate)));
    lifo.release_record(candidate, 3);
    lifo.release_record(predecessor, 1);

    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.pop(&head), Some(0));
    assert_eq!(candidate_refs.load(Acquire), 1);
    lifo.release_record(candidate, 1);
    for record in &lifo.records {
        assert_eq!(record.refs.load(Acquire), 0);
    }
    let capacity = lifo.epochs.len();
    let claimed = (0..capacity)
        .map(|_| lifo.free_epochs.take_below(capacity).unwrap())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(claimed, (0..capacity).collect());
    for id in claimed {
        lifo.free_epochs.release(id);
    }
}

fn stage(head: &LifoHead, word: u64) {
    assert!(
        head.fast
            .tagged
            .replace(head.fast.tagged.sample(), word)
            .is_ok()
    );
}

#[test]
fn the_next_push_reuses_a_record_released_by_remove() {
    let lifo = BankedLifo::new(3, true).unwrap();
    let head = lifo.head(true);
    stage(&head, cursor(0, COHORT));

    assert_eq!(lifo.pop(&head), Some(0));
    let (available, first_record) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 2);
    assert_eq!(first_record, 0);

    assert_eq!(lifo.pop(&head), Some(1));
    let (available, second_record) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 1);
    assert_ne!(second_record, first_record);
    assert_eq!(lifo.records[first_record].refs.load(Acquire), 0);

    lifo.push(&head, 1);
    assert_eq!(
        lifo.encoding.unpack(head.fast.tagged.current()),
        (2, first_record),
    );
    assert_eq!(lifo.pop(&head), Some(1));
    assert_eq!(lifo.pop(&head), Some(2));
    assert!(lifo.is_empty(&head));
}

#[test]
fn a_predecessor_stays_reserved_from_its_final_decrement_until_bitmap_return() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));

    lifo.push(&head, 0);
    let (available, predecessor) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 1);
    lifo.push(&head, 1);
    let expected = head.fast.tagged.current();
    let (available, current) = lifo.encoding.unpack(expected);
    assert_eq!(available, 2);
    assert_ne!(current, predecessor);
    let admitted = lifo.encoding.pack(available - 1, current);
    assert!(lifo.claim_pop(&head, expected, admitted));

    let successor = &lifo.records[current];
    assert_eq!(successor.take_debt(), predecessor as u64);
    let references = u64::from(successor.birth()) + 1;
    let old_record = &lifo.records[predecessor];
    assert_eq!(old_record.count().release(references), references);

    // Sample between the final count decrement and the physical return.
    assert!(!lifo.is_empty(&head));
    assert_eq!(head.fast.tagged.current(), admitted);
    assert_eq!(successor.debt(), NO_DEBT as u64);
    assert_eq!(old_record.refs.load(Acquire), 0);
    assert_eq!(
        lifo.free_records.take_below(predecessor + 1),
        None,
        "the predecessor's bitmap slot was reusable before its return"
    );

    lifo.release_epoch(lifo.record_epoch(predecessor));
    old_record.return_slot(&lifo.free_records, predecessor);
    assert_eq!(
        lifo.remove_pinned(
            &head,
            admitted,
            available - 1,
            current,
            lifo.record_epoch(current),
        ),
        Some(1)
    );
    assert_eq!(
        lifo.encoding.unpack(head.fast.tagged.current()),
        (1, predecessor)
    );
    assert_eq!(old_record.refs.load(Acquire), 2);
    assert_eq!(lifo.pop(&head), Some(0));
    assert!(lifo.is_empty(&head));
}

#[test]
fn popping_a_full_counted_cohort_pays_its_predecessor_debt() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));
    lifo.push(&head, 0);
    lifo.push(&head, 1);
    let (_, predecessor) = lifo.encoding.unpack(head.fast.tagged.current());

    lifo.push(&head, 2);
    let (available, current) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 3);
    assert_ne!(current, predecessor);
    assert_eq!(lifo.records[current].debt(), predecessor as u64);
    assert!(lifo.records[predecessor].refs.load(Acquire) > 0);

    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.records[current].debt(), NO_DEBT as u64);
    assert_eq!(lifo.pop(&head), Some(1));
    assert_eq!(lifo.pop(&head), Some(0));
    assert!(lifo.is_empty(&head));
}

#[test]
fn paying_predecessor_debt_leaves_an_earlier_raw_pin_live() {
    let lifo = BankedLifo::new(4, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));
    lifo.push(&head, 0);
    lifo.push(&head, 1);
    let expected = head.fast.tagged.current();
    let (_, predecessor) = lifo.encoding.unpack(expected);
    assert!(lifo.pin(&head, expected, predecessor));

    lifo.push(&head, 3);
    let (_, current) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_ne!(current, predecessor);
    assert_eq!(lifo.records[current].debt(), predecessor as u64);
    assert_eq!(lifo.pop(&head), Some(3));
    assert_eq!(lifo.records[current].debt(), NO_DEBT as u64);
    assert_eq!(lifo.records[predecessor].refs.load(Acquire), 1);

    lifo.release_record(predecessor, 1);
    assert_eq!(lifo.records[predecessor].refs.load(Acquire), 0);
    assert_eq!(lifo.pop(&head), Some(1));
    assert_eq!(lifo.pop(&head), Some(0));
    assert!(lifo.is_empty(&head));
}

#[test]
fn paying_predecessor_debt_leaves_the_earlier_admitted_reference_live() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));
    lifo.push(&head, 0);
    lifo.push(&head, 1);
    let expected = head.fast.tagged.current();
    let (available, predecessor) = lifo.encoding.unpack(expected);
    assert_eq!(available, 2);
    assert!(lifo.claim_pop(&head, expected, lifo.encoding.pack(1, predecessor)));

    lifo.push(&head, 2);
    let (available, current) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 2);
    assert_ne!(current, predecessor);
    assert_eq!(lifo.records[current].debt(), predecessor as u64);
    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.records[current].debt(), NO_DEBT as u64);
    assert_eq!(lifo.records[predecessor].refs.load(Acquire), 1);

    let epoch = lifo.record_epoch(predecessor);
    lifo.retain_epoch_from_record(predecessor, epoch);
    lifo.release_record(predecessor, 1);
    assert_eq!(lifo.records[predecessor].refs.load(Acquire), 0);
    let mut remaining = [
        lifo.pop(&head).unwrap(),
        lifo.finish_detached_pop(&head, epoch),
    ];
    remaining.sort_unstable();
    assert_eq!(remaining, [0, 1]);
    assert!(lifo.is_empty(&head));
}

#[test]
fn clearing_a_counted_drain_releases_its_predecessor() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));
    lifo.push(&head, 0);
    let (_, predecessor) = lifo.encoding.unpack(head.fast.tagged.current());
    lifo.push(&head, 1);
    let (available, current) = lifo.encoding.unpack(head.fast.tagged.current());
    assert_eq!(available, 2);
    assert_ne!(current, predecessor);
    assert_eq!(lifo.records[current].debt(), predecessor as u64);

    let first = lifo.detach(&head);
    assert_eq!(first, 1);
    assert_eq!(lifo.successor(first), 0);
    assert_eq!(lifo.successor(0), super::END);
    assert!(lifo.is_empty(&head));
    assert_eq!(lifo.records[predecessor].refs.load(Acquire), 0);
    assert_eq!(lifo.records[current].refs.load(Acquire), 0);

    lifo.push(&head, first);
    assert_eq!(
        lifo.encoding.unpack(head.fast.tagged.current()),
        (1, predecessor)
    );
    assert_eq!(lifo.pop(&head), Some(first));
}

#[test]
fn pushing_past_a_closed_cohort_releases_its_predecessor() {
    let lifo = BankedLifo::new(3, false).unwrap();
    let head = lifo.head(false);
    stage(&head, cursor(super::END, COHORT));
    lifo.push(&head, 0);
    let (_, predecessor) = lifo.encoding.unpack(head.fast.tagged.current());
    lifo.push(&head, 1);
    let active = head.fast.tagged.current();
    let (available, current) = lifo.encoding.unpack(active);
    let closed = lifo.encoding.pack(0, current);
    assert_eq!(available, 2);
    assert_eq!(lifo.records[current].debt(), predecessor as u64);
    assert!(lifo.claim_drain(&head, active, closed));

    lifo.push(&head, 2);
    assert_eq!(
        lifo.encoding.unpack(head.fast.tagged.current()),
        (1, predecessor)
    );
    assert_eq!(
        lifo.records[current].refs.load(Acquire),
        u64::from(available)
    );

    let epoch = lifo.epoch(&head, lifo.record_epoch(current));
    let sealed = epoch.fetch_or_cursor(
        u64::from(available) << 32,
        std::sync::atomic::Ordering::AcqRel,
    );
    let drained = lifo.install_suffix(epoch, cursor(sealed as u32, available));
    lifo.release_record(current, u64::from(available));
    assert_eq!(drained, 1);
    assert_eq!(lifo.successor(drained), 0);
    assert_eq!(lifo.successor(0), super::END);
    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.pop(&head), None);
}

#[test]
fn extension_links_to_the_new_occupation_after_a_repeated_head_word() {
    let lifo = BankedLifo::new(5, true).unwrap();
    let head = lifo.head(true);
    stage(&head, cursor(0, COHORT));
    assert_eq!(lifo.pop(&head), Some(0));
    assert_eq!(lifo.pop(&head), Some(1));
    let (expected, available, id) = lifo.sample_push(&head);
    assert_eq!(available, 3);
    assert_eq!(lifo.pop(&head), Some(2));
    assert_eq!(lifo.records[id].refs.load(Acquire), 0);
    lifo.push(&head, 0);
    assert_eq!(head.fast.tagged.current(), expected);
    assert!(lifo.pin(&head, expected, id));
    assert!(lifo.try_extend_push(&head, &lifo.links[1], 1, expected, available, id));
    for item in [1, 0, 3, 4] {
        assert_eq!(lifo.pop(&head), Some(item));
    }
    assert_eq!(lifo.pop(&head), None);
}

// Stop after the real count change, before the first attempt to remove a link.
// The stale removal fails after the push. The retry keeps the original
// epoch and does not reserve a second item.
impl BankedLifo {
    pub(in crate::pool) fn stage_open_cohort(&self, head: &LifoHead) {
        let slot = head.fast.tagged.load() as u32;
        stage(head, cursor(slot, COHORT));
        self.prepare_cohort(head, head.fast.tagged.load());
    }

    pub(in crate::pool) fn pop_across_push(&self, head: &LifoHead, push: impl FnOnce()) -> u32 {
        let expected = head.fast.tagged.current();
        let (available, predecessor) = self.encoding.unpack(expected);
        assert_eq!(available, 2);
        let admitted = self.encoding.pack(1, predecessor);
        assert!(self.claim_pop(head, expected, admitted));
        let epoch = self.record_epoch(predecessor);

        push();
        assert_eq!(
            self.remove_pinned(head, admitted, 1, predecessor, epoch),
            None
        );
        self.retain_epoch_from_record(predecessor, epoch);
        self.release_record(predecessor, 1);

        let current = head.fast.tagged.current();
        let (available, id) = self.encoding.unpack(current);
        assert_eq!(available, 2);
        assert!(self.pin(head, current, id));
        assert_eq!(self.record_epoch(id), epoch);
        let slot = self
            .remove_pinned(head, current, available, id, epoch)
            .unwrap();
        self.release_epoch(epoch);
        slot
    }
}
