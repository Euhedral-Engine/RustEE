use super::word::{COHORT, FROZEN, cursor};
use super::{BankedLifo, CLOSED, FIRST_EPOCH, LifoHead, UNINITIALIZED};

const LAST_STAMP: u32 = (FROZEN - 2) >> 1;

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

fn stage(head: &LifoHead, word: u64) {
    assert!(
        head.fast
            .tagged
            .replace(head.fast.tagged.sample(), word)
            .is_ok()
    );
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
