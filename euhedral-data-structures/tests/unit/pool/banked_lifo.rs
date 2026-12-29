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
