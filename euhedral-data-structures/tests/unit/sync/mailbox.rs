use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Tracked<'a> {
    id: usize,
    drops: &'a AtomicUsize,
}

impl Drop for Tracked<'_> {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn replace_and_take_transfer_ownership_and_drop_superseded_values_once() {
    let displaced_drops = AtomicUsize::new(0);
    let latest_drops = AtomicUsize::new(0);
    let mailbox = Mailbox::new();
    mailbox.replace(Tracked {
        id: 1,
        drops: &displaced_drops,
    });
    assert!(!mailbox.is_empty_seq_cst());
    mailbox.replace_seq_cst(Tracked {
        id: 2,
        drops: &latest_drops,
    });
    assert_eq!(displaced_drops.load(Ordering::Acquire), 1);
    assert_eq!(latest_drops.load(Ordering::Acquire), 0);

    let taken = mailbox.take().expect("latest value is present");
    assert_eq!(taken.id, 2);
    assert!(mailbox.is_empty_seq_cst());
    assert!(mailbox.take().is_none());
    assert_eq!(displaced_drops.load(Ordering::Acquire), 1);
    assert_eq!(latest_drops.load(Ordering::Acquire), 0);
    drop(taken);
    assert_eq!(displaced_drops.load(Ordering::Acquire), 1);
    assert_eq!(latest_drops.load(Ordering::Acquire), 1);
}

#[test]
fn drop_frees_an_undrained_value_exactly_once() {
    let drops = AtomicUsize::new(0);
    {
        let mailbox = Mailbox::new();
        mailbox.replace(Tracked {
            id: 7,
            drops: &drops,
        });
        assert_eq!(drops.load(Ordering::Acquire), 0);
    }
    assert_eq!(drops.load(Ordering::Acquire), 1);
}
