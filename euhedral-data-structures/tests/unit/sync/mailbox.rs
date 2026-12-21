use super::*;
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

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
fn empty_mailbox_takes_none_and_reports_empty() {
    let mailbox: Mailbox<u64> = Mailbox::new();
    assert!(mailbox.is_empty_seq_cst());
    assert!(mailbox.take().is_none());
    assert!(mailbox.is_empty_seq_cst());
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

#[test]
fn concurrent_writers_and_single_consumer_drop_every_value_exactly_once() {
    const WRITERS: usize = 3;
    const PER_WRITER: usize = if cfg!(miri) { 12 } else { 400 };
    let drops = [const { AtomicUsize::new(0) }; WRITERS * PER_WRITER];
    let mailbox = Mailbox::new();
    let mut writers_done = false;
    let mut seen = HashSet::new();

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(WRITERS);
        for writer in 0..WRITERS {
            let mailbox = &mailbox;
            let drops = &drops;
            handles.push(scope.spawn(move || {
                for step in 0..PER_WRITER {
                    let id = writer * PER_WRITER + step;
                    let item = Tracked {
                        id,
                        drops: &drops[id],
                    };
                    if step % 2 == 0 {
                        mailbox.replace(item);
                    } else {
                        mailbox.replace_seq_cst(item);
                    }
                }
            }));
        }

        while !writers_done {
            if let Some(item) = mailbox.take() {
                assert!(item.id < drops.len(), "unknown id {}", item.id);
                assert!(seen.insert(item.id), "duplicate delivery of id {}", item.id);
            }
            if handles.iter().all(|handle| handle.is_finished()) {
                writers_done = true;
            }
        }
        for handle in handles {
            handle.join().unwrap();
        }
    });

    if let Some(item) = mailbox.take() {
        assert!(item.id < drops.len(), "unknown id {}", item.id);
        assert!(seen.insert(item.id), "duplicate delivery of id {}", item.id);
    }
    assert!(mailbox.is_empty_seq_cst());
    drop(mailbox);
    for (id, count) in drops.iter().enumerate() {
        assert_eq!(
            count.load(Ordering::Acquire),
            1,
            "destruction count for id {id}"
        );
    }
}
