use super::*;
use std::collections::HashSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

struct Tracked {
    id: usize,
    drops: Arc<AtomicUsize>,
}

impl Drop for Tracked {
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
    let drops = Arc::new(AtomicUsize::new(0));
    let mailbox = Mailbox::new();
    mailbox.replace(Tracked {
        id: 1,
        drops: Arc::clone(&drops),
    });
    assert!(!mailbox.is_empty_seq_cst());
    mailbox.replace_seq_cst(Tracked {
        id: 2,
        drops: Arc::clone(&drops),
    });
    assert_eq!(drops.load(Ordering::Acquire), 1);

    let taken = mailbox.take().expect("latest value is present");
    assert_eq!(taken.id, 2);
    assert!(mailbox.is_empty_seq_cst());
    assert!(mailbox.take().is_none());
    assert_eq!(drops.load(Ordering::Acquire), 1);
    drop(taken);
    assert_eq!(drops.load(Ordering::Acquire), 2);
}

#[test]
fn drop_frees_an_undrained_value_exactly_once() {
    let drops = Arc::new(AtomicUsize::new(0));
    {
        let mailbox = Mailbox::new();
        mailbox.replace(Tracked {
            id: 7,
            drops: Arc::clone(&drops),
        });
        assert_eq!(drops.load(Ordering::Acquire), 0);
    }
    assert_eq!(drops.load(Ordering::Acquire), 1);
}

#[test]
fn concurrent_writers_and_single_consumer_drop_every_value_exactly_once() {
    const WRITERS: usize = 3;
    const PER_WRITER: usize = if cfg!(miri) { 12 } else { 400 };
    let drops = Arc::new(AtomicUsize::new(0));
    let mailbox = Mailbox::new();
    let mut writers_done = false;
    let mut seen = HashSet::new();

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(WRITERS);
        for writer in 0..WRITERS {
            let mailbox = &mailbox;
            let drops = Arc::clone(&drops);
            handles.push(scope.spawn(move || {
                for step in 0..PER_WRITER {
                    let id = writer * PER_WRITER + step;
                    let item = Tracked {
                        id,
                        drops: Arc::clone(&drops),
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
        assert!(seen.insert(item.id), "duplicate delivery of id {}", item.id);
    }
    assert!(mailbox.is_empty_seq_cst());
    assert_eq!(
        drops.load(Ordering::Acquire),
        WRITERS * PER_WRITER,
        "every produced value must be dropped exactly once"
    );
}
