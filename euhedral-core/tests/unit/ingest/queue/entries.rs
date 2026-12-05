use super::*;

#[cfg(not(loom))]
mod single {
    use super::*;

    #[test]
    fn an_offer_enters_until_the_source_is_closed_and_the_refused_entry_is_not_undone() {
        let entries = Entries::new();
        assert!(entries.enter());
        assert!(!entries.close_if_empty(), "one offer is in");
        entries.leave(1);
        assert!(entries.close_if_empty());
        assert!(entries.is_closed());
        assert!(!entries.enter());
        assert!(entries.is_closed(), "refused entries leave it closed");
    }

    #[test]
    fn a_forced_close_keeps_the_entries_and_leaving_them_stays_closed() {
        let entries = Entries::new();
        assert!(entries.enter());
        assert!(entries.enter());
        entries.close();
        entries.leave(2);
        assert!(entries.is_closed());
        assert!(!entries.enter());
        assert!(!entries.close_if_empty(), "already closed");
    }
}

/// The count under every interleaving of an offer and the worker's close: an offer that enters is run or refused,
/// never both.
#[cfg(loom)]
mod model {
    use super::*;
    use loom::sync::Arc;
    use loom::thread;

    #[test]
    fn model_an_entered_offer_blocks_the_close_and_a_refused_one_is_never_queued() {
        loom::model(|| {
            let entries = Arc::new(Entries::new());
            let queued = Arc::new(loom::sync::atomic::AtomicUsize::new(0));
            let offer = {
                let (entries, queued) = (entries.clone(), queued.clone());
                thread::spawn(move || {
                    let entered = entries.enter();
                    if entered {
                        queued.fetch_add(1, Ordering::SeqCst);
                    }
                    entered
                })
            };
            // The worker found the queue empty and tries to end.
            let closed = entries.close_if_empty();
            let entered = offer.join().unwrap();
            assert_ne!(closed, entered, "the close or the entry wins, never both");
            if closed {
                assert_eq!(
                    queued.load(Ordering::SeqCst),
                    0,
                    "a refused offer queued nothing"
                );
                assert!(entries.is_closed());
            } else {
                assert!(
                    !entries.close_if_empty(),
                    "the entered frame is still counted"
                );
                entries.leave(1);
                assert!(
                    entries.close_if_empty(),
                    "once it is delivered the source ends"
                );
            }
        });
    }

    #[test]
    fn model_a_forced_close_never_lets_a_later_offer_in() {
        loom::model(|| {
            let entries = Arc::new(Entries::new());
            let offer = {
                let entries = entries.clone();
                thread::spawn(move || {
                    let entered = entries.enter();
                    if entered {
                        entries.leave(1);
                    }
                })
            };
            entries.close();
            offer.join().unwrap();
            assert!(!entries.enter());
        });
    }
}
