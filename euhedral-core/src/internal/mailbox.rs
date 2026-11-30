use std::marker::PhantomData;
use std::ptr;
use std::sync::atomic::{AtomicPtr, Ordering};

/// A single-slot, latest-wins hand-off cell holding at most one owned `T`.
///
/// Writers publish by swapping in a freshly boxed value and dropping any superseded value; the
/// consumer swaps the slot back to null and takes sole ownership of the value. Nothing is shared
/// between threads after a hand-off, and dropping the mailbox frees any undrained value.
pub(crate) struct Mailbox<T> {
    ptr: AtomicPtr<T>,
    _marker: PhantomData<*mut T>,
}

// SAFETY: `Mailbox` transfers sole ownership of `T` from writer to reader (or drops it on
// replacement or drop) and never shares `&T` across threads, so `T: Send` suffices for both
// `Send` and `Sync`.
unsafe impl<T: Send> Send for Mailbox<T> {}
// SAFETY: as above; concurrent `replace` and `take` calls each receive exclusive ownership of any
// non-null pointer they swap out of `ptr`.
unsafe impl<T: Send> Sync for Mailbox<T> {}

impl<T> Mailbox<T> {
    /// An empty mailbox.
    pub(crate) const fn new() -> Self {
        Self {
            ptr: AtomicPtr::new(ptr::null_mut()),
            _marker: PhantomData,
        }
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `AcqRel` ordering.
    pub(crate) fn replace(&self, value: T) {
        self.replace_with(value, Ordering::AcqRel);
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `SeqCst` ordering for
    /// Dekker pairing with a [`ClaimCell`](euhedral_data_structures::sync::ClaimCell) release.
    pub(crate) fn replace_seq_cst(&self, value: T) {
        self.replace_with(value, Ordering::SeqCst);
    }

    fn replace_with(&self, value: T, order: Ordering) {
        let raw = Box::into_raw(Box::new(value));
        let old = self.ptr.swap(raw, order);
        if !old.is_null() {
            // SAFETY: every non-null pointer stored in `self.ptr` came from `Box::into_raw` here,
            // and `swap` transferred sole ownership of `old` to this caller.
            drop(unsafe { Box::from_raw(old) });
        }
    }

    /// Takes the pending value if present. Allocates nothing and avoids an atomic read-modify-write
    /// when the slot is empty.
    pub(crate) fn take(&self) -> Option<T> {
        if self.ptr.load(Ordering::Acquire).is_null() {
            return None;
        }
        let raw = self.ptr.swap(ptr::null_mut(), Ordering::AcqRel);
        if raw.is_null() {
            return None;
        }
        // SAFETY: as in `replace_with`, `swap` transferred sole ownership of `raw` to this caller.
        Some(*unsafe { Box::from_raw(raw) })
    }

    /// Whether the slot is empty, observed with `SeqCst` ordering for Dekker re-checks.
    pub(crate) fn is_empty_seq_cst(&self) -> bool {
        self.ptr.load(Ordering::SeqCst).is_null()
    }
}

impl<T> Default for Mailbox<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Drop for Mailbox<T> {
    fn drop(&mut self) {
        let raw = *self.ptr.get_mut();
        if !raw.is_null() {
            // SAFETY: `&mut self` grants exclusive access, and `raw` came from `Box::into_raw`.
            drop(unsafe { Box::from_raw(raw) });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize};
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
        let writers_done = AtomicBool::new(false);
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

            while !writers_done.load(Ordering::Acquire) {
                if let Some(item) = mailbox.take() {
                    assert!(seen.insert(item.id), "duplicate delivery of id {}", item.id);
                }
                if handles.iter().all(|handle| handle.is_finished()) {
                    writers_done.store(true, Ordering::Release);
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
}
