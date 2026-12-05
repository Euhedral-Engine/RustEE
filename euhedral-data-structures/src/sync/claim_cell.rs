use super::loom::{AtomicBool, Ordering, fence};
use std::cell::UnsafeCell;
use std::fmt;
use std::marker::PhantomData;
use std::mem;
use std::ops::{Deref, DerefMut};

/// A claim that one thread at a time may hold, and that a thread that finds it held leaves alone.
///
/// A flag set by a compare-and-set and cleared by a store (Java's `draining` flag), over state the holder is
/// licensed to use. The cell holds that state and hands it out through a guard, so nothing outside a claim can
/// reach it.
///
/// A claimer that loses the compare-and-set never waits: it writes what it wants before it tries (a pending
/// request), and the holder looks for it after it lets go.
///
/// - [`try_claim`](Self::try_claim) is a compare-and-set (`SeqCst` on success and failure, so a
///   failed claim still participates in the `SeqCst` total order for Dekker wakeups).
/// - Dropping the guard stores `false` with release ordering, enough to hand the state to the next claimer.
/// - [`ClaimGuard::release_seq_cst`] stores `false` with release ordering and then executes a
///   `SeqCst` fence, issuing a single StoreLoad barrier that orders subsequent reads (a queue's
///   emptiness, a completion flag) after the release across all architectures.
pub struct ClaimCell<T> {
    claimed: AtomicBool,
    value: UnsafeCell<T>,
}

// SAFETY: the value is reached only through a guard, and the flag admits one guard at a time, so
// sharing the cell moves the `T` between threads without ever aliasing it.
unsafe impl<T: Send> Sync for ClaimCell<T> {}

impl<T> ClaimCell<T> {
    /// A free cell holding `value`.
    #[cfg(not(loom))]
    pub const fn new(value: T) -> Self {
        Self {
            claimed: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    /// A free cell holding `value`.
    #[cfg(loom)]
    pub fn new(value: T) -> Self {
        Self {
            claimed: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    /// Claims the state, or returns `None` when another claim (on this thread or another) is held.
    /// Never waits.
    #[inline]
    pub fn try_claim(&self) -> Option<ClaimGuard<'_, T>> {
        self.claimed
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .ok()
            .map(|_| ClaimGuard {
                cell: self,
                marker: PhantomData,
            })
    }

    /// Whether a claim is held now; a hint, since it may change before the caller acts on it.
    #[inline]
    pub fn is_claimed(&self) -> bool {
        self.claimed.load(Ordering::Relaxed)
    }

    /// The state, for the cell's exclusive owner.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// The state, for the cell's owner.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

impl<T: Default> Default for ClaimCell<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T> fmt::Debug for ClaimCell<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClaimCell")
            .field("claimed", &self.is_claimed())
            .finish_non_exhaustive()
    }
}

/// The state of a [`ClaimCell`], held until the guard drops or [`release_seq_cst`](Self::release_seq_cst)
/// gives it back.
///
/// Like a mutex guard, it is `Send` when `T` is and `Sync` only when `T` is.
#[must_use = "dropping the guard at once releases the claim"]
pub struct ClaimGuard<'a, T> {
    cell: &'a ClaimCell<T>,
    /// Keeps the auto traits off; the impls below say exactly when the guard is `Send` and `Sync`.
    marker: PhantomData<*const ()>,
}

// SAFETY: the guard is the cell's one access to a `T`, so moving it moves `&mut T`, which is
// `Send` exactly when `T` is.
unsafe impl<T: Send> Send for ClaimGuard<'_, T> {}
// SAFETY: a shared reference to the guard gives `&T`, which is `Send` exactly when `T` is `Sync`.
unsafe impl<T: Sync> Sync for ClaimGuard<'_, T> {}

impl<T> ClaimGuard<'_, T> {
    /// Gives the claim back with a release store followed by a sequentially consistent fence: the
    /// holder's next reads, `SeqCst` or not, are ordered after the release with a single StoreLoad
    /// barrier. A claimer that lost to this holder wrote its wakeup first, so the holder's re-check
    /// finds it or the claimer wins the next claim.
    #[inline]
    pub fn release_seq_cst(self) {
        let cell = self.cell;
        // The guard has nothing else to drop.
        mem::forget(self);
        cell.claimed.store(false, Ordering::Release);
        fence(Ordering::SeqCst);
    }
}

impl<T> Deref for ClaimGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the guard holds the cell's claim, so it is the only access to the value.
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> DerefMut for ClaimGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: as in `deref`, and `&mut self` makes the borrow exclusive.
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for ClaimGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.cell.claimed.store(false, Ordering::Release);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/claim_cell.rs"]
mod tests;

#[cfg(all(loom, test))]
mod loom_tests {
    use super::*;
    use loom::cell::UnsafeCell as LoomCell;
    use loom::sync::Arc;
    use loom::thread;

    /// A value the claim protects. Loom tracks its plain accesses, so a claim that did not pass the
    /// previous holder's writes on shows up as a data race.
    struct Payload {
        value: LoomCell<u32>,
    }

    // SAFETY: the payload is reached only while a claim is held.
    unsafe impl Send for Payload {}

    // The wakeup handshake (a flag set before a failed claim, read after `release_seq_cst`) needs
    // sequentially consistent ordering across a store and a later load, which loom's model of
    // `SeqCst` (acquire-release) does not check; `a_wakeup_set_before_a_failed_claim_...` runs it on
    // real threads.
    #[test]
    fn loom_two_claimers_exclude_each_other_and_see_prior_writes() {
        loom::model(|| {
            let cell = Arc::new(ClaimCell::new(Payload {
                value: LoomCell::new(0),
            }));
            let claimers: Vec<_> = (0..2)
                .map(|_| {
                    let cell = cell.clone();
                    thread::spawn(move || match cell.try_claim() {
                        Some(guard) => {
                            // SAFETY: the claim is held.
                            guard.value.with_mut(|slot| unsafe { *slot += 1 });
                            true
                        }
                        None => false,
                    })
                })
                .collect();
            let wins = claimers
                .into_iter()
                .map(|t| t.join().unwrap())
                .filter(|&won| won)
                .count();
            assert!(wins >= 1, "a free cell is won by someone");
            let guard = cell.try_claim().expect("both claimers are done");
            // SAFETY: the claim is held.
            let total = guard.value.with(|slot| unsafe { *slot });
            assert_eq!(total as usize, wins);
        });
    }
}
