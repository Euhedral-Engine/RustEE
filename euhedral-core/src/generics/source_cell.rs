//! State that belongs to one lattice source.
//!
//! The lattice serializes a source's `pull` and `request`: one worker is inside either at a time,
//! and the interceptor's claim orders one worker's exit before the next worker's entry. State that
//! only those calls touch (and the actions [`LatticeReceiver::serialize`] runs in their place)
//! therefore needs no atomics and no lock. A source's lifecycle calls, which may arrive from any
//! thread, set atomics instead, and the source applies them to its cell in its next `request` or
//! `pull`.
//!
//! Use a [`SourceCell`] wherever the claim guards state the holder mutates, and a
//! [`ClaimCell`](euhedral_data_structures::sync::ClaimCell) only where the claim guards no state of its own (Java's
//! `draining` flag over a queue's consumer role).
//!
//! A [`SourceCell`] holds such state and checks the guarantee itself, in every build: entering takes
//! a claim with one compare-and-set (uncontended under the lattice), so a nested entry, or a direct
//! call that races the lattice, can never produce two live `&mut` to the state. The source decides
//! what a refused entry means: [`try_enter`](SourceCell::try_enter) hands the refusal back, as the
//! ingest sinks' `draining` flag does; [`enter`](SourceCell::enter) panics.
//!
//! [`LatticeReceiver::serialize`]: super::LatticeReceiver::serialize

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicUsize, Ordering, fence};

/// State that only a source's `pull` and `request` (and actions `serialize` runs) touch.
///
/// Entry takes a claim, a compare-and-set of the entering thread's token into `inside` (`SeqCst` on
/// success and failure, so a failed claim participates in the `SeqCst` total order for Dekker
/// wakeups), and the guard's drop gives it back (`Release` store of 0;
/// [`SourceGuard::release_seq_cst`] uses a `Release` store and `SeqCst` fence for Dekker wakeups).
/// The state is reached only through a guard, so at most one `&mut T` exists at a time in every
/// build.
pub struct SourceCell<T> {
    value: UnsafeCell<T>,
    /// The token of the thread inside, or 0.
    inside: AtomicUsize,
}

// SAFETY: the value is reached only through a guard, and the claim admits one guard at a time, so
// sharing the cell moves the `T` between threads without ever aliasing it.
unsafe impl<T: Send> Sync for SourceCell<T> {}

impl<T> SourceCell<T> {
    pub const fn new(value: T) -> Self {
        Self {
            value: UnsafeCell::new(value),
            inside: AtomicUsize::new(0),
        }
    }

    /// Takes the state for the duration of the guard, or hands back the refusal: `None` when the
    /// cell is already entered, from this thread (a nested entry) or from another. Never waits.
    #[inline]
    pub fn try_enter(&self) -> Option<SourceGuard<'_, T>> {
        self.claim().ok()
    }

    /// Takes the state for the duration of the guard.
    ///
    /// # Panics
    ///
    /// If the cell is already entered: "again on the same thread (a nested entry)" or "from
    /// another thread while one is inside". The check is made in every build.
    #[inline]
    #[track_caller]
    pub fn enter(&self) -> SourceGuard<'_, T> {
        match self.claim() {
            Ok(guard) => guard,
            Err(true) => panic!("SourceCell entered again on the same thread (a nested entry)"),
            Err(false) => panic!("SourceCell entered from another thread while one is inside"),
        }
    }

    /// The claim: `Err(true)` when this thread holds it, `Err(false)` when another does.
    #[inline]
    fn claim(&self) -> Result<SourceGuard<'_, T>, bool> {
        let token = thread_token();
        match self
            .inside
            .compare_exchange(0, token, Ordering::SeqCst, Ordering::SeqCst)
        {
            Ok(_) => Ok(SourceGuard {
                cell: self,
                marker: PhantomData,
            }),
            Err(holder) => Err(holder == token),
        }
    }

    /// The state, for the cell's exclusive owner.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// The state, for the cell's owner.
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

impl<T: Default> Default for SourceCell<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

/// The state of a [`SourceCell`], borrowed until the guard drops.
///
/// Like a mutex guard, it is `Send` when `T` is and `Sync` only when `T` is: a shared reference to
/// the guard hands out `&T`, so it must not let two threads at a `!Sync` value such as a `Cell`.
///
/// ```compile_fail
/// use euhedral_core::generics::SourceCell;
/// use std::cell::Cell;
///
/// fn needs_sync<T: Sync>(_: &T) {}
///
/// let cell = SourceCell::new(Cell::new(0));
/// let guard = cell.enter();
/// needs_sync(&guard); // a guard over a `Cell` is not `Sync`
/// ```
///
/// ```
/// use euhedral_core::generics::SourceCell;
///
/// fn needs_send_sync<T: Send + Sync>(_: &T) {}
///
/// let cell = SourceCell::new(0u64);
/// let guard = cell.enter();
/// needs_send_sync(&guard);
/// ```
pub struct SourceGuard<'a, T> {
    cell: &'a SourceCell<T>,
    /// Keeps the auto traits off; the impls below say exactly when the guard is `Send` and `Sync`.
    marker: PhantomData<*const ()>,
}

// SAFETY: the guard is the cell's one access to a `T`, so moving it moves `&mut T`, which is
// `Send` exactly when `T` is.
unsafe impl<T: Send> Send for SourceGuard<'_, T> {}
// SAFETY: a shared reference to the guard gives `&T`, which is `Send` exactly when `T` is `Sync`.
unsafe impl<T: Sync> Sync for SourceGuard<'_, T> {}

impl<T> SourceGuard<'_, T> {
    /// Gives the claim back with a release store followed by a sequentially consistent fence: reads
    /// of other state that follow (`Acquire` loads of a queue's counters, a completion flag) are
    /// ordered after the release with a single StoreLoad barrier. A holder that goes on to look for
    /// work a refused caller left for it (a pending request) releases this way.
    #[inline]
    pub fn release_seq_cst(self) {
        let cell = self.cell;
        mem::forget(self);
        cell.inside.store(0, Ordering::Release);
        fence(Ordering::SeqCst);
    }
}

impl<T> Deref for SourceGuard<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the guard holds the cell's claim, so it is the only access to the value.
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> DerefMut for SourceGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: as in `deref`, and `&mut self` makes the borrow exclusive.
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for SourceGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.cell.inside.store(0, Ordering::Release);
    }
}

/// A non-zero value unique to the calling thread while it lives: the address of a thread-local.
#[inline]
fn thread_token() -> usize {
    thread_local! {
        static TOKEN: u8 = const { 0 };
    }
    TOKEN.with(|token| std::ptr::from_ref(token) as usize)
}

#[cfg(test)]
#[path = "../../tests/unit/generics/source_cell/tests.rs"]
mod tests;
