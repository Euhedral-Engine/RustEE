//! A source can keep plain state behind one claim. Nested or concurrent entry fails.

mod claim;

use claim::Gate;
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem;
use std::ops::{Deref, DerefMut};

/// A claim grants exclusive access until the guard releases it. Thread safe for sendable values.
/// Successful and failed claims use sequential consistency for wakeups.
pub struct SourceCell<T> {
    value: UnsafeCell<T>,
    /// The token of the thread inside, or 0.
    inside: Gate,
}

// SAFETY: the value is reached only through a guard, and the claim admits one guard at a time, so
// sharing the cell moves the `T` between threads without ever aliasing it.
unsafe impl<T: Send> Sync for SourceCell<T> {}

impl<T> SourceCell<T> {
    pub const fn new(value: T) -> Self {
        Self {
            value: UnsafeCell::new(value),
            inside: Gate::new(),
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
        match self.inside.claim(token) {
            Ok(()) => Ok(SourceGuard {
                cell: self,
                marker: PhantomData,
            }),
            Err(nested) => Err(nested),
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
    /// Releases the claim with a release store and a sequentially consistent fence.
    /// Use this before checking for work left by a refused caller.
    #[inline]
    pub fn release_seq_cst(self) {
        let cell = self.cell;
        mem::forget(self);
        cell.inside.release_seq_cst();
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
        self.cell.inside.release();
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
#[path = "../../tests/unit/generics/source_cell.rs"]
mod tests;
