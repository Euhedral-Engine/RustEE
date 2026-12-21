// verus: proven
use vstd::prelude::*;

use super::PoolRecycler;
use super::return_drop::{Reset, catch_reset, finish_return, unwinding};
use crate::cleanup::{drop_quietly, resume};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {

/// Owned `Box<T>` smart pointer that resets and returns its allocation to a pool on drop.
///
/// `Pooled<T>` is `Send` when `T: Send` and `Sync` when `T: Send + Sync`, while remaining `!Sync`
/// when `T` is `!Sync`:
///
/// ```compile_fail
/// use std::cell::Cell;
/// use euhedral_data_structures::pool::Pooled;
///
/// fn require_sync<U: Sync>() {}
/// require_sync::<Pooled<Cell<u64>>>();
/// ```
///
/// If `reset` panics during [`recycle`](Self::recycle) or [`Drop`], the `Box<T>` is dropped without
/// returning a partially reset object to the pool.
/// When automatic return is refused, `Drop` contains a panic from destroying the rejected box.
#[verifier::reject_recursive_types(T)]
pub struct Pooled<T> {
    value: Option<Box<T>>,
    recycler: PoolRecycler<Box<T>>,
    reset: Reset<T>,
}

/// The completed return path after consuming the guard's box.
#[allow(dead_code, reason = "used only in proof receipts")]
pub ghost enum BoxReturn {
    Recycled(bool),
    ResetPanicSuppressed,
}

impl<T> Pooled<T> {
    pub closed spec fn boxed(&self) -> Option<Box<T>> {
        self.value
    }

    pub closed spec fn return_namespace(&self) -> int {
        self.recycler.namespace()
    }
}

} // verus!

#[verus_verify]
impl<T> Pooled<T> {
    /// Wraps `value` so dropping the returned handle runs `reset(&mut *value)` and recycles the box.
    #[verus_spec(guard =>
        ensures guard.boxed() == Some(value), guard.return_namespace() == recycler.namespace(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn with_reset(
        value: Box<T>,
        recycler: PoolRecycler<Box<T>>,
        reset: Reset<T>,
    ) -> Self {
        Self {
            value: Some(value),
            recycler,
            reset,
        }
    }

    /// Detaches the original box without running the reset callback or offering it to the pool.
    #[verus_spec(result =>
        requires self.boxed() is Some,
        ensures Some(result) == self.boxed(),
    )]
    #[inline]
    pub fn into_box(mut self) -> Box<T> {
        self.take_box()
    }

    /// Resets and returns the box, reporting whether the pool accepted it.
    ///
    /// # Panics
    ///
    /// Propagates a reset panic after dropping the box. During an existing unwind,
    /// quiets the reset panic and returns false.
    #[verus_spec(returned =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<BoxReturn>
        requires self.boxed() is Some,
        ensures
            match receipt@ {
                BoxReturn::Recycled(result) => returned == result,
                BoxReturn::ResetPanicSuppressed => !returned,
            },
    )]
    #[inline]
    pub fn recycle(mut self) -> bool {
        let boxed = self.take_box();
        proof_decl! { let ghost outcome; }
        let returned = {
            proof_with! { Tracked(view) => Ghost(outcome) }
            self.return_box(boxed, false)
        };
        proof_with! { |= Ghost(outcome) }
        returned
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>
        ensures final(self).boxed().is_none(),
    )]
    pub(super) fn return_on_drop(&mut self) {
        if let Some(boxed) = self.value.take() {
            proof_decl! { let ghost _receipt; }
            proof_with! { Tracked(view) => Ghost(_receipt) }
            self.return_box(boxed, true);
        }
    }

    #[verus_spec(returned =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<BoxReturn>
        ensures
            match receipt@ {
                BoxReturn::Recycled(result) => returned == result,
                BoxReturn::ResetPanicSuppressed => !returned,
            },
    )]
    #[inline]
    fn return_box(&self, mut boxed: Box<T>, automatic: bool) -> bool {
        match catch_reset(&mut *boxed, &self.reset) {
            Ok(()) => {
                proof_decl! { let ghost _offer; }
                let offer = {
                    proof_with! { Tracked(&mut *view), Tracked(None) => Ghost(_offer) }
                    self.recycler.try_recycle(boxed)
                };
                let returned = finish_return(offer, automatic);
                proof_with! { |= Ghost(BoxReturn::Recycled(returned)) }
                returned
            }
            Err(panic) => {
                drop_quietly(boxed);
                if unwinding() {
                    drop_quietly(panic);
                    proof_with! { |= Ghost(BoxReturn::ResetPanicSuppressed) }
                    false
                } else {
                    resume(panic)
                }
            }
        }
    }

    #[verus_spec(boxed =>
        requires old(self).boxed() is Some,
        ensures
            old(self).boxed() == Some(boxed),
            final(self).boxed().is_none(),
            final(self).return_namespace() == old(self).return_namespace(),
    )]
    fn take_box(&mut self) -> Box<T> {
        self.value
            .take()
            .expect("Pooled holds a value until consumed or dropped")
    }

    #[verus_spec(value =>
        requires self.boxed() is Some,
        ensures *value == *self.boxed().unwrap(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn value_ref(&self) -> &T {
        match &self.value {
            Some(value) => value,
            None => panic!("Pooled holds a value until consumed or dropped"),
        }
    }

    #[verus_spec(value =>
        requires old(self).boxed() is Some,
        ensures final(self).boxed() is Some,
            *value == *old(self).boxed().unwrap(),
            *final(value) == *final(self).boxed().unwrap(),
    )]
    #[inline]
    pub(super) fn value_mut(&mut self) -> &mut T {
        self.value
            .as_mut()
            .expect("Pooled holds a value until consumed or dropped")
    }
}
