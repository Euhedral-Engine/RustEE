// verus: trusted
//! Reference acquisition from the same cell used by the Loom build.

use super::super::loom::UnsafeCell;
use super::Owned;
use std::marker::PhantomData;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
pub(super) use vstd::resource::frac::FracGhost;

#[cfg(verus_keep_ghost)]
#[path = "verus/permission.rs"]
mod permission;
#[cfg(verus_keep_ghost)]
pub use permission::OwnedPermission;

verus! {

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct RawCell<T>(UnsafeCell<T>);

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct RawRead<'a, T> {
    #[cfg(loom)]
    pointer: loom::cell::ConstPtr<T>,
    #[cfg(not(loom))]
    pointer: *const T,
    lifetime: PhantomData<&'a T>,
}

#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub(super) struct RawWrite<'a, T> {
    #[cfg(loom)]
    pointer: loom::cell::MutPtr<T>,
    #[cfg(not(loom))]
    pointer: *mut T,
    lifetime: PhantomData<&'a mut T>,
}

impl<T> RawCell<T> {
    pub(super) uninterp spec fn id(&self) -> Loc;

    #[verifier::external_body]
    #[inline]
    pub(super) fn new(value: T) -> (result: (Self, Tracked<FracGhost<T>>))
        ensures
            result.0.id() == result.1@.id(),
            result.1@.frac() == 1real,
            result.1@@ == value,
        no_unwind
    {
        (Self(UnsafeCell::new(value)), Tracked::assume_new())
    }

    #[verifier::external_body]
    #[inline]
    pub(super) unsafe fn read<'a>(&'a self, Tracked(permission): Tracked<&'a FracGhost<T>>)
        -> (access: RawRead<'a, T>)
        requires permission.id() == self.id(), permission.frac() > 0real,
        ensures access.id() == self.id(),
        no_unwind
    {
        RawRead {
            #[cfg(loom)]
            pointer: self.0.get(),
            #[cfg(not(loom))]
            pointer: self.0.with(|pointer| pointer),
            lifetime: PhantomData,
        }
    }

    #[verifier::external_body]
    #[inline]
    pub(super) unsafe fn write<'a>(&'a self, Tracked(permission): Tracked<&FracGhost<T>>)
        -> (access: RawWrite<'a, T>)
        requires permission.id() == self.id(), permission.frac() == 1real,
        ensures access.id() == self.id(),
        no_unwind
    {
        RawWrite {
            #[cfg(loom)]
            pointer: self.0.get_mut(),
            #[cfg(not(loom))]
            pointer: self.0.with_mut(|pointer| pointer),
            lifetime: PhantomData,
        }
    }
}

impl<T> RawRead<'_, T> {
    pub(super) uninterp spec fn id(&self) -> Loc;

    #[verifier::external_body]
    #[inline]
    pub(super) fn borrow<'a>(&'a self, Tracked(permission): Tracked<&'a FracGhost<T>>) -> (value: &'a T)
        requires permission.id() == self.id(), permission.frac() > 0real,
        ensures *value == permission@,
        no_unwind
    {
        // SAFETY: the guard holds the read permission for the reference's lifetime.
        #[cfg(loom)]
        unsafe { self.pointer.deref() }
        #[cfg(not(loom))]
        unsafe { &*self.pointer }
    }
}

impl<T> RawWrite<'_, T> {
    pub(super) uninterp spec fn id(&self) -> Loc;

    #[verifier::external_body]
    #[inline]
    pub(super) fn borrow<'a>(&'a mut self, Tracked(permission): Tracked<&'a mut FracGhost<T>>) -> (value: &'a mut T)
        requires old(permission).id() == old(self).id(), old(permission).frac() == 1real,
        ensures
            *value == old(permission)@,
            *final(value) == final(permission)@,
            final(permission).id() == old(self).id(),
            final(permission).frac() == 1real,
        no_unwind
    {
        // SAFETY: the guard holds the exclusive permission for the reference's lifetime.
        #[cfg(loom)]
        unsafe { self.pointer.deref() }
        #[cfg(not(loom))]
        unsafe { &mut *self.pointer }
    }
}

} // verus!

// SAFETY: read and write require the caller's ordering and permit shared access only when T is Sync.
unsafe impl<T: Send + Sync> Sync for RawCell<T> {}

impl<T: std::fmt::Debug> std::fmt::Debug for Owned<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Owned").finish_non_exhaustive()
    }
}
