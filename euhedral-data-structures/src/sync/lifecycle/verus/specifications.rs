// verus: trusted
//! The standard library owns lock acquisition and exclusion. The poison error owns its returned value.

#![allow(
    clippy::disallowed_types,
    reason = "LIFECYCLE(C16): specifications of the standard lifecycle lock primitives"
)]

use super::{ColdGuard, HotGuard, HotScope, LifecycleMutex, LifecycleRwLock};
use std::ops::{Deref, DerefMut};
use std::sync::{
    Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard, TryLockError,
};
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExMutex<T: ?Sized>(Mutex<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRwLock<T: ?Sized>(RwLock<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExMutexGuard<'a, T: ?Sized + 'a>(MutexGuard<'a, T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRwLockReadGuard<'a, T: ?Sized>(RwLockReadGuard<'a, T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExRwLockWriteGuard<'a, T: ?Sized + 'a>(RwLockWriteGuard<'a, T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExPoisonError<T>(PoisonError<T>);

#[verifier::external_type_specification]
pub struct ExTryLockError<T>(TryLockError<T>);

pub uninterp spec fn poisoned_value<T>(poisoned: PoisonError<T>) -> T;

pub assume_specification<T>[PoisonError::<T>::into_inner](poisoned: PoisonError<T>) -> (value: T)
    ensures value == poisoned_value(poisoned),
    opens_invariants none
    no_unwind
;

/// The native mutex retained by a live standard guard.
pub uninterp spec fn mutex_owner<'a, T: ?Sized>(guard: MutexGuard<'a, T>) -> &'a Mutex<T>;

/// The storage protected by the native mutex while the guard is live.
pub uninterp spec fn mutex_value<'a, 'b, T: ?Sized>(guard: &'b MutexGuard<'a, T>) -> &'b T;

pub assume_specification<'a, 'b, T: ?Sized>[<MutexGuard<'a, T> as DerefMut>::deref_mut](
    guard: &'b mut MutexGuard<'a, T>,
) -> (value: &'b mut T)
    ensures
        &*value == mutex_value(old(guard)),
        &*final(value) == mutex_value(final(guard)),
        mutex_owner(*final(guard)) == mutex_owner(*old(guard)),
;

pub uninterp spec fn rw_read_owner<'a, T: ?Sized>(guard: RwLockReadGuard<'a, T>) -> &'a RwLock<T>;
pub uninterp spec fn rw_write_owner<'a, T: ?Sized>(guard: RwLockWriteGuard<'a, T>) -> &'a RwLock<T>;
pub uninterp spec fn rw_read_value<'a, 'b, T: ?Sized>(guard: &'b RwLockReadGuard<'a, T>) -> &'b T;
pub uninterp spec fn rw_write_value<'a, 'b, T: ?Sized>(guard: &'b RwLockWriteGuard<'a, T>) -> &'b T;

pub assume_specification<'a, 'b, T: ?Sized>[<MutexGuard<'a, T> as Deref>::deref](
    guard: &'b MutexGuard<'a, T>,
) -> (value: &'b T)
    ensures value == mutex_value(guard),
;

pub assume_specification<'a, 'b, T: ?Sized>[<RwLockReadGuard<'a, T> as Deref>::deref](
    guard: &'b RwLockReadGuard<'a, T>,
) -> (value: &'b T)
    ensures value == rw_read_value(guard),
;

pub assume_specification<'a, 'b, T: ?Sized>[<RwLockWriteGuard<'a, T> as Deref>::deref](
    guard: &'b RwLockWriteGuard<'a, T>,
) -> (value: &'b T)
    ensures value == rw_write_value(guard),
;

pub assume_specification<'a, 'b, T: ?Sized>[<RwLockWriteGuard<'a, T> as DerefMut>::deref_mut](
    guard: &'b mut RwLockWriteGuard<'a, T>,
) -> (value: &'b mut T)
    ensures
        &*value == rw_write_value(old(guard)),
        &*final(value) == rw_write_value(final(guard)),
        rw_write_owner(*final(guard)) == rw_write_owner(*old(guard)),
;

// Both arguments borrow standard guards that are still live. A native write guard excludes reads.
#[verifier::external_body]
pub proof fn disjoint_rw_read_write<T>(
    tracked reader: &RwLockReadGuard<'_, T>,
    tracked writer: &RwLockWriteGuard<'_, T>,
)
    ensures rw_read_owner(*reader) != rw_write_owner(*writer),
{}

// The exclusive borrow excludes two arguments designating the same live guard.
#[verifier::external_body]
pub proof fn disjoint_rw_writers<T>(
    tracked writer: &mut RwLockWriteGuard<'_, T>,
    tracked other: &RwLockWriteGuard<'_, T>,
)
    ensures
        *final(writer) == *old(writer),
        rw_write_owner(*old(writer)) != rw_write_owner(*other),
{}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHotGuard(HotGuard);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExColdGuard(ColdGuard);

pub assume_specification[HotScope::enter]() -> HotGuard
    opens_invariants none
    no_unwind
;

pub assume_specification[HotScope::leave]() -> ColdGuard
    opens_invariants none
    no_unwind
;

pub assume_specification[HotScope::active]() -> bool
    opens_invariants none
    no_unwind
;

pub assume_specification[HotScope::check_lifecycle_lock]()
    opens_invariants none
    no_unwind
;

pub assume_specification<T>[LifecycleMutex::<T>::new](value: T) -> LifecycleMutex<T>
    opens_invariants none
    no_unwind
;

pub assume_specification<T>[LifecycleRwLock::<T>::new](value: T) -> LifecycleRwLock<T>
    opens_invariants none
    no_unwind
;

} // verus!
