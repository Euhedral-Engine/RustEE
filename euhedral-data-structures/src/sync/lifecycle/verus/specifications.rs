// verus: trusted
//! The standard library owns lock acquisition and exclusion. The poison error owns its returned value.

#![allow(
    clippy::disallowed_types,
    reason = "LIFECYCLE(C16): specifications of the standard lifecycle lock primitives"
)]

use super::{HotScope, mutex_into_inner, rwlock_into_inner};
use std::ops::DerefMut;
use std::sync::{
    LockResult, Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard,
    TryLockError, TryLockResult,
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

pub assume_specification<'a, 'b, T: ?Sized>[<MutexGuard<'a, T> as DerefMut>::deref_mut](
    guard: &'b mut MutexGuard<'a, T>,
) -> &'b mut T;

pub assume_specification<T: ?Sized>[Mutex::<T>::lock](mutex: &Mutex<T>) -> LockResult<MutexGuard<'_, T>>;
pub assume_specification<T: ?Sized>[Mutex::<T>::try_lock](mutex: &Mutex<T>) -> TryLockResult<MutexGuard<'_, T>>;
pub assume_specification<T: ?Sized>[Mutex::<T>::get_mut](mutex: &mut Mutex<T>) -> LockResult<&mut T>;
pub assume_specification<T>[mutex_into_inner::<T>](mutex: Mutex<T>) -> LockResult<T>;

pub assume_specification<T: ?Sized>[RwLock::<T>::read](lock: &RwLock<T>) -> LockResult<RwLockReadGuard<'_, T>>;
pub assume_specification<T: ?Sized>[RwLock::<T>::write](lock: &RwLock<T>) -> LockResult<RwLockWriteGuard<'_, T>>;
pub assume_specification<T: ?Sized>[RwLock::<T>::get_mut](lock: &mut RwLock<T>) -> LockResult<&mut T>;
pub assume_specification<T>[rwlock_into_inner::<T>](lock: RwLock<T>) -> LockResult<T>;

pub assume_specification[HotScope::check_lifecycle_lock]()
    opens_invariants none
    no_unwind
;

} // verus!
