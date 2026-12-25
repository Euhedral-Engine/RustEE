// verus: proven
#[cfg(verus_keep_ghost)]
use super::GrantedAccess;
use super::LockCall;
#[cfg(verus_keep_ghost)]
use super::specifications::{disjoint_rw_read_write, disjoint_rw_writers, poisoned_value};
use super::{HotScope, LifecycleMutex, LifecycleRwLock, mutex_into_inner, rwlock_into_inner};
use super::{lock_mutex, mutex_get_mut, read_rwlock, rwlock_get_mut, try_lock_mutex, write_rwlock};
use std::sync::{
    LockResult, MutexGuard, PoisonError, RwLockReadGuard, RwLockWriteGuard, TryLockError,
};
use vstd::prelude::*;

verus! {

pub closed spec fn recovered<T>(result: LockResult<T>) -> T {
    match result {
        Ok(value) => value,
        Err(poisoned) => poisoned_value(poisoned),
    }
}

pub closed spec fn recovered_try<T>(result: Result<T, TryLockError<T>>) -> Option<T> {
    match result {
        Ok(guard) => Some(guard),
        Err(TryLockError::Poisoned(poisoned)) => Some(poisoned_value(poisoned)),
        Err(TryLockError::WouldBlock) => None,
    }
}

fn recover<T>(result: LockResult<T>) -> (value: T)
    ensures value == recovered(result),
{
    result.unwrap_or_else(|poisoned: PoisonError<T>| -> (value: T)
        ensures value == poisoned_value(poisoned),
    {
        poisoned.into_inner()
    })
}

fn recover_try<T>(result: Result<T, TryLockError<T>>) -> (value: Option<T>)
    ensures value == recovered_try(result),
{
    result.map(|guard: T| -> (value: Option<T>)
        ensures value == Some(guard),
    {
        Some(guard)
    }).unwrap_or_else(|error: TryLockError<T>| -> (value: Option<T>)
        ensures
            match error {
                TryLockError::Poisoned(poisoned) => value == Some(poisoned_value(poisoned)),
                TryLockError::WouldBlock => value == None,
            },
    {
        match error {
            TryLockError::Poisoned(poisoned) => Some(poisoned.into_inner()),
            _blocked @ TryLockError::WouldBlock => None,
        }
    })
}


impl<T> LifecycleMutex<T> {
    #[track_caller]
    #[allow(clippy::type_complexity, reason = "the raw acquisition receipt is retained beside the recovered guard")]
    pub(in crate::sync) fn lock_observed<'a>(&'a self) -> (out: (
        MutexGuard<'a, T>,
        Ghost<LockCall<&'a std::sync::Mutex<T>, LockResult<MutexGuard<'a, T>>>>,
    ))
        ensures
            out.1@.lock() == self.primitive(),
            out.0 == recovered(out.1@.outcome()),
            self.owns_guard(&out.0),
            out.1@.access() == Some(GrantedAccess::Exclusive),
    {
        HotScope::check_lifecycle_lock();
        let (result, receipt) = lock_mutex(&self.0);
        (recover(result), receipt)
    }
}

impl<T> LifecycleRwLock<T> {
    /// A live exclusive guard and a live shared guard designate different locks.
    pub proof fn live_read_excludes_live_writer(
        self: &Self,
        tracked reader: &RwLockReadGuard<'_, T>,
        tracked writer: &RwLockWriteGuard<'_, T>,
    )
        ensures !(self.owns_read_guard(reader) && self.owns_write_guard(writer)),
    {
        disjoint_rw_read_write(reader, writer);
    }

    /// Two distinct live exclusive guards designate different locks.
    pub proof fn live_writer_excludes_live_writer(
        self: &Self,
        tracked writer: &mut RwLockWriteGuard<'_, T>,
        tracked other: &RwLockWriteGuard<'_, T>,
    )
        ensures
            *final(writer) == *old(writer),
            !(self.owns_write_guard(old(writer)) && self.owns_write_guard(other)),
    {
        disjoint_rw_writers(writer, other);
    }

}

impl<T: Default> Default for LifecycleMutex<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: Default> Default for LifecycleRwLock<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

} // verus!

#[verus_verify]
impl<T> LifecycleMutex<T> {
    /// Locks, waiting for the holder. Debug builds report a violation inside a hot scope.
    #[track_caller]
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<&'a std::sync::Mutex<T>, LockResult<MutexGuard<'a, T>>>>
        ensures receipt@.lock() == self.primitive(), returned == recovered(receipt@.outcome()),
            self.owns_guard(&returned),
            receipt@.access() == Some(GrantedAccess::Exclusive),
    )]
    pub fn lock<'a>(&'a self) -> MutexGuard<'a, T> {
        let (returned, _receipt) = self.lock_observed();
        proof_with! { |= _receipt }
        returned
    }

    /// Locks if the mutex is free. Debug builds report a violation inside a hot scope.
    #[track_caller]
    #[verus_spec(returned =>
        with Tracked(held): Tracked<Option<&MutexGuard<'a, T>>>
            -> receipt: Ghost<LockCall<&'a std::sync::Mutex<T>, Result<MutexGuard<'a, T>, TryLockError<MutexGuard<'a, T>>>>>
        requires held.is_some() ==> self.owns_guard(held.unwrap()),
        ensures receipt@.lock() == self.primitive(), returned == recovered_try(receipt@.outcome()),
            held.is_some() ==> returned.is_none(),
            returned.is_some() ==> self.owns_guard(&returned.unwrap()),
            if returned.is_some() {
                receipt@.access() == Some(GrantedAccess::Exclusive)
            } else {
                receipt@.access().is_none()
            },
    )]
    pub fn try_lock<'a>(&'a self) -> Option<MutexGuard<'a, T>> {
        HotScope::check_lifecycle_lock();
        let (result, _receipt) = verus_exec_expr! { try_lock_mutex(&self.0, Tracked(held)) };
        let returned = recover_try(result);
        proof_with! { |= _receipt }
        returned
    }

    /// The value, for the lock's exclusive owner.
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<std::sync::Mutex<T>, LockResult<&'a mut T>>>
        ensures receipt@.lock() == *old(self).primitive(), *returned == *recovered(receipt@.outcome()),
            *final(returned) == *final(recovered(receipt@.outcome())),
            receipt@.access() == Some(GrantedAccess::Owner),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the Verus receipt names the returned reference lifetime"
    )]
    pub fn get_mut<'a>(&'a mut self) -> &'a mut T {
        let (result, _receipt) = mutex_get_mut(&mut self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }

    /// Takes the value out of the lock.
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<std::sync::Mutex<T>, LockResult<T>>>
        ensures receipt@.lock() == *self.primitive(), returned == recovered(receipt@.outcome()),
            receipt@.access() == Some(GrantedAccess::Owner),
    )]
    pub fn into_inner(self) -> T {
        let (result, _receipt) = mutex_into_inner(self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }
}

#[verus_verify]
impl<T> LifecycleRwLock<T> {
    /// Locks for reading, waiting for a writer. Debug builds report a violation inside a hot scope.
    #[track_caller]
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<&'a std::sync::RwLock<T>, LockResult<RwLockReadGuard<'a, T>>>>
        ensures receipt@.lock() == self.primitive(), returned == recovered(receipt@.outcome()),
            receipt@.access() == Some(GrantedAccess::Shared),
            self.owns_read_guard(&returned),
    )]
    pub fn read<'a>(&'a self) -> RwLockReadGuard<'a, T> {
        HotScope::check_lifecycle_lock();
        let (result, _receipt) = read_rwlock(&self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }

    /// Locks for writing, waiting for the holders. Debug builds report a violation inside a hot scope.
    #[track_caller]
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<&'a std::sync::RwLock<T>, LockResult<RwLockWriteGuard<'a, T>>>>
        ensures receipt@.lock() == self.primitive(), returned == recovered(receipt@.outcome()),
            receipt@.access() == Some(GrantedAccess::Exclusive),
            self.owns_write_guard(&returned),
    )]
    pub fn write<'a>(&'a self) -> RwLockWriteGuard<'a, T> {
        HotScope::check_lifecycle_lock();
        let (result, _receipt) = write_rwlock(&self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }

    /// The value, for the lock's exclusive owner.
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<std::sync::RwLock<T>, LockResult<&'a mut T>>>
        ensures receipt@.lock() == *old(self).primitive(), *returned == *recovered(receipt@.outcome()),
            *final(returned) == *final(recovered(receipt@.outcome())),
            receipt@.access() == Some(GrantedAccess::Owner),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the Verus receipt names the returned reference lifetime"
    )]
    pub fn get_mut<'a>(&'a mut self) -> &'a mut T {
        let (result, _receipt) = rwlock_get_mut(&mut self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }

    /// Takes the value out of the lock.
    #[verus_spec(returned =>
        with -> receipt: Ghost<LockCall<std::sync::RwLock<T>, LockResult<T>>>
        ensures receipt@.lock() == *self.primitive(), returned == recovered(receipt@.outcome()),
            receipt@.access() == Some(GrantedAccess::Owner),
    )]
    pub fn into_inner(self) -> T {
        let (result, _receipt) = rwlock_into_inner(self.0);
        let returned = recover(result);
        proof_with! { |= _receipt }
        returned
    }
}
