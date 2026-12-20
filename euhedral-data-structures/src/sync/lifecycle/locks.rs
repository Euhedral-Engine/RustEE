// verus: proven
#[cfg(verus_keep_ghost)]
use super::specifications::poisoned_value;
use super::{HotScope, LifecycleMutex, LifecycleRwLock, mutex_into_inner, rwlock_into_inner};
use std::sync::{
    LockResult, MutexGuard, PoisonError, RwLockReadGuard, RwLockWriteGuard, TryLockError,
};
use vstd::prelude::*;

verus! {

spec fn recovered<T>(result: LockResult<T>) -> T {
    match result {
        Ok(value) => value,
        Err(poisoned) => poisoned_value(poisoned),
    }
}

spec fn recovered_try<T>(result: Result<T, TryLockError<T>>) -> Option<T> {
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
    /// Locks, waiting for the holder. Debug builds report a violation inside a hot scope.
    #[track_caller]
    pub fn lock(&self) -> MutexGuard<'_, T> {
        HotScope::check_lifecycle_lock();
        recover(self.0.lock())
    }

    /// Locks if the mutex is free. Debug builds report a violation inside a hot scope.
    #[track_caller]
    pub fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        HotScope::check_lifecycle_lock();
        recover_try(self.0.try_lock())
    }

    /// The value, for the mutex's exclusive owner.
    pub fn get_mut(&mut self) -> &mut T {
        recover(self.0.get_mut())
    }

    /// Takes the value out of the mutex.
    pub fn into_inner(self) -> T {
        recover(mutex_into_inner(self.0))
    }
}

impl<T> LifecycleRwLock<T> {
    /// Locks for reading, waiting for a writer. Debug builds report a violation inside a hot scope.
    #[track_caller]
    pub fn read(&self) -> RwLockReadGuard<'_, T> {
        HotScope::check_lifecycle_lock();
        recover(self.0.read())
    }

    /// Locks for writing, waiting for the holders. Debug builds report a violation inside a hot scope.
    #[track_caller]
    pub fn write(&self) -> RwLockWriteGuard<'_, T> {
        HotScope::check_lifecycle_lock();
        recover(self.0.write())
    }

    /// The value, for the lock's exclusive owner.
    pub fn get_mut(&mut self) -> &mut T {
        recover(self.0.get_mut())
    }

    /// Takes the value out of the lock.
    pub fn into_inner(self) -> T {
        recover(rwlock_into_inner(self.0))
    }
}

} // verus!
