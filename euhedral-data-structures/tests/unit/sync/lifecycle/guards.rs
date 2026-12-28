// verus: proven
#![cfg(verus_keep_ghost)]
//! The checked calls name the live guard and the precise standard lock result.

use crate::sync::lifecycle::{
    LifecycleMutex, LifecycleRwLock, LockCall, mutex_value, poisoned_value, rw_read_value,
    rw_write_value,
};
use std::sync::{LockResult, Mutex, MutexGuard, TryLockError, TryLockResult};
use vstd::prelude::*;

type Acquired<'a> = LockCall<&'a Mutex<u64>, LockResult<MutexGuard<'a, u64>>>;
type Attempt<'a> = LockCall<&'a Mutex<u64>, TryLockResult<MutexGuard<'a, u64>>>;

#[verus_verify]
fn holding_the_guard_excludes_another_try(lock: &LifecycleMutex<u64>, replacement: u64) {
    proof_decl! { let ghost call: Acquired<'_>; }
    let mut held = {
        proof_with! { => Ghost(call) }
        lock.lock()
    };
    proof! {
        assert(lock.owns_guard(&held));
        match call.outcome() {
            Ok(guard) => assert(held == guard),
            Err(poisoned) => assert(held == poisoned_value(poisoned)),
        }
    }
    *held = replacement;
    proof! { assert(*mutex_value(&held) == replacement); }
    proof_decl! { let ghost second: Attempt<'_>; }
    let busy = {
        proof_with! { Tracked(Some(&held)) => Ghost(second) }
        lock.try_lock()
    };
    proof! {
        assert(busy.is_none());
        assert(second.outcome() matches Err(TryLockError::WouldBlock));
        assert(second.access().is_none());
    }
    let read = *held;
    proof! { assert(read == replacement); }
}

#[verus_verify]
fn a_poisoned_try_recovers_the_held_value(lock: &LifecycleMutex<u64>) {
    proof_decl! { let ghost call: Attempt<'_>; }
    let result = {
        proof_with! { Tracked(None) => Ghost(call) }
        lock.try_lock()
    };
    proof! {
        match call.outcome() {
            Ok(guard) => assert(result == Some(guard)),
            Err(TryLockError::Poisoned(error)) => assert(result == Some(poisoned_value(error))),
            Err(TryLockError::WouldBlock) => assert(result.is_none()),
        }
    }
}

#[verus_verify]
fn simultaneous_readers_and_writers_use_different_locks(replacement: u64) {
    let first = LifecycleRwLock::new(0u64);
    let second = LifecycleRwLock::new(1u64);
    let third = LifecycleRwLock::new(2u64);
    let read = {
        proof_with! { => _ }
        first.read()
    };
    let mut write = {
        proof_with! { => _ }
        second.write()
    };
    let other = {
        proof_with! { => _ }
        third.write()
    };
    let seen = *read;
    *write = replacement;
    proof! {
        first.live_read_excludes_live_writer(&read, &write);
        second.live_writer_excludes_live_writer(&mut write, &other);
        assert(!first.owns_write_guard(&write));
        assert(!second.owns_write_guard(&other));
        assert(*rw_read_value(&read) == seen);
        assert(*rw_write_value(&write) == replacement);
    }
}
