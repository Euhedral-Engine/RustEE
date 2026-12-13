//! Reference-counted event slot metadata and free-index storage backing [`super::EventPool`].

#[cfg(not(loom))]
use euhedral_data_structures::pool::FreeIndexStack;

use crate::GpuError;
use crate::sync::{AtomicU64, Ordering};

/// Outcome of attempting to acquire a temporary reference on an [`EventSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AcquireOutcome {
    /// Reference incremented and the slot holds the requested sequence number.
    Acquired,
    /// The slot has no live references (`refs == 0`).
    NotLive,
    /// The slot holds a different sequence number; the temporary reference was released and other
    /// references remain.
    NotMatching,
    /// The slot held a different sequence number and releasing the temporary reference dropped the
    /// final reference (`1 -> 0`), so the caller must return the slot index to [`FreeSlots`].
    ReleasedLast,
}

/// Per-slot sequence owner and reference count.
///
/// While free or held exclusively by a [`super::SlotReservation`], `refs` is `0`. Publishing a
/// recorded sequence sets `seq` then stores `refs = 1` with `Release` ordering for the pool's
/// owner reference. Scanners and pin holders increment `refs` only while `refs > 0`; whichever
/// thread decrements `refs` from `1` to `0` returns the slot index to [`FreeSlots`].
#[derive(Debug)]
pub(super) struct EventSlot {
    seq: AtomicU64,
    refs: AtomicU64,
}

impl EventSlot {
    pub(super) fn new() -> Self {
        Self {
            seq: AtomicU64::new(0),
            refs: AtomicU64::new(0),
        }
    }

    /// Publishes `seq` as the slot's owner and raises the pool's owner reference (`0 -> 1`).
    ///
    /// Caller must hold exclusive ownership of the slot (`refs == 0`).
    pub(super) fn publish(&self, seq: u64) {
        self.seq.store(seq, Ordering::Relaxed);
        self.refs.store(1, Ordering::Release);
    }

    /// Increments `refs` if live (`refs > 0`) and verifies the slot still owns `expected_seq`.
    pub(super) fn try_acquire(&self, expected_seq: u64) -> AcquireOutcome {
        let mut refs = self.refs.load(Ordering::Acquire);
        loop {
            if refs == 0 {
                return AcquireOutcome::NotLive;
            }
            let Some(next) = refs.checked_add(1) else {
                panic!("event slot reference count overflow");
            };
            match self
                .refs
                .compare_exchange(refs, next, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => break,
                Err(actual) => refs = actual,
            }
        }
        // Synchronized by the AcqRel CAS on `self.refs` paired with `publish`'s Release store.
        if self.seq.load(Ordering::Relaxed) == expected_seq {
            AcquireOutcome::Acquired
        } else if self.release() {
            AcquireOutcome::ReleasedLast
        } else {
            AcquireOutcome::NotMatching
        }
    }

    /// Decrements `refs` by one, returning `true` if this release dropped the final reference
    /// (`1 -> 0`) and transferred ownership back to [`FreeSlots`].
    pub(super) fn release(&self) -> bool {
        self.refs.fetch_sub(1, Ordering::AcqRel) == 1
    }
}

#[cfg(not(loom))]
pub(super) struct FreeSlots(FreeIndexStack);

#[cfg(not(loom))]
impl FreeSlots {
    pub(super) fn new_full(capacity: u32) -> Result<Self, GpuError> {
        FreeIndexStack::new_full(capacity)
            .map(Self)
            .map_err(|err| GpuError::Invalid(err.to_string()))
    }

    #[inline]
    pub(super) fn pop(&self) -> Option<u32> {
        self.0.pop()
    }

    #[inline]
    pub(super) fn push(&self, idx: u32) -> bool {
        self.0.push(idx)
    }

    #[inline]
    pub(super) fn capacity(&self) -> usize {
        self.0.capacity() as usize
    }
}

#[cfg(loom)]
struct LoomFreeState {
    stack: Vec<u32>,
    in_use: Vec<bool>,
}

/// Linearizable free-index stack stand-in for Loom model checking of [`super::EventPool`].
#[cfg(loom)]
pub(super) struct FreeSlots {
    state: loom::sync::Mutex<LoomFreeState>,
    capacity: usize,
}

#[cfg(loom)]
impl FreeSlots {
    pub(super) fn new_full(capacity: u32) -> Result<Self, GpuError> {
        let cap = capacity as usize;
        let stack = (0..capacity).rev().collect();
        let in_use = vec![false; cap];
        Ok(Self {
            state: loom::sync::Mutex::new(LoomFreeState { stack, in_use }),
            capacity: cap,
        })
    }

    pub(super) fn pop(&self) -> Option<u32> {
        let mut state = self.state.lock().expect("loom free-slots lock");
        let idx = state.stack.pop()?;
        state.in_use[idx as usize] = true;
        Some(idx)
    }

    pub(super) fn push(&self, idx: u32) -> bool {
        let mut state = self.state.lock().expect("loom free-slots lock");
        let slot = idx as usize;
        if slot >= state.in_use.len() || !state.in_use[slot] {
            return false;
        }
        state.in_use[slot] = false;
        state.stack.push(idx);
        true
    }

    pub(super) fn capacity(&self) -> usize {
        self.capacity
    }
}
