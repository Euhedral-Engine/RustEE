//! What the engine knows of each handle's route, kept without a lock.
//!
//! A handle is `Joining` the port (one thread is making the system call), `Joined` to it, or
//! served by a `Ring`; a handle the engine has not seen has no state. Every winning claim receives
//! a monotonic [`ClaimToken`] stored alongside the state in a 64-bit state word; advancing or
//! clearing a `Joining` claim requires its token, so a stale guard can never alter a later claim.
//! [`HandleStates::clear`] (used by `forget`) clears settled routes (`Joined` and `Ring`) and
//! leaves an in-flight `Joining` claim for its owner to settle.
//!
//! Open addressing over levels of atomic slots: a level is a power-of-two array, probed linearly
//! for a few slots from the handle's hash, and a handle that finds its probe window full in a level
//! goes to the next, twice as large. Levels are added by a compare-and-set and never moved or
//! freed until the set drops, so a reader never meets a freed array. Each slot pairs an immutable
//! owner word (`handle + 1`, once set from `EMPTY`) with a 64-bit state word (62-bit claim
//! generation and 2-bit state; state `0` means no route). A slot goes empty, then belongs to one
//! handle value for good: it is never given to another and never goes back to empty. That makes a
//! handle's slot unique (the first slot in probe order that is empty or its own), so two threads
//! never hold two states for one handle, and a lookup stops at the first empty slot. The set holds
//! one slot per handle value ever seen: the OS reuses the values of closed handles.

use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering, fence};

use euhedral_graph::Gate;

use super::sys::Handle;
use crate::transport::{StepCompletion, StepOutcome, StepResultCell};

const EMPTY: usize = 0;
const STATE_BITS: u32 = 2;
const STATE_MASK: u64 = (1 << STATE_BITS) - 1;
const GEN_STEP: u64 = 1 << STATE_BITS;
/// The slots a handle looks at in one level.
const PROBE: usize = 8;
const FIRST_LEVEL: usize = 64;
const LEVELS: usize = 40;

/// What a handle's route is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub(super) enum RouteState {
    /// One thread is joining the handle to the port: it is the port's, or refused, when it ends.
    Joining = 1,
    /// The handle is on the engine's port.
    Joined = 2,
    /// A ring serves the handle: it is never joined to the port.
    Ring = 3,
}

impl RouteState {
    fn from_bits(bits: u64) -> Option<Self> {
        match bits {
            1 => Some(Self::Joining),
            2 => Some(Self::Joined),
            3 => Some(Self::Ring),
            _ => None,
        }
    }
}

/// Identifies a single winning claim of a handle's route. Advancing or clearing with this token
/// succeeds only while that exact claim is still active.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ClaimToken(u64);

/// What a claim of a handle's route found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Claim {
    /// The handle had no state: it has the one asked for now, and the caller owns that claim
    /// identified by the token.
    Won(ClaimToken),
    /// The handle already had this state.
    Held(RouteState),
    /// The set is out of room or the handle value does not fit.
    Full,
}

pub(super) struct HandleStates {
    levels: [AtomicPtr<Level>; LEVELS],
}

struct JoinWaiter {
    next: *mut JoinWaiter,
    slot: Arc<StepResultCell>,
    gate: Gate,
}

struct Slot {
    /// `EMPTY` until claimed once for a handle value (`handle + 1`), then immutable.
    owner: AtomicUsize,
    /// Upper 62 bits: monotonic claim generation; low 2 bits: [`RouteState`] (`0` = none).
    state: AtomicU64,
    /// Lock-free Treiber stack of `HandleJoinWait` gates parked while `state == Joining`.
    waiters: AtomicPtr<JoinWaiter>,
}

impl Drop for Slot {
    fn drop(&mut self) {
        let mut head = *self.waiters.get_mut();
        while !head.is_null() {
            // SAFETY: exclusive `&mut self` in drop; every node came from `Box::into_raw`.
            let node = unsafe { Box::from_raw(head) };
            head = node.next;
        }
    }
}

fn wake_waiters(slot: &Slot) {
    // Take-all swap gives the sole winner exclusive ownership of the entire chain (no single-pop,
    // no ABA).
    let mut head = slot.waiters.swap(ptr::null_mut(), Ordering::AcqRel);
    while !head.is_null() {
        // SAFETY: every node was allocated via `Box::into_raw` in `park_join_waiter`, and
        // `swap(null)` transferred exclusive ownership of the list to this thread.
        let node = unsafe { Box::from_raw(head) };
        head = node.next;
        node.slot.write(StepCompletion {
            buf: None,
            result: Ok(StepOutcome::Unit),
        });
        node.gate.release();
    }
}

struct Level {
    slots: Box<[Slot]>,
}

impl Default for HandleStates {
    fn default() -> Self {
        Self {
            levels: std::array::from_fn(|_| AtomicPtr::new(ptr::null_mut())),
        }
    }
}

/// The handle as a non-zero owner word; `None` for `usize::MAX` (`INVALID_HANDLE_VALUE`).
fn owner(handle: Handle) -> Option<usize> {
    handle.checked_add(1)
}

fn start(handle: Handle) -> usize {
    (((handle as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> 32) as usize
}

impl HandleStates {
    fn level(&self, index: usize) -> Option<&Level> {
        // SAFETY: a level is set once from a live box and freed only when the set drops.
        unsafe { self.levels[index].load(Ordering::Acquire).as_ref() }
    }

    fn level_or_new(&self, index: usize) -> &Level {
        if let Some(level) = self.level(index) {
            return level;
        }
        let size = FIRST_LEVEL << index;
        let fresh = Box::into_raw(Box::new(Level {
            slots: (0..size)
                .map(|_| Slot {
                    owner: AtomicUsize::new(EMPTY),
                    state: AtomicU64::new(0),
                    waiters: AtomicPtr::new(ptr::null_mut()),
                })
                .collect(),
        }));
        match self.levels[index].compare_exchange(
            ptr::null_mut(),
            fresh,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            // SAFETY: just set, and never freed before the set drops.
            Ok(_) => unsafe { &*fresh },
            Err(set) => {
                // SAFETY: `fresh` was never shared; `set` is a live level.
                unsafe {
                    drop(Box::from_raw(fresh));
                    &*set
                }
            }
        }
    }

    /// The handle's slot: the first in probe order that is its own. With `create`, an empty slot
    /// met first becomes its own; without, it ends the search.
    fn slot(&self, handle: Handle, create: bool) -> Option<&Slot> {
        let owner = owner(handle)?;
        for index in 0..LEVELS {
            let level = if create {
                self.level_or_new(index)
            } else {
                self.level(index)?
            };
            let mask = level.slots.len() - 1;
            for step in 0..PROBE {
                let slot = &level.slots[(start(handle) + step) & mask];
                let mut word = slot.owner.load(Ordering::Acquire);
                loop {
                    if word == EMPTY {
                        if !create {
                            return None;
                        }
                        match slot.owner.compare_exchange(
                            EMPTY,
                            owner,
                            Ordering::AcqRel,
                            Ordering::Acquire,
                        ) {
                            Ok(_) => return Some(slot),
                            Err(now) => {
                                word = now;
                                continue;
                            }
                        }
                    }
                    if word == owner {
                        return Some(slot);
                    }
                    break;
                }
            }
        }
        None
    }

    /// The handle's state, if it has one.
    pub(super) fn get(&self, handle: Handle) -> Option<RouteState> {
        let slot = self.slot(handle, false)?;
        RouteState::from_bits(slot.state.load(Ordering::Acquire) & STATE_MASK)
    }

    /// Gives the handle `state` if it has none. Of racing claims exactly one is `Won` with a fresh
    /// token; the others are `Held` with the winner's state, whatever the state asked for.
    pub(super) fn claim(&self, handle: Handle, state: RouteState) -> Claim {
        let Some(slot) = self.slot(handle, true) else {
            return Claim::Full;
        };
        let mut word = slot.state.load(Ordering::Acquire);
        loop {
            if let Some(held) = RouteState::from_bits(word & STATE_MASK) {
                return Claim::Held(held);
            }
            let next_gen = (word & !STATE_MASK).wrapping_add(GEN_STEP);
            match slot.state.compare_exchange(
                word,
                next_gen | state as u64,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Claim::Won(ClaimToken(next_gen)),
                Err(now) => word = now,
            }
        }
    }

    /// Moves the claim identified by `token` from `from` to `to`; `false` if the slot no longer
    /// holds that exact `(token, from)` claim. Wakes any waiters parked while `from == Joining`.
    pub(super) fn advance(
        &self,
        handle: Handle,
        token: ClaimToken,
        from: RouteState,
        to: RouteState,
    ) -> bool {
        debug_assert_eq!(token.0 & STATE_MASK, 0);
        let Some(slot) = self.slot(handle, false) else {
            return false;
        };
        let ok = slot
            .state
            .compare_exchange(
                token.0 | from as u64,
                token.0 | to as u64,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok();
        if ok && from == RouteState::Joining {
            fence(Ordering::SeqCst);
            wake_waiters(slot);
        }
        ok
    }

    /// Clears the claim identified by `token` if it is still in `from`; `false` otherwise.
    /// Wakes any waiters parked while `from == Joining`.
    pub(super) fn clear_token(&self, handle: Handle, token: ClaimToken, from: RouteState) -> bool {
        debug_assert_eq!(token.0 & STATE_MASK, 0);
        let Some(slot) = self.slot(handle, false) else {
            return false;
        };
        let ok = slot
            .state
            .compare_exchange(
                token.0 | from as u64,
                token.0,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok();
        if ok && from == RouteState::Joining {
            fence(Ordering::SeqCst);
            wake_waiters(slot);
        }
        ok
    }

    /// Takes the state off the handle if it is in `from`; `false` if it was not.
    /// Wakes any waiters parked while `from == Joining`.
    pub(super) fn clear_if(&self, handle: Handle, from: RouteState) -> bool {
        let Some(slot) = self.slot(handle, false) else {
            return false;
        };
        let mut word = slot.state.load(Ordering::Acquire);
        loop {
            if RouteState::from_bits(word & STATE_MASK) != Some(from) {
                return false;
            }
            match slot.state.compare_exchange(
                word,
                word & !STATE_MASK,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if from == RouteState::Joining {
                        fence(Ordering::SeqCst);
                        wake_waiters(slot);
                    }
                    return true;
                }
                Err(now) => word = now,
            }
        }
    }

    /// Parks `(result_slot, gate)` while `handle` is in [`RouteState::Joining`], waking it as soon
    /// as the join settles. Releases immediately without allocation if `handle` is not `Joining`.
    pub(super) fn park_join_waiter(
        &self,
        handle: Handle,
        result_slot: Arc<StepResultCell>,
        gate: Gate,
    ) {
        let Some(slot) = self.slot(handle, false) else {
            result_slot.write(StepCompletion {
                buf: None,
                result: Ok(StepOutcome::Unit),
            });
            gate.release();
            return;
        };
        let word = slot.state.load(Ordering::Acquire);
        if RouteState::from_bits(word & STATE_MASK) != Some(RouteState::Joining) {
            result_slot.write(StepCompletion {
                buf: None,
                result: Ok(StepOutcome::Unit),
            });
            gate.release();
            return;
        }
        let node = Box::into_raw(Box::new(JoinWaiter {
            next: ptr::null_mut(),
            slot: result_slot,
            gate,
        }));
        let mut head = slot.waiters.load(Ordering::Acquire);
        loop {
            // SAFETY: `node` is exclusively owned until CAS publishes it to `slot.waiters`.
            unsafe { (*node).next = head };
            match slot.waiters.compare_exchange_weak(
                head,
                node,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(now) => head = now,
            }
        }
        fence(Ordering::SeqCst);
        if slot.state.load(Ordering::SeqCst) != word {
            wake_waiters(slot);
        }
    }

    /// Takes any settled route (`Joined` or `Ring`) off the handle. An in-flight `Joining` claim
    /// belongs to its claimer and is left for it to settle.
    pub(super) fn clear(&self, handle: Handle) {
        let Some(slot) = self.slot(handle, false) else {
            return;
        };
        let mut word = slot.state.load(Ordering::Acquire);
        loop {
            match RouteState::from_bits(word & STATE_MASK) {
                None | Some(RouteState::Joining) => return,
                Some(RouteState::Joined | RouteState::Ring) => {}
            }
            match slot.state.compare_exchange(
                word,
                word & !STATE_MASK,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return,
                Err(now) => word = now,
            }
        }
    }
}

impl Drop for HandleStates {
    fn drop(&mut self) {
        for level in &mut self.levels {
            let level = *level.get_mut();
            if !level.is_null() {
                // SAFETY: set from a box, once, and not shared any more.
                drop(unsafe { Box::from_raw(level) });
            }
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/win/handles.rs"]
mod tests;
