// verus: proven

#[cfg(verus_keep_ghost)]
#[path = "verus/permissions.rs"]
mod permissions;
#[cfg(verus_keep_ghost)]
use permissions::{Counters, SlotAccess};

#[cfg(verus_keep_ghost)]
use super::local_cell::{_VERUS_VERIFIED_create, _VERUS_VERIFIED_read, _VERUS_VERIFIED_write};
use super::local_cell::{create, read, write};
use std::cell::Cell;
use vstd::prelude::*;

thread_local! {
    static SLOT: Slot = const { Slot::new() };
}

#[verus_verify]
struct Slot {
    active: Cell<bool>,
    context: FlowContext,
}

/// Per-thread bookkeeping of how much of a worker's demand its upstreams have satisfied.
///
/// A worker [initializes](Self::initialize) the context on its own thread, and code deep in the
/// call stack reaches it through [`with`](Self::with) without it being passed down. The counters are
/// `Cell`s, so nested calls on the same thread can all update the one context.
#[verus_verify]
#[derive(Debug, Default)]
pub struct FlowContext {
    satisfied_request: Cell<u64>,
    original_request: Cell<u64>,
    satisfied_pull: Cell<u64>,
    original_pull: Cell<u64>,
}

#[verus_verify]
impl Slot {
    #[verus_spec(slot =>
        with -> access: Tracked<SlotAccess>
        ensures access@.belongs_to(&slot), !access@.active.value(),
            access@.counters.values() == (0, 0, 0, 0),
    )]
    const fn new() -> Self {
        proof_decl! { let tracked flag; let tracked counters; }
        let active = {
            proof_with! { => Tracked(flag) }
            create(false)
        };
        let context = {
            proof_with! { => Tracked(counters) }
            FlowContext::new()
        };
        proof_with! { |= Tracked(SlotAccess { active: flag, counters }) }
        Self { active, context }
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(access): Tracked<&SlotAccess>
        requires access.belongs_to(self),
        ensures out == if access.active.value() { Some(&self.context) } else { None },
    )]
    fn current(&self) -> Option<&FlowContext> {
        let active = {
            proof_with! { Tracked(&access.active) }
            read(&self.active)
        };
        if active { Some(&self.context) } else { None }
    }

    #[inline]
    #[verus_spec(
        with Tracked(access): Tracked<&mut SlotAccess>
        requires old(access).belongs_to(self),
        ensures final(access).belongs_to(self), final(access).active.value(),
            final(access).counters.values() == if old(access).active.value() {
                old(access).counters.values()
            } else {
                (0, 0, 0, 0)
            },
    )]
    fn initialize(&self) {
        let active = {
            proof_with! { Tracked(&access.active) }
            read(&self.active)
        };
        if active {
            return;
        }
        // An outer callback can still write through a reference it obtained before clear.
        proof_with! { Tracked(&mut access.counters) }
        self.context.clear_counters();
        proof_with! { Tracked(&mut access.active) }
        write(&self.active, true);
    }

    #[inline]
    #[verus_spec(
        with Tracked(access): Tracked<&mut SlotAccess>
        requires old(access).belongs_to(self),
        ensures final(access).belongs_to(self), !final(access).active.value(),
            final(access).counters.values() == (0, 0, 0, 0),
    )]
    fn clear(&self) {
        proof_with! { Tracked(&mut access.active) }
        write(&self.active, false);
        proof_with! { Tracked(&mut access.counters) }
        self.context.clear_counters();
    }
}

impl FlowContext {
    /// Runs `f` with this thread's context, or with `None` if the thread has not initialized one.
    #[inline]
    pub fn with<R>(f: impl FnOnce(Option<&FlowContext>) -> R) -> R {
        SLOT.with(|slot| f(slot.current()))
    }

    /// Gives this thread a context, keeping the counters of one it already has.
    #[inline]
    pub fn initialize() {
        SLOT.with(Slot::initialize);
    }

    /// Removes this thread's context; a later [`initialize`](Self::initialize) starts from zero.
    #[inline]
    pub fn clear() {
        SLOT.with(Slot::clear);
    }
}

#[verus_verify]
impl FlowContext {
    #[verus_spec(context =>
        with -> counters: Tracked<Counters>
        ensures counters@.belongs_to(&context), counters@.values() == (0, 0, 0, 0),
    )]
    const fn new() -> Self {
        proof_decl! { let tracked satisfied_request_permission; }
        let satisfied_request = {
            proof_with! { => Tracked(satisfied_request_permission) }
            create(0)
        };
        proof_decl! { let tracked original_request_permission; }
        let original_request = {
            proof_with! { => Tracked(original_request_permission) }
            create(0)
        };
        proof_decl! { let tracked satisfied_pull_permission; }
        let satisfied_pull = {
            proof_with! { => Tracked(satisfied_pull_permission) }
            create(0)
        };
        proof_decl! { let tracked original_pull_permission; }
        let original_pull = {
            proof_with! { => Tracked(original_pull_permission) }
            create(0)
        };
        proof_with! { |= Tracked(Counters {
            satisfied_request: satisfied_request_permission,
            original_request: original_request_permission,
            satisfied_pull: satisfied_pull_permission,
            original_pull: original_pull_permission,
        }) }
        Self {
            satisfied_request,
            original_request,
            satisfied_pull,
            original_pull,
        }
    }

    #[inline]
    #[verus_spec(
        with Tracked(counters): Tracked<&mut Counters>
        requires old(counters).belongs_to(self),
        ensures final(counters).belongs_to(self), final(counters).values() == (0, 0, 0, 0),
    )]
    pub fn clear_counters(&self) {
        proof_with! { Tracked(&mut counters.satisfied_request) }
        write(&self.satisfied_request, 0);
        proof_with! { Tracked(&mut counters.original_request) }
        write(&self.original_request, 0);
        proof_with! { Tracked(&mut counters.satisfied_pull) }
        write(&self.satisfied_pull, 0);
        proof_with! { Tracked(&mut counters.original_pull) }
        write(&self.original_pull, 0);
    }

    /// Frames delivered against the current request.
    #[inline]
    #[verus_spec(value =>
        with Tracked(counters): Tracked<&Counters>
        requires counters.belongs_to(self),
        ensures value == counters.values().0,
    )]
    pub fn satisfied_request(&self) -> u64 {
        proof_with! { Tracked(&counters.satisfied_request) }
        read(&self.satisfied_request)
    }

    #[inline]
    #[verus_spec(
        with Tracked(counters): Tracked<&mut Counters>
        requires old(counters).belongs_to(self),
        ensures
            final(counters).belongs_to(self),
            final(counters).values().0 == if old(counters).values().0 + frames > u64::MAX { u64::MAX }
                else { (old(counters).values().0 + frames) as u64 },
            final(counters).values().1 == old(counters).values().1,
            final(counters).values().2 == old(counters).values().2,
            final(counters).values().3 == old(counters).values().3,
    )]
    pub fn add_satisfied_request(&self, frames: u64) {
        let total = {
            proof_with! { Tracked(&*counters) }
            self.satisfied_request()
        };
        proof_with! { Tracked(&mut counters.satisfied_request) }
        write(&self.satisfied_request, total.saturating_add(frames));
    }

    /// The demand the current request asked for.
    #[inline]
    #[verus_spec(value =>
        with Tracked(counters): Tracked<&Counters>
        requires counters.belongs_to(self),
        ensures value == counters.values().1,
    )]
    pub fn original_request(&self) -> u64 {
        proof_with! { Tracked(&counters.original_request) }
        read(&self.original_request)
    }

    #[inline]
    #[verus_spec(
        with Tracked(counters): Tracked<&mut Counters>
        requires old(counters).belongs_to(self),
        ensures
            final(counters).belongs_to(self),
            final(counters).values().0 == old(counters).values().0,
            final(counters).values().1 == demand,
            final(counters).values().2 == old(counters).values().2,
            final(counters).values().3 == old(counters).values().3,
    )]
    pub fn set_original_request(&self, demand: u64) {
        proof_with! { Tracked(&mut counters.original_request) }
        write(&self.original_request, demand);
    }

    /// Frames handed over by the current pull.
    #[inline]
    #[verus_spec(value =>
        with Tracked(counters): Tracked<&Counters>
        requires counters.belongs_to(self),
        ensures value == counters.values().2,
    )]
    pub fn satisfied_pull(&self) -> u64 {
        proof_with! { Tracked(&counters.satisfied_pull) }
        read(&self.satisfied_pull)
    }

    #[inline]
    #[verus_spec(
        with Tracked(counters): Tracked<&mut Counters>
        requires old(counters).belongs_to(self),
        ensures
            final(counters).belongs_to(self),
            final(counters).values().0 == old(counters).values().0,
            final(counters).values().1 == old(counters).values().1,
            final(counters).values().2 == if old(counters).values().2 + frames > u64::MAX { u64::MAX }
                else { (old(counters).values().2 + frames) as u64 },
            final(counters).values().3 == old(counters).values().3,
    )]
    pub fn add_satisfied_pull(&self, frames: u64) {
        let total = {
            proof_with! { Tracked(&*counters) }
            self.satisfied_pull()
        };
        proof_with! { Tracked(&mut counters.satisfied_pull) }
        write(&self.satisfied_pull, total.saturating_add(frames));
    }

    /// The demand the current pull asked for.
    #[inline]
    #[verus_spec(value =>
        with Tracked(counters): Tracked<&Counters>
        requires counters.belongs_to(self),
        ensures value == counters.values().3,
    )]
    pub fn original_pull(&self) -> u64 {
        proof_with! { Tracked(&counters.original_pull) }
        read(&self.original_pull)
    }

    #[inline]
    #[verus_spec(
        with Tracked(counters): Tracked<&mut Counters>
        requires old(counters).belongs_to(self),
        ensures
            final(counters).belongs_to(self),
            final(counters).values().0 == old(counters).values().0,
            final(counters).values().1 == old(counters).values().1,
            final(counters).values().2 == old(counters).values().2,
            final(counters).values().3 == demand,
    )]
    pub fn set_original_pull(&self, demand: u64) {
        proof_with! { Tracked(&mut counters.original_pull) }
        write(&self.original_pull, demand);
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/utils/flow_context/mod.rs"]
mod tests;
