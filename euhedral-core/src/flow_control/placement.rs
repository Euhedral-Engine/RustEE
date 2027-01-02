// verus: proven
//! A placement policy on a vertex: one callback that runs on every frame before the vertex routes it.
//!
//! The policy sees the frame and the CPUs the lattice routes with now, and says where the frame goes by setting its
//! origin and routing policy, returning `true` when it did (placed the frame). The routing that follows honours the
//! origin and routing policy. It is one callback, not a registry. A placement always has one: until the owner sets its
//! own, it is a policy that places nothing and returns `false`.
//!
//! The policy runs on the frame path, from every thread that routes at once. It must be re-entrant, take no lock,
//! not allocate and not block; whatever it reads is the caller's to make safe to read from many threads.
//!
//! **A placement with no policy of its own costs a plain load.** The vertex keeps a plain `custom` flag next to its
//! placement, written together with the policy. While it is false, a push and a pull skip everything placement-related:
//! no policy call, no read of the view, no wrapper around a pull's consumer.
//!
//! **The policy is a plain field.** It is set only while nothing routes and nothing pulls (the owner sets it before
//! the vertex has any source, see [`set_policy`](Placement::set_policy)) and is only read after that, so a frame reads
//! it with no atomic and no view. What makes the write visible to the threads that read it is whatever hands them the
//! vertex's sources afterwards (the owner's start, which synchronises with every later ingest).
//!
//! **The CPU set changes at run time**, so it is a cell of the lattice's registry, read from the thread's view with no
//! lock. A worker (a full reader) reads it with no read-modify-write on anything shared: a pull holds one read of the
//! view for all the frames it places ([`within`](Placement::within)), and a push reads the view it is already in. A
//! light reader (a producer thread that is not registered) upgrades one weak reference to read it, so a push costs it one
//! reference-count pair and a pull costs it one for the whole pull.

#[cfg(not(verus_keep_ghost))]
use super::registry::UpstreamRegistry;
#[cfg(not(verus_keep_ghost))]
use super::views::{Cell, View};
#[cfg(not(verus_keep_ghost))]
use crate::frames::FrameBox;
#[cfg(not(verus_keep_ghost))]
use euhedral_hardware_utils::util::CpuSet;
use std::cell::UnsafeCell;
use vstd::prelude::*;

#[path = "verus/placement_cell.rs"]
mod cell_access;
#[cfg(verus_keep_ghost)]
pub use cell_access::Access;
use cell_access::{exclusive, shared};
#[cfg(not(verus_keep_ghost))]
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use std::sync::LazyLock;

/// What a placement policy is: it may change the frame's origin and routing policy, given the CPUs the lattice routes
/// with, and returns whether it placed the frame. Called concurrently from many threads: `Fn`, never `FnMut`.
#[cfg(not(verus_keep_ghost))]
pub type PlacementPolicy = dyn Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static;

#[cfg(not(verus_keep_ghost))]
static NO_CPUS: LazyLock<CpuSet> = LazyLock::new(CpuSet::new);

/// The policy a placement has until its owner sets one: places nothing.
#[cfg(not(verus_keep_ghost))]
fn no_placement(_frame: &mut FrameBox, _cpus: &CpuSet) -> bool {
    false
}

verus! {

/// A plain value that can be replaced under exclusive access and read after publication.
pub struct SetBeforeStart<T>(UnsafeCell<T>);

impl<T> SetBeforeStart<T> {
    pub closed spec fn readable(&self, access: &Access<T>) -> bool {
        access.matches(&self.0)
    }
}

} // verus!

// SAFETY: the value is written only through `set`, whose contract requires exclusive access during replacement and
// synchronization with every later reader; reads are shared references to a `Sync` value.
#[cfg(not(verus_keep_ghost))]
unsafe impl<T: Send + Sync> Sync for SetBeforeStart<T> {}

#[verus_verify]
impl<T> SetBeforeStart<T> {
    /// A cell holding `value`.
    #[verus_spec(cell =>
        with -> access: Tracked<Access<T>>
        ensures cell.readable(&access@), access@.value() == value,
    )]
    pub const fn new(value: T) -> Self {
        proof_decl! { let tracked access; }
        let cell = {
            proof_with! { => Tracked(access) }
            cell_access::new_cell(value)
        };
        proof_with! { |= Tracked(access) }
        Self(cell)
    }

    /// The value.
    #[inline]
    #[verus_spec(value =>
        with Tracked(access): Tracked<&'a Access<T>>
        requires self.readable(access),
        ensures *value == access.value(),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof permission uses the borrow lifetime"
    )]
    pub fn get<'a>(&'a self) -> &'a T {
        // SAFETY: writers exclude readers during replacement and synchronize with later readers.
        unsafe {
            verus_exec_expr! { shared(&self.0, Tracked(access)) }
        }
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(access): Tracked<&'policy Access<T>>
            -> arguments: Ghost<(&'policy T, Option<&'cpu C>, &'cpu C)>
        requires
            self.readable(access),
            select.requires(()),
            fallback.requires(()),
            forall|policy: &T, cpus: &'cpu C| *policy == access.value()
                ==> run.requires((policy, cpus)),
        ensures
            *arguments@.0 == access.value(),
            select.ensures((), arguments@.1),
            arguments@.1.is_some() ==> arguments@.2 == arguments@.1.unwrap(),
            arguments@.1.is_none() ==> fallback.ensures((), arguments@.2),
            run.ensures((arguments@.0, arguments@.2), result),
    )]
    fn with_selection<'policy, 'cpu, C: 'cpu, R>(
        &'policy self,
        select: impl FnOnce() -> Option<&'cpu C>,
        fallback: impl FnOnce() -> &'cpu C,
        run: impl FnOnce(&T, &'cpu C) -> R,
    ) -> R {
        proof_with! { Tracked(access) }
        let policy = self.get();
        let selected = select();
        let cpus = match selected {
            Some(cpus) => cpus,
            None => fallback(),
        };
        let result = run(policy, cpus);
        proof_with! { |= Ghost((policy, selected, cpus)) }
        result
    }

    /// Replaces the value.
    ///
    /// # Safety
    ///
    /// The caller must have exclusive access to the cell value during replacement, with no outstanding shared
    /// references. Every later reader must synchronize with the replacement.
    #[verus_spec(
        with Tracked(access): Tracked<&mut Access<T>>
        requires self.readable(old(access)),
        ensures self.readable(final(access)), final(access).value() == value,
    )]
    pub unsafe fn set(&self, value: T) {
        // SAFETY: the caller has exclusive, synchronized access during replacement.
        let current = unsafe {
            verus_exec_expr! { exclusive(&self.0, Tracked(access)) }
        };
        *current = value;
    }
}

/// The placement of one vertex: its policy and the CPUs it is given.
#[cfg(not(verus_keep_ghost))]
pub struct Placement {
    /// Written only by [`set_policy`](Self::set_policy), while nothing reads it.
    policy: SetBeforeStart<Box<PlacementPolicy>>,
    cpus: Cell<CpuSet>,
}

#[cfg(not(verus_keep_ghost))]
impl Placement {
    /// A placement whose policy places nothing.
    pub fn new(registry: &UpstreamRegistry) -> Arc<Self> {
        Arc::new(Self {
            policy: SetBeforeStart::new(Box::new(no_placement)),
            cpus: registry.cell(),
        })
    }

    /// Sets the policy.
    ///
    /// # Safety
    ///
    /// The caller must have exclusive access to the policy during replacement, with no outstanding shared
    /// references. Every later read must synchronize with the replacement. A vertex owner can ensure this by
    /// setting the policy before ingesting any source.
    pub unsafe fn set_policy(
        &self,
        policy: impl Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static,
    ) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.policy.set(Box::new(policy)) };
    }

    /// Publishes the CPUs the policy is given from now on.
    pub fn publish_cpus(&self, registry: &UpstreamRegistry, cpus: CpuSet) {
        registry.set_cell(&self.cpus, Some(Arc::new(cpus)));
    }

    /// Runs the policy on `frame`, reading the CPUs from `view`, the read the caller is already in (a vertex routes a
    /// frame inside a read of its routing generation). Returns whether the policy placed the frame.
    #[inline]
    pub fn apply_in(&self, view: &View<'_>, frame: &mut FrameBox) -> bool {
        self.policy.with_selection(
            || view.get(&self.cpus),
            || &*NO_CPUS,
            |policy, cpus| policy(frame, cpus),
        )
    }

    /// Runs `f` inside one read of the view, with the policy and the CPUs as that read sees them, for a stretch of work
    /// that places many frames (a pull): the view is read once, not for every frame. The read stays open while `f`
    /// runs, so a worker does not take in a newer CPU set until the next read; nothing `f` does through the registry is
    /// held up by it.
    pub fn within<R>(
        &self,
        registry: &Arc<UpstreamRegistry>,
        f: impl FnOnce(&PlacementView<'_>) -> R,
    ) -> R {
        registry.with_view(|view| {
            self.policy.with_selection(
                || view.get(&self.cpus),
                || &*NO_CPUS,
                |policy, cpus| {
                    f(&PlacementView {
                        policy: &**policy,
                        cpus,
                    })
                },
            )
        })
    }

    /// Runs the policy on `frame` in a read of its own; returns whether it placed the frame.
    pub fn apply(&self, registry: &Arc<UpstreamRegistry>, frame: &mut FrameBox) -> bool {
        registry.with_view(|view| self.apply_in(view, frame))
    }
}

/// The policy and the CPUs of a read of the view, for the length of [`Placement::within`].
#[cfg(not(verus_keep_ghost))]
pub struct PlacementView<'a> {
    policy: &'a PlacementPolicy,
    cpus: &'a CpuSet,
}

#[cfg(not(verus_keep_ghost))]
impl PlacementView<'_> {
    /// Runs the policy on `frame`: no view is read. Returns whether the policy placed the frame.
    #[inline]
    pub fn apply(&self, frame: &mut FrameBox) -> bool {
        (self.policy)(frame, self.cpus)
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Debug for Placement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Placement").finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/placement.rs"]
mod tests;
