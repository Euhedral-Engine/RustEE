// verus: proven
//! Tracks calls until their handoffs and invocations have returned normally.

#[cfg(verus_keep_ghost)]
use super::progress_machine::{CompletionProgress, advances};
use super::{Phase, ProgressInstance, ProgressInvariant};
pub(super) use super::Pending;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

pub(super) struct Progress {
    #[allow(dead_code, reason = "operation identities and phases are erased")]
    instance: Tracked<ProgressInstance>,
    #[allow(dead_code, reason = "the operation ledger is erased")]
    inv: Tracked<ProgressInvariant>,
}

impl Progress {
    pub closed spec fn wf(&self) -> bool {
        self.inv@.constant() == self.instance@.id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn owns(&self, ticket: Pending) -> bool {
        ticket.instance_id() == self.instance@.id()
    }

    #[inline]
    pub(super) const fn new(Ghost(namespace): Ghost<int>) -> (ledger: Self)
        ensures ledger.wf(), ledger.namespace() == namespace,
        opens_invariants none
        no_unwind
    {
        let tracked (Tracked(instance), Tracked(next), Tracked(active), _) = CompletionProgress::Instance::empty();
        let tracked inv = ProgressInvariant::new(instance.id(), (next, active), namespace);
        Self { instance: Tracked(instance), inv: Tracked(inv) }
    }

    #[inline]
    pub(super) fn begin(&self, Ghost(phase): Ghost<Phase>) -> (ticket: Tracked<Pending>)
        requires self.wf(), phase == Phase::Registering || phase == Phase::Publishing,
        ensures self.owns(ticket@), ticket@.element().1 == phase,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked started;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof { started = self.instance.borrow().begin(phase, &mut state.0, &mut state.1); }
        });
        Tracked(started)
    }

    #[inline]
    pub(super) fn advance(
        &self,
        Tracked(ticket): Tracked<Pending>,
        Ghost(phase): Ghost<Phase>,
    ) -> (advanced: Tracked<Pending>)
        requires self.wf(), self.owns(ticket), advances(ticket.element().1, phase),
        ensures self.owns(advanced@), advanced@.element() == (ticket.element().0, phase),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked advanced;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                advanced = self.instance.borrow().advance(ticket.element().0, ticket.element().1, phase, &mut state.1, ticket);
            }
        });
        Tracked(advanced)
    }

    pub(super) proof fn pending_at_cut(tracked &self, tracked credit: OpenInvariantCredit)
        -> (pending: Set<(nat, Phase)>)
        requires self.wf(),
        opens_invariants [self.namespace()]
    {
        let pending;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            pending = state.1.value();
        });
        pending
    }

    #[inline]
    pub(super) fn finish(&self, Tracked(ticket): Tracked<Pending>)
        requires self.wf(), self.owns(ticket), ticket.element().1 == Phase::Returning,
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof { self.instance.borrow().finish(ticket.element().0, &mut state.1, ticket); }
        });
    }
}

} // verus!
