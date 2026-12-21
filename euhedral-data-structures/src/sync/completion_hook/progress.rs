// verus: proven
//! Tracks calls until their handoffs and invocations have returned normally.

#[cfg(verus_keep_ghost)]
use super::progress_machine::{CompletionProgress, advances};
use super::{Phase, ProgressInstance, ProgressInvariant};
pub(super) use super::{Pending, Submission};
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

    pub closed spec fn owns_submission(&self, submission: Submission) -> bool {
        submission.instance_id() == self.instance@.id()
    }

    #[inline]
    pub(super) const fn new(Ghost(namespace): Ghost<int>) -> (ledger: Self)
        ensures ledger.wf(), ledger.namespace() == namespace,
        opens_invariants none
        no_unwind
    {
        let tracked (
            Tracked(instance), Tracked(next), Tracked(active), _, _, Tracked(awaiting), Tracked(outcomes),
        ) = CompletionProgress::Instance::empty();
        let tracked inv = ProgressInvariant::new(instance.id(), ((next, active), (awaiting, outcomes)), namespace);
        Self { instance: Tracked(instance), inv: Tracked(inv) }
    }

    #[inline]
    pub(super) fn begin_registration(&self)
        -> ((operation, submission): (Tracked<Pending>, Tracked<Submission>))
        requires self.wf(),
        ensures
            self.owns(operation@),
            operation@.element().1 == Phase::Registering,
            self.owns_submission(submission@),
            submission@.element() == operation@.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked operation;
        let tracked submission;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked (Tracked(op), Tracked(item)) = self.instance.borrow().begin_registration(
                    &mut state.0.0, &mut state.0.1, &mut state.1.0,
                );
                operation = op;
                submission = item;
            }
        });
        (Tracked(operation), Tracked(submission))
    }

    #[inline]
    pub(super) fn begin_fire(&self) -> (operation: Tracked<Pending>)
        requires self.wf(),
        ensures self.owns(operation@), operation@.element().1 == Phase::Publishing,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked operation;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof { operation = self.instance.borrow().begin_fire(&mut state.0.0, &mut state.0.1); }
        });
        Tracked(operation)
    }

    #[inline]
    pub(super) fn resolve(&self, Tracked(submission): Tracked<Submission>, Ghost(invoked): Ghost<bool>)
        requires self.wf(), self.owns_submission(submission),
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                self.instance.borrow().resolve_callback(
                    submission.element(), invoked, submission, &mut state.1.0, &mut state.1.1,
                );
            }
        });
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
                advanced = self.instance.borrow().advance(ticket.element().0, ticket.element().1, phase, &mut state.0.1, ticket);
            }
        });
        Tracked(advanced)
    }

    pub(super) proof fn progress_at_cut(tracked &self, tracked credit: OpenInvariantCredit)
        -> ((pending, unseen, resolved): (Set<(nat, Phase)>, Set<nat>, Map<nat, bool>))
        requires self.wf(),
        opens_invariants [self.namespace()]
    {
        let snapshot;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            snapshot = (state.0.1.value(), state.1.0.value(), state.1.1.value());
        });
        snapshot
    }

    #[inline]
    pub(super) fn finish(&self, Tracked(ticket): Tracked<Pending>)
        requires self.wf(), self.owns(ticket), ticket.element().1 == Phase::Returning,
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof { self.instance.borrow().finish(ticket.element().0, &mut state.0.1, ticket); }
        });
    }
}

} // verus!
