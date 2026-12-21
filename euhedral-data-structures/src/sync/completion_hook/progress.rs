// verus: proven
//! Tracks calls until their handoffs and invocations have returned normally.

#[cfg(verus_keep_ghost)]
use super::progress_journal::{CompletedCalls, TraceJournal};
#[cfg(verus_keep_ghost)]
use super::progress_machine::{CompletionProgress, advances};
pub(super) use super::{Pending, RecordedCall, Submission};
use super::{Phase, ProgressInstance, ProgressInvariant, ProgressSeed, ProtocolKey};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

pub(super) struct Progress {
    #[allow(dead_code, reason = "operation identities and phases are erased")]
    instance: Tracked<ProgressInstance>,
    #[allow(dead_code, reason = "the operation ledger is erased")]
    inv: Tracked<ProgressInvariant>,
}

impl Progress {
    pub closed spec fn wf(&self) -> bool {
        self.inv@.constant().0 == self.instance@.id()
    }

    pub closed spec fn key(&self) -> ProtocolKey {
        self.inv@.constant().1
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

    pub closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    pub proof fn submission_owner_agrees(&self, submission: Submission)
        ensures self.owns_submission(submission) == (submission.instance_id() == self.id()),
    {}

    #[inline]
    pub(super) const fn seed() -> (seed: Tracked<ProgressSeed>)
        ensures forall|key: ProtocolKey| #[trigger] seed@.wf(key),
        opens_invariants none
        no_unwind
    {
        let tracked (
            Tracked(instance), Tracked(next), Tracked(active), Tracked(active_ids), Tracked(completed), _, _,
            Tracked(awaiting), Tracked(outcomes),
        ) = CompletionProgress::Instance::empty();
        let tracked journal = TraceJournal { entries: Map::tracked_empty(), first: None };
        let tracked state = (((next, active), (active_ids, completed)), ((awaiting, outcomes), journal));
        Tracked(ProgressSeed { instance, state })
    }

    #[inline]
    pub(super) const fn new(
        Tracked(seed): Tracked<ProgressSeed>,
        Ghost(namespace): Ghost<int>,
        Ghost(key): Ghost<ProtocolKey>,
    ) -> (ledger: Self)
        requires seed.wf(key),
        ensures ledger.wf(), ledger.namespace() == namespace, ledger.key() == key, ledger.id() == seed.id(),
        opens_invariants none
        no_unwind
    {
        let tracked ProgressSeed { instance, state } = seed;
        let tracked inv = ProgressInvariant::new((instance.id(), key), state, namespace);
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
                    &mut state.0.0.0, &mut state.0.0.1, &mut state.0.1.0, &mut state.1.0.0,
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
            proof { operation = self.instance.borrow().begin_fire(&mut state.0.0.0, &mut state.0.0.1, &mut state.0.1.0); }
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
                    submission.element(), invoked, submission, &mut state.1.0.0, &mut state.1.0.1,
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
                advanced = self.instance.borrow().advance(ticket.element().0, ticket.element().1, phase, &mut state.0.0.1, ticket);
            }
        });
        Tracked(advanced)
    }

    pub(super) proof fn completed_at_cut(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        operation: nat,
    ) -> (tracked cut: CompletedCalls)
        requires self.wf(),
        ensures
            cut.active.is_empty() && operation < cut.issued ==> cut.matched_operation,
            cut.fired.is_some() ==> cut.fired.unwrap().first && cut.fired.unwrap().valid(self.key()),
            cut.registrar.is_some() ==> {
                &&& cut.registrar.unwrap().valid(self.key())
                &&& cut.registrar.unwrap().unlocked.element().owner.operation == operation
            },
        opens_invariants [self.namespace()]
    {
        let tracked cut;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            let tracked next = &state.0.0.0;
            let tracked active = &state.0.1.0;
            let tracked completed = &state.0.1.1;
            let tracked awaiting = &state.1.0.0;
            let tracked outcomes = &state.1.0.1;
            self.instance.borrow().has_finished(operation, next, active, completed);
            let tracked journal = &state.1.1;
            let matched = journal.entries.dom().contains(operation);
            let tracked registrar = if matched {
                let tracked receipt = journal.entries.tracked_borrow(operation);
                if receipt.recheck.is_some() {
                    Some(receipt.recheck.tracked_borrow().duplicate())
                } else {
                    None
                }
            } else {
                None
            };
            let tracked fired = if journal.first.is_some() {
                let tracked receipt = journal.entries.tracked_borrow(journal.first.unwrap());
                Some(receipt.fire.tracked_borrow().duplicate())
            } else {
                None
            };
            cut = CompletedCalls {
                issued: next.value(), active: active.value(), callbacks: awaiting.value(), outcomes: outcomes.value(),
                matched_operation: matched, fired, registrar,
            };
        });
        cut
    }

    #[inline]
    pub(super) fn finish(&self, Tracked(ticket): Tracked<Pending>, Tracked(receipt): Tracked<RecordedCall>)
        requires self.wf(), self.owns(ticket), ticket.element().1 == Phase::Returning,
            receipt.valid(self.key(), ticket.element().0),
        opens_invariants [self.namespace()]
        no_unwind
    {
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let id = ticket.element().0;
                let old_entries = state.1.1.entries;
                let old_first = state.1.1.first;
                let first_fire = receipt.fire.is_some() && receipt.fire.unwrap().first;
                let recorded = receipt;
                self.instance.borrow().finish(
                    id, &mut state.0.0.1, &mut state.0.1.0, &mut state.0.1.1, ticket,
                );
                state.1.1.entries.tracked_insert(id, receipt);
                let tracked journal = &mut state.1.1;
                assert(journal.entries.dom() =~= state.0.1.1.value());
                assert(journal.entries[id] == recorded);
                assert forall|operation: nat| #[trigger] journal.entries.dom().contains(operation)
                    implies journal.entries[operation].valid(self.key(), operation) by {
                    if operation != id {
                        assert(old_entries.dom().contains(operation));
                        assert(journal.entries[operation] == old_entries[operation]);
                    }
                }
                if first_fire {
                    journal.first = Some(id);
                } else if old_first.is_some() {
                    assert(old_entries.dom().contains(old_first.unwrap()));
                    assert(old_first.unwrap() != id);
                    assert(journal.entries[old_first.unwrap()] == old_entries[old_first.unwrap()]);
                }
            }
        });
    }
}

} // verus!
