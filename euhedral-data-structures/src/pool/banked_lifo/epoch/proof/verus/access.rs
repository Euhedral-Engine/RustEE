// verus: proven
//! Authorization to use a live epoch field writer.

use crate::pool::banked_lifo::epoch::Epoch;
use crate::pool::banked_lifo::epoch_count::{EpochPred, State as CountState};
use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, MemberHandle};
use crate::pool::banked_lifo::trusted::chain::LinkDirectory;
use crate::pool::banked_lifo::trusted::epoch_refs::{
    EpochIdentity, EpochLifetime, EpochPublication,
};
use crate::pool::banked_lifo::trusted::epoch_word::{EpochAccess, EpochReset, EpochWriter};
use crate::pool::banked_lifo::trusted::refs_model::ReferenceUnits;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl Epoch {
    pub(in crate::pool::banked_lifo) proof fn forward_initial(&self, before: ThreadView, after: ThreadView)
        requires self.initial_seen(before), after.contains(before),
        ensures self.initial_seen(after),
    {
        self.permanent@.unwrap()@.forward(before, after);
    }

    pub(in crate::pool::banked_lifo) proof fn inline_publication(&self, view: ThreadView) -> (publication: EpochPublication)
        requires self.wf(), self.initial_seen(view),
        ensures
            publication.key == self.key(), publication.key.is_epoch,
            publication.reset.initialized(), publication.reset.live(), publication.reset.seen(view),
            publication.view == view, publication.reset == self.access_reset(EpochAccess::Permanent),
            publication.reset.presence == self.presence_id(),
            publication.reset.pending.is_some(), publication.reset.domain.is_some(), publication.reset.birth.is_none(),
    {
        EpochPublication { key: self.key(), binding: None, reset: self.permanent@.unwrap()@, view }
    }

    pub(in crate::pool::banked_lifo) open spec fn can_access(&self, access: EpochAccess, view: ThreadView) -> bool {
        match access {
            EpochAccess::Permanent => self.initial_seen(view),
            EpochAccess::Counted(lease) => !self.permanent() && lease.acquired(self.key(), view),
            EpochAccess::Record(count, support, backing, amount) => {
                let unit = support.snapshot();
                &&& !self.permanent()
                &&& count.wf() && self.ref_count().owns_backing(*backing)
                &&& count.backing_id() == backing.constant().1
                &&& count.namespace() != backing.namespace()
                &&& count.namespace() != self.ref_count().namespace()
                &&& support.for_registry(backing.constant().1)
                &&& unit.is_some() && unit.unwrap().acquired(count, view, amount)
                &&& unit.unwrap().publication.value().epoch.key == self.key()
                &&& unit.unwrap().publication.value().epoch.birth.is_some()
            },
            EpochAccess::DrainRecord { count, backing, handle, amount } => {
                let unit = handle.value().record();
                &&& !self.permanent()
                &&& count.wf() && self.ref_count().owns_backing(*backing)
                &&& count.backing_id() == backing.constant().1
                &&& count.namespace() != backing.namespace()
                &&& count.namespace() != self.ref_count().namespace()
                &&& handle.instance_id() == backing.constant().1
                &&& unit.is_some() && unit.unwrap().acquired(count, view, amount)
                &&& unit.unwrap().publication.value().epoch.key == self.key()
                &&& unit.unwrap().publication.value().epoch.birth.is_some()
            },
        }
    }

    pub(in crate::pool::banked_lifo) proof fn forward_access(
        &self, access: EpochAccess, before: ThreadView, after: ThreadView,
    )
        requires self.can_access(access, before), after.contains(before),
        ensures self.can_access(access, after),
    {
        match access {
            EpochAccess::Permanent => self.forward_initial(before, after),
            EpochAccess::Counted(lease) => lease.point.get_timestamp_monotonic(after, before),
            EpochAccess::Record(count, support, _, amount) => {
                support.snapshot().unwrap().forward(count, before, after, amount);
            },
            EpochAccess::DrainRecord { count, handle, amount, .. } => {
                handle.value().record().unwrap().forward(count, before, after, amount);
            },
        }
    }

    pub(in crate::pool::banked_lifo) proof fn access_is_counted(&self, access: EpochAccess, view: ThreadView)
        requires self.can_access(access, view),
        ensures self.access_identity(access).birth.is_some() == !self.permanent(),
    {
        match access {
            EpochAccess::Permanent => { assert(self.permanent@.is_some()); },
            EpochAccess::Counted(_) | EpochAccess::Record(..) | EpochAccess::DrainRecord { .. } => {},
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn access_identity(&self, access: EpochAccess) -> EpochIdentity {
        EpochIdentity {
            key: self.key(),
            birth: match access {
                EpochAccess::Permanent => None,
                EpochAccess::Counted(lease) => Some(lease.pin.element().1),
                EpochAccess::Record(_, support, _, _) => support.snapshot().unwrap().publication.value().epoch.birth,
                EpochAccess::DrainRecord { handle, .. } => handle.value().record().unwrap().publication.value().epoch.birth,
            },
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn access_pending_id(&self, access: EpochAccess) -> Option<InstanceId> {
        self.access_reset(access).pending
    }

    pub(in crate::pool::banked_lifo) open spec fn access_domain(&self, access: EpochAccess) -> Option<(LinkDirectory, u32)> {
        self.access_reset(access).domain
    }

    pub(in crate::pool::banked_lifo) open spec fn cursor_published(&self, access: EpochAccess, view: ThreadView) -> bool {
        let reset = self.access_reset(access);
        &&& reset.cursor.point.loc() == self.cursor_loc()
        &&& reset.cursor.point.get_timestamp(view).is_some()
        &&& reset.cursor.point.get_timestamp(view).unwrap() > reset.cursor.last
    }

    pub(in crate::pool::banked_lifo) proof fn keep_cursor_publication(
        &self, access: EpochAccess, before: ThreadView, after: ThreadView,
    )
        requires self.cursor_published(access, before), after.contains(before),
        ensures self.cursor_published(access, after),
    {
        self.access_reset(access).cursor.point.get_timestamp_monotonic(after, before);
    }

    pub(in crate::pool::banked_lifo) proof fn reset_cursor_loc(
        tracked &self, tracked access: &EpochAccess, view: ThreadView,
        tracked count_credit: OpenInvariantCredit, tracked fields_credit: OpenInvariantCredit,
    )
        requires
            self.wf(), self.can_access(*access, view),
            matches!(*access, EpochAccess::Permanent | EpochAccess::Counted(_)),
        ensures
            self.access_reset(*access).cursor.point.loc() == self.cursor_loc(),
        opens_invariants [self.ref_count().namespace(), self.namespace()]
    {
        let tracked count_inv = self.refs.proof_invariant();
        let tracked fields_inv = self.fields.borrow();
        open_atomic_invariant_in_proof!(count_credit => count_inv.inner() => count => {
            open_atomic_invariant_in_proof!(fields_credit => fields_inv.inner() => fields => {
                let tracked writer = match access {
                    EpochAccess::Permanent => self.permanent.borrow().tracked_borrow(),
                    EpochAccess::Counted(lease) => self.refs.writer(&count, *lease, view),
                    EpochAccess::Record(..) | EpochAccess::DrainRecord { .. } => proof_from_false(),
                };
                fields.1.0.agree(writer);
                assert(self.access_reset(*access) == fields.1.0@);
                assert(fields.1.0@.cursor.point.loc() == self.cursor_loc());
            });
        });
    }

    pub(in crate::pool::banked_lifo) proof fn agree_retained_record_epoch(
        tracked &self, tracked count: &ReferenceCount, tracked units: &ReferenceUnits,
        tracked retained: &EpochLifetime, view: ThreadView, amount: u64,
        tracked record_credit: OpenInvariantCredit, tracked epoch_credit: OpenInvariantCredit,
    )
        requires
            self.wf(), count.wf(), count.namespace() != self.ref_count().namespace(),
            units.acquired(count, view, amount), units.publication.value().epoch.key == self.key(),
            units.publication.value().epoch.birth.is_some(),
            retained.seen(view), retained.identity().birth.is_some(), retained.identity().key == self.key(),
        ensures
            retained.identity() == units.publication.value().epoch,
            retained.reset() == units.publication.value().epoch_reset,
        opens_invariants [count.namespace(), self.ref_count().namespace()]
    {
        let tracked retained_pin = retained.borrow_pin(view);
        let tracked reference = count.proof_invariant();
        let tracked epochs = self.refs.proof_invariant();
        open_atomic_invariant_in_proof!(record_credit => reference.inner() => record => {
            let tracked lease = count.live_record(&record, units, view, amount);
            let tracked lifetime = lease.borrow_epoch(view);
            let tracked record_pin = lifetime.borrow_pin(view);
            open_atomic_invariant_in_proof!(epoch_credit => epochs.inner() => state => {
                self.refs.agree_live_pins(&state, record_pin, retained_pin, view);
            });
        });
    }

    pub(in crate::pool::banked_lifo) proof fn live_writer<'a>(
        tracked &'a self, tracked count: &'a CountState, tracked access: &EpochAccess, view: ThreadView,
        tracked backing_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
    ) -> (tracked writer: &'a EpochWriter)
        requires self.wf(), self.can_access(*access, view), !matches!(*access, EpochAccess::DrainRecord { .. }),
            EpochPred::inv(self.ref_count().key(), *count),
        ensures writer.id() == self.key().writer, writer@.seen(view), writer@.live(),
            writer@ == self.access_reset(*access), writer@.birth == self.access_identity(*access).birth,
            writer@.pending.is_some(), writer@.domain.is_some(),
        opens_invariants access.namespaces()
    {
        match access {
            EpochAccess::Permanent => self.permanent.borrow().tracked_borrow(),
            EpochAccess::Counted(lease) => self.refs.writer(count, *lease, view),
            EpochAccess::Record(record, support, backing, amount) => {
                let tracked record_inv = record.proof_invariant();
                let tracked writer;
                open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked unit = support.borrow_record(&registered);
                    open_atomic_invariant_in_proof!(record_credit => record_inv.inner() => record_state => {
                        let tracked lease = record.live_record(&record_state, unit, view, *amount);
                        let tracked epoch = lease.borrow_epoch(view);
                        let tracked pin = epoch.borrow_pin(view);
                        writer = self.refs.writer(count, pin, view);
                    });
                });
                writer
            },
            EpochAccess::DrainRecord { .. } => proof_from_false(),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn live_writer_for_drain<'a>(
        tracked &'a self, tracked count: &'a CountState, tracked access: &EpochAccess,
        tracked member: Option<&MemberHandle>, view: ThreadView,
        tracked backing_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
    ) -> (tracked writer: &'a EpochWriter)
        requires
            self.wf(), self.can_access(*access, view),
            matches!(*access, EpochAccess::DrainRecord { .. }) ==>
                member.is_some() && access.drain_handle() == Some(*member.unwrap()),
            EpochPred::inv(self.ref_count().key(), *count),
        ensures writer.id() == self.key().writer, writer@.seen(view), writer@.live(),
            writer@ == self.access_reset(*access), writer@.birth == self.access_identity(*access).birth,
            writer@.pending.is_some(), writer@.domain.is_some(),
        opens_invariants access.namespaces()
    {
        match access {
            EpochAccess::DrainRecord { count: record, backing, amount, .. } => {
                let tracked record_inv = record.proof_invariant();
                let tracked handle = member.tracked_unwrap();
                let tracked writer;
                open_atomic_invariant_in_proof!(backing_credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked unit = BackingPred::member_record(&registered, handle);
                    open_atomic_invariant_in_proof!(record_credit => record_inv.inner() => record_state => {
                        let tracked lease = record.live_record(&record_state, unit, view, *amount);
                        let tracked epoch = lease.borrow_epoch(view);
                        let tracked pin = epoch.borrow_pin(view);
                        writer = self.refs.writer(count, pin, view);
                    });
                });
                writer
            },
            _ => self.live_writer(count, access, view, backing_credit, record_credit),
        }
    }
}

} // verus!
