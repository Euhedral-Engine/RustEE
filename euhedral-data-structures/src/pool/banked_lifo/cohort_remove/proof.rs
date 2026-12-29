// verus: proven
//! Proof state carried across cohort pop admission, retry, and detached fallback.

use super::super::cohort_admission::progress::{Candidate, Flights};
use super::super::cohort_admission::proof::verus::system::{Admissions, Success};
use super::super::cohort_detached::CursorStep;
use super::super::dispatch::SlotCustody;
use super::super::encoding::FIRST_EPOCH;
use super::super::epoch::Epoch;
use super::super::pin::growth::{self, TrialRow};
use super::super::trusted::backings::{MemberId, MemberKey, MemberMode};
use super::super::trusted::epoch_refs::EpochLifetime;
use super::super::trusted::epoch_word::EpochAccess;
use super::super::trusted::pending::BackedPop;
use super::super::trusted::root_records::CohortMessage;
use super::super::trusted::root_records::{CohortCas, CohortSample};
use super::super::trusted::slot_actors::DirectRight;
use super::super::trusted::tagged_actors::SlotActors;
use super::super::trusted::{ActorPhase, CohortRoots};
use super::super::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(super) tracked struct RetainedPop<'a> {
    pub tracked lifetime: EpochLifetime,
    pub tracked pop: BackedPop,
    pub tracked actors: SlotActors,
    pub tracked direct: Option<DirectRight>,
    pub tracked floor: CohortRoots::messages,
    pub tracked epoch_cell: Option<&'a Epoch>,
}

impl<'a> RetainedPop<'a> {
    pub(super) open spec fn valid(
        self, lifo: &BankedLifo, head: &LifoHead, epoch_id: usize, view: ThreadView,
    ) -> bool {
        let epoch = lifo.detached_epoch(head, epoch_id);
        let reset = self.lifetime.reset();
        let selected = self.floor.value().rooted_epoch(head.fast.tagged.inline_registration());
        &&& self.epoch_cell.is_some() == (epoch_id != FIRST_EPOCH)
        &&& self.epoch_cell.is_some() ==> *self.epoch_cell.unwrap() == lifo.epochs@[epoch_id as int]
        &&& self.lifetime.seen(view)
        &&& lifo.epoch_at(epoch_id, self.lifetime.identity())
        &&& self.pop.0.epoch() == self.lifetime.identity()
        &&& self.lifetime.identity().key == epoch.key()
        &&& Some(self.pop.0.instance()) == self.lifetime.pending_id()
        &&& Some(self.pop.0.domain()) == self.lifetime.domain()
        &&& self.pop.0.domain() == (lifo.link_directory(), lifo.capacity())
        &&& reset.cursor.point.loc() == epoch.cursor_loc()
        &&& epoch_id == FIRST_EPOCH ==> epoch.initial_seen(view)
            && reset == epoch.access_reset(EpochAccess::Permanent)
        &&& self.pop.1.instance_id() == lifo.backing_id()
        &&& self.pop.1.key() == (MemberKey {
            epoch: self.pop.0.epoch(), pending: self.pop.0.instance(),
            member: MemberId::Pop(self.pop.0.id()),
        })
        &&& if epoch_id == FIRST_EPOCH {
            &&& self.lifetime.backing().is_none()
            &&& self.pop.1.value() == MemberMode::Direct(None)
        } else {
            &&& self.lifetime.pin().is_some()
            &&& self.lifetime.pin().unwrap().permit.is_none()
            &&& self.lifetime.backing() == Some(lifo.backing_id())
            &&& self.pop.1.value() == MemberMode::Direct(Some(self.lifetime.pin().unwrap().charge_key()))
        }
        &&& self.direct.is_some() == (epoch_id == FIRST_EPOCH)
        &&& self.direct.is_some() ==> {
            let right = self.direct.unwrap();
            &&& right.instance_id() == lifo.slot_actor_id()
            &&& right.element() == self.actors.0.key()
        }
        &&& epoch_id != FIRST_EPOCH ==>
            self.lifetime.charge() == Some(2 * lifo.capacity() + self.actors.0.key())
        &&& self.actors.0.key() < lifo.capacity()
        &&& self.actors.0.instance_id() == lifo.slot_actor_id()
        &&& self.actors.0.value() == ActorPhase::Direct(self.pop.1.key())
        &&& self.actors.1.instance_id() == lifo.slot_actor_id()
        &&& self.actors.1.key() == self.actors.0.key()
        &&& self.actors.1.value().is_none()
        &&& self.floor.instance_id() == head.fast.tagged.record_log_id()
        &&& selected.is_some()
        &&& selected.unwrap().identity == self.lifetime.identity()
        &&& selected.unwrap().pending == self.pop.0.instance()
        &&& selected.unwrap().domain == self.pop.0.domain()
        &&& selected.unwrap().cursor_point == reset.cursor.point
        &&& selected.unwrap().reset_at == reset.cursor.last
    }

    /// A read, an unsuccessful pin or a different epoch leaves
    /// this member and its direct accounting unchanged.
    pub(super) proof fn after_read(
        self, next: Self, lifo: &BankedLifo, head: &LifoHead,
        epoch: usize, before: ThreadView, after: ThreadView,
    )
        requires
            self.valid(lifo, head, epoch, before), after.contains(before),
            next.lifetime == self.lifetime, next.pop == self.pop, next.actors.0 == self.actors.0,
            next.floor == self.floor, next.epoch_cell == self.epoch_cell, next.direct == self.direct,
            next.actors.1.instance_id() == lifo.slot_actor_id(), next.actors.1.key() == self.actors.0.key(),
            next.actors.1.value().is_none(),
        ensures next.valid(lifo, head, epoch, after),
    {
        self.lifetime.forward(before, after);
        if epoch == FIRST_EPOCH {
            lifo.detached_epoch(head, epoch).forward_initial(before, after);
        }
    }

    pub(super) open spec fn cursor_visible(self, view: ThreadView) -> bool {
        let reset = self.lifetime.reset();
        &&& reset.cursor.point.get_timestamp(view).is_some()
        &&& reset.cursor.point.get_timestamp(view).unwrap() > reset.cursor.last
    }
}

pub(in crate::pool::banked_lifo) tracked struct CohortEmptySample {
    pub tracked sample: CohortSample,
    pub ghost id: usize,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl CohortEmptySample {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, min_view: ThreadView, max_view: ThreadView,
    ) -> bool {
        let sample = self.sample;
        let word = sample.message.value().word;
        &&& self.entered.contains(min_view)
        &&& self.exited.contains(self.entered)
        &&& max_view.contains(self.exited)
        &&& sample.before.loc() == head.fast.tagged.cohort_loc()
        &&& sample.after.loc() == head.fast.tagged.cohort_loc()
        &&& sample.message.instance_id() == head.fast.tagged.record_log_id()
        &&& sample.stored.instance_id() == head.fast.tagged.record_log_id()
        &&& sample.message.key() == sample.event.load_timestamp
        &&& sample.stored.key() == sample.event.load_timestamp + 1
        &&& sample.stored.value().word == word
        &&& sample.before.hist().is_max_timestamp(sample.event.load_timestamp)
        &&& sample.after.hist().is_max_timestamp(sample.event.load_timestamp + 1)
        &&& sample.event.success_order == Ordering::Acquire
        &&& sample.event.failure_order.is_none()
        &&& sample.event.weak.is_none()
        &&& update_success(
            sample.before, sample.after, self.entered, self.exited,
            word, word, Ordering::Acquire, sample.event,
        )
        &&& lifo.encoding.valid(0, self.id)
        &&& word == lifo.encoding.word(0, self.id)
    }
}

/// An admission assigns a quantity. Only a successful root or cursor
/// update selects the link to hand to the caller.
pub(in crate::pool::banked_lifo) ghost enum PopUpdate {
    Root(CohortCas, ThreadView, ThreadView, bool, Seq<TrialRow>),
    Cursor(usize, CursorStep, u64, u64),
}

impl PopUpdate {
    /// The winning branch carries its own record of the admission
    /// and every attempted pin, independent of the reported journal.
    pub(in crate::pool::banked_lifo) open spec fn capture(self) -> (bool, Seq<TrialRow>) {
        match self {
            Self::Root(_, _, _, retained, rows) => (retained, rows),
            Self::Cursor(..) => (true, Seq::empty()),
        }
    }

    /// Immediate removal uses the member's existing reference. A retained
    /// retry takes a fresh pin on the record it displaces, if any.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn winner(self, row: TrialRow, retained: bool) -> bool {
        let comparison = self.comparison().unwrap().0;
        let (prior, next) = comparison.roots.unwrap();
        &&& self.comparison().is_some() && comparison.roots.is_some()
        &&& self.capture().0 == retained
        &&& self.capture().1.len() > 0 && self.capture().1.last() == row
        &&& row.0.is_some()
        &&& next.value().identity == Some(row.0.unwrap().0)
        &&& next.value().publication == Some(row.0.unwrap().1)
        &&& row.1.is_some() == (retained && prior.value().identity.is_some())
        &&& row.1.is_some() ==> {
            let snapshot = row.1.unwrap();
            &&& snapshot.4 == Some(true)
            &&& snapshot.5 == Some((prior.value().identity.unwrap(), prior.value().publication.unwrap()))
            &&& prior.value().publication.is_some()
            &&& prior.value().publication.unwrap().binding.key.index == snapshot.0
        }
    }

    pub(in crate::pool::banked_lifo) proof fn identify(self, row: TrialRow)
        requires self.winner(row, self.capture().0),
        ensures ({
            let cas = self.comparison().unwrap().0;
            let prior = cas.roots.unwrap().0.value();
            &&& cas.roots.is_some()
            &&& row.1.is_some() == (self.capture().0 && prior.identity.is_some())
            &&& row.1.is_some() ==> {
                let pin = row.1.unwrap();
                &&& pin.4 == Some(true)
                &&& prior.publication.is_some()
                &&& pin.5 == Some((prior.identity.unwrap(), prior.publication.unwrap()))
            }
        }),
    {
        reveal(PopUpdate::winner);
    }

    pub(super) proof fn confirm(
        self, row: TrialRow, retained: bool, observed: CohortMessage,
    )
        requires
            self.comparison().is_some(),
            self.capture().0 == retained, self.capture().1.len() > 0,
            self.capture().1.last() == row,
            ({
                let cas = self.comparison().unwrap().0;
                let (prior, next) = cas.roots.unwrap();
                &&& cas.roots.is_some()
                &&& row.0.is_some()
                &&& next.value().identity == Some(row.0.unwrap().0)
                &&& next.value().publication == Some(row.0.unwrap().1)
                &&& prior.value().identity == observed.identity
                &&& prior.value().publication == observed.publication
            }),
            row.1.is_some() == (retained && observed.identity.is_some()),
            row.1.is_some() ==> {
                let pin = row.1.unwrap();
                &&& pin.4 == Some(true) && observed.publication.is_some()
                &&& pin.5 == Some((observed.identity.unwrap(), observed.publication.unwrap()))
                &&& observed.publication.unwrap().binding.key.index == pin.0
            },
        ensures self.winner(row, retained),
    {
        reveal(PopUpdate::winner);
    }

    pub(in crate::pool::banked_lifo) open spec fn comparison(self) -> Option<Success> {
        match self {
            Self::Root(cas, entered, returned, _, _) => Some((cas, entered, returned)),
            Self::Cursor(..) => None,
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn tips(self) -> (u32, u32) {
        match self {
            Self::Root(cas, _, _, _, _) => {
                let (prior, following) = cas.roots.unwrap();
                (prior.value().tip.0, following.value().tip.0)
            },
            Self::Cursor(_, _, from, to) => (from as u32, to as u32),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, slot: u32, custody: SlotCustody,
        invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.tips() == (slot, custody.0.write.value().successor)
        &&& match self {
            Self::Root(cas, entered, finished, _, _) => {
                let (prior, following) = cas.roots.unwrap();
                &&& entered.contains(invoked) && returned.contains(finished)
                &&& cas.roots.is_some()
                &&& cas.before.loc() == head.fast.tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
                &&& cas.event.success_order == Ordering::AcqRel
                &&& cas.event.failure_order == Some(Ordering::Acquire) && cas.event.weak == Some(false)
                &&& update_success(cas.before, cas.after, entered, finished,
                    prior.value().word, following.value().word, Ordering::AcqRel, cas.event)
                &&& prior.instance_id() == head.fast.tagged.record_log_id()
                &&& following.instance_id() == prior.instance_id()
                &&& prior.key() == cas.event.load_timestamp && following.key() == prior.key() + 1
                &&& cas.before.hist().is_max_timestamp(prior.key()) && cas.after.hist().is_max_timestamp(following.key())
                &&& prior.value().view == cas.event.load_message_view && following.value().view == cas.event.store_message_view
                &&& prior.value().tip.1 == Some(custody.0.publication())
            },
            Self::Cursor(id, step, from, to) => {
                &&& step.entered.contains(invoked) && returned.contains(step.returned)
                &&& step.updated(lifo.detached_epoch(head, id), from, to, Ordering::AcqRel)
                &&& step.event.failure_order == Some(Ordering::Acquire) && step.event.weak == Some(false)
                &&& (from >> 32) as u32 == (to >> 32) as u32
            },
        }
    }
}

pub(super) tracked struct AdmitOutcome<'a> {
    pub ghost trial: TrialRow,
    pub ghost admission_cas: Option<Success>,
    pub ghost candidate: Option<Candidate>,
    pub tracked loss: Option<super::super::cohort_admission::AdmissionLoss>,
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked removed: Option<SlotCustody>,
    pub ghost update: Option<PopUpdate>,
    pub tracked retained: Option<RetainedPop<'a>>,
}

pub(super) tracked struct RetryOutcome<'a> {
    pub ghost trial: TrialRow,
    pub ghost candidate: Option<Candidate>,
    pub tracked delay: Option<crate::pool::banked_lifo::cohort_admission::progress::Delay>,
    pub tracked removed: Option<SlotCustody>,
    pub ghost update: Option<PopUpdate>,
    pub tracked retained: Option<RetainedPop<'a>>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortPop {
    pub ghost journal: growth::PopJournal,
    pub ghost trials: Seq<TrialRow>,
    pub ghost admissions: Admissions,
    pub ghost immediate: Option<Candidate>,
    pub ghost installed: Option<Candidate>,
    pub ghost attempts: (Flights, Map<nat, CohortMessage>),
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked custody: Option<SlotCustody>,
    pub ghost update: Option<PopUpdate>,
}

impl CohortPop {
    pub(in crate::pool::banked_lifo) open spec fn progress(self, lifo: &BankedLifo, head: &LifoHead) -> bool {
        let won = self.update.is_some() && self.update.unwrap().comparison().is_some();
        let retries = super::super::cohort_admission::progress::retries(self.attempts.0);
        &&& self.journal.matches(lifo, self.trials)
        &&& won ==> {
            let update = self.update.unwrap();
            &&& update.capture().1 == self.trials
            &&& update.winner(self.trials.last(), update.capture().0)
        }
        &&& if self.update.is_none() {
            self.trials.len() == 0
        } else if self.update.unwrap().capture().0 {
            self.trials.len() == retries + 2
        } else {
            retries == 0 && self.trials.len() == 1
        }
        &&& head.has_admission(self.admissions, self.update.is_some())
        &&& self.immediate.is_some() ==> lifo.reserved_candidate(self.immediate.unwrap())
        &&& self.installed.is_some() == won
        &&& self.installed.is_some() ==> lifo.reserved_candidate(self.installed.unwrap())
        &&& lifo.bounds_delays(head, self.attempts,
            super::super::cohort_admission::progress::retries(self.attempts.0))
    }
}

} // verus!
