// verus: proven
//! The first publication of the fired flag and the sources read by its rechecks.

#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::ReleaseOwner;
use crate::sync::claim_cell::{FailedRead, RecordedSite, ReleaseSite, ReleasedMessage};
use crate::sync::{ClaimCell, ClaimGuard};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{
    EventKind, sequenced_before, sequenced_before_transitive,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Phase;
#[cfg(verus_keep_ghost)]
use super::ProtocolKey;
#[cfg(verus_keep_ghost)]
use super::fired_history::fire_history;
use super::progress::{Pending, Progress};
use super::{FireInvariant, IsThread, ProgressSeed};

verus! {

type RecheckResult = (
    bool, Ghost<Event>, Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>, Tracked<RecordedSite>,
);
type FireAttempt<'a, T> = (
    bool, Option<ClaimGuard<'a, T>>, Ghost<Event>, Ghost<Option<Event>>, Tracked<Option<FailedRead>>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<RecordedSite>,
);
type RetryResult<'a, T> = (
    bool, Option<ClaimGuard<'a, T>>, Ghost<Event>, Ghost<Event>, Ghost<Event>, Ghost<Option<Event>>, Tracked<Option<FailedRead>>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<ReleasedMessage>, Tracked<RecordedSite>,
);

pub(super) struct FiredFlag {
    atomic: PAtomicWeakBool,
    progress: Progress,
    #[allow(dead_code, reason = "the invariant is used only by Verus")]
    inv: Tracked<FireInvariant>,
}

impl FiredFlag {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0.loc() == self.loc()
        &&& self.ledger().wf()
        &&& self.ledger().namespace() == self.namespace()
        &&& self.ledger().key().initial == self.initial()
        &&& self.ledger().key().publication == self.inv@.constant().0
    }

    #[inline]
    pub(super) fn progress(&self) -> (progress: &Progress)
        requires self.wf(),
        ensures progress == self.ledger(), progress.wf(), progress.namespace() == self.namespace(),
        opens_invariants none
        no_unwind
    {
        &self.progress
    }

    pub closed spec fn ledger(&self) -> &Progress {
        &self.progress
    }

    pub(super) proof fn tracked_ledger(tracked &self) -> (tracked progress: &Progress)
        ensures progress == self.ledger(),
    {
        &self.progress
    }

    pub proof fn protocol_key_agrees(&self)
        requires self.wf(),
        ensures
            self.ledger().wf(),
            self.ledger().namespace() == self.namespace(),
            self.ledger().key().initial == self.initial(),
            self.ledger().key().publication.loc() == self.loc(),
            forall|view: ThreadView| #[trigger] self.ledger().key().timestamp(view) == self.timestamp(view),
    {}

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn initial(&self) -> nat {
        self.inv@.constant().1
    }

    pub closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.inv@.constant().0.get_timestamp(view)
    }

    pub proof fn timestamp_monotone(&self, before: ThreadView, after: ThreadView)
        requires
            after.contains(before),
            self.timestamp(before).is_some(),
        ensures
            self.timestamp(after).is_some(),
            self.timestamp(before).unwrap() <= self.timestamp(after).unwrap(),
    {
        self.inv@.constant().0.get_timestamp_monotonic(after, before);
    }

    #[inline]
    pub(super) const fn new<T>(
        _slot: &ClaimCell<T>,
        seed: Tracked<ProgressSeed>,
        Ghost(namespace): Ghost<int>,
    ) -> (flag: Self)
        requires _slot.wf(), forall|key: ProtocolKey| #[trigger] seed@.wf(key),
        ensures
            flag.wf(),
            flag.namespace() == namespace,
            flag.ledger().key().names(_slot),
            flag.ledger().id() == seed@.id(),
            flag.ledger().registry() == seed@.sites.id(),
            flag.ledger().occupant_owner() == seed@.occupancy.id(),
    {
        broadcast use group_view_history;
        let (atomic, Tracked(points_to), Tracked(view), Ghost(initial)) = PAtomicWeakBool::new(false);
        proof {
            let ghost history = points_to.hist();
            assert(history.get(initial) == Some((false, view@)));
            assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
                implies t == initial by {
                assert(history.get(t).is_some());
            }
        }
        let ghost key = ProtocolKey {
            publication: points_to, initial, slot: _slot.location(), slot_instance: _slot.proof_instance(),
        };
        let tracked inv = FireInvariant::new((points_to, initial), points_to, namespace);
        let progress = Progress::new(seed, Ghost(namespace), Ghost(key));
        FiredFlag { atomic, progress, inv: Tracked(inv) }
    }

    #[inline]
    pub(super) fn publish(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((already, publication, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            publication@.occurred(),
            publication@.thread() == thread@@,
            final(local).last() == Some(publication@),
            publication@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == publication@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), publication@,
                ),
            match publication@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.loc() && seq_cst
                    && self.timestamp(final(view)@).is_some()
                    && timestamp <= self.timestamp(final(view)@).unwrap()
                    && (!already ==> timestamp == self.initial() + 1)
                    && (already ==> self.initial() + 1 < timestamp),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let already;
        let publication;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let ghost before = points_to.hist();
            let (previous, Ghost(update), written, witness) = self.atomic.swap_sc_event(
                true, local, Tracked(view), Tracked(&mut points_to),
            );
            proof {
                let ghost source = update.load_timestamp;
                assert(fire_history(before, self.initial()));
                assert(before.get_value(source) == Some(previous));
                assert(before.get(source).is_some());
                assert(before.contains_timestamp(source));
                if previous {
                    assert(self.initial() < source);
                } else {
                    assert(source == self.initial());
                }
                self.inv@.constant().0.get_timestamp_loc(points_to, view@);
                let ghost after = points_to.hist();
                assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                    implies self.initial() <= t by {
                    if t != source + 1 {
                        assert(before.contains_timestamp(t));
                    }
                }
                assert forall|t: nat| #[trigger] after.get_value(t) == Some(false)
                    implies t == self.initial() by {
                    assert(t != source + 1);
                    assert(before.get_value(t) == Some(false));
                }
            }
            already = previous;
            publication = written;
            thread = witness;
        });
        (already, publication, thread)
    }

    #[inline]
    pub(super) fn recheck(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((fired, read, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            read@.occurred(),
            final(view)@.contains(old(view)@),
            read@.thread() == thread@@,
            final(local).last() == Some(read@),
            read@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == read@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), read@,
                ),
            match read@.kind() {
                EventKind::Load { location, source } =>
                    location == self.loc() && (fired == (self.initial() < source))
                    && (self.timestamp(old(view)@).is_some() ==> self.timestamp(old(view)@).unwrap() <= source),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let fired;
        let read;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let ghost before = view@;
            let (value, Ghost(load), observed, witness) = self.atomic.load_sc_event(
                local, Tracked(view), Tracked(&points_to),
            );
            proof {
                self.inv@.constant().0.get_timestamp_loc(points_to, before);
                let ghost history = points_to.hist();
                assert(fire_history(history, self.initial()));
                assert(history.get_value(load.timestamp) == Some(value));
                assert(history.get(load.timestamp).is_some());
                assert(history.contains_timestamp(load.timestamp));
                if value {
                    assert(self.initial() < load.timestamp);
                } else {
                    assert(load.timestamp == self.initial());
                }
            }
            fired = value;
            read = observed;
            thread = witness;
        });
        (fired, read, thread)
    }

    #[inline]
    pub(super) fn recheck_after_releasing<T>(
        &self,
        slot: ClaimGuard<'_, T>,
        local: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        Tracked(site): Tracked<ReleaseSite>,
    ) -> ((fired, unlock, fence, read, witness, view, message, recorded): RecheckResult)
        requires
            self.wf(),
            slot.active(),
            slot.custody_matches(),
            slot.ready(initial_view@),
            slot.cell().valid(*slot.payload_value()),
            slot.cell().valid_site(ReleaseOwner::registration(site.site.element()), Some(site)),
            slot.cell().valid_release(*slot.payload_value(), Some(ReleaseOwner::registration(site.site.element()))),
        ensures
            slot.cell().witnesses_release(message@, unlock@),
            message@.element().owner == ReleaseOwner::registration(site.site.element()),
            Some(recorded@.instance_id()) == slot.cell().registry(),
            recorded@.element() == (site.site.element(), Some(message@.element())),
            message@.element().acquired == (slot.claim_timestamp(), slot.claim_view()),
            unlock@.occurred(),
            fence@.occurred(),
            read@.occurred(),
            read@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == read@.execution(),
            read@.thread() == witness@@,
            fence@.kind() == EventKind::Fence,
            sequenced_before(unlock@, fence@),
            sequenced_before(fence@, read@),
            final(local).last() == Some(read@),
            match unlock@.kind() {
                EventKind::Write { location, seq_cst, timestamp } =>
                    !seq_cst && location == slot.cell().location()
                    && slot.cell().timestamp(view@@).is_some()
                    && timestamp <= slot.cell().timestamp(view@@).unwrap(),
                _ => false,
            },
            match read@.kind() {
                EventKind::Load { location, source } =>
                    location == self.loc() && (fired == (self.initial() < source))
                    && (self.timestamp(slot.claim_view()).is_some() ==> self.timestamp(slot.claim_view()).unwrap() <= source),
                _ => false,
            },
        opens_invariants [slot.cell().namespace(), self.namespace()]
        no_unwind
    {
        let ghost cell = slot.cell();
        let ghost claim_view = slot.claim_view();
        let ghost owner = ReleaseOwner::registration(site.site.element());
        let (unlock, fence, _fencing, Tracked(mut view), message, Tracked(recorded)) =
            slot.release_seq_cst_with_view(local, Tracked(initial_view), Ghost(owner), Tracked(Some(site)));
        let ghost released_at = view@;
        proof {
            if self.timestamp(claim_view).is_some() {
                ThreadView::contains_trans(released_at, initial_view@, claim_view);
                self.timestamp_monotone(claim_view, released_at);
            }
        }
        let (fired, read, _rechecking) = self.recheck(local, Tracked(&mut view));
        proof {
            _fencing.get().agrees(_rechecking.get());
            cell.timestamp_monotone(released_at, view@);
        }
        (fired, unlock, fence, read, _rechecking, Tracked(view), message, Tracked(recorded.tracked_unwrap()))
    }

    #[inline]
    pub(super) fn publish_and_claim<'a, T>(
        &self,
        slot: &'a ClaimCell<T>,
        local: &mut LocalOrder,
    ) -> ((already, guard, publication, attempted, failed, final_view, ticket, recorded): FireAttempt<'a, T>)
        requires
            self.wf(),
            slot.wf(),
        ensures
            self.ledger().owns(ticket@),
            ticket@.callbacks().is_empty(),
            recorded@.instance_id() == self.ledger().registry(),
            recorded@.element() == (ticket@.element().0, None),
            ticket@.element().1 == if already { Phase::Publishing } else { Phase::Claiming },
            publication@.occurred(),
            publication@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            already ==> guard.is_none() && attempted@.is_none() && failed@.is_none(),
            !already ==> {
                &&& attempted@.is_some()
                &&& attempted@.unwrap().occurred()
                &&& attempted@.unwrap().execution() == publication@.execution()
                &&& publication@.kind() == (EventKind::Write {
                    location: self.loc(), timestamp: self.initial() + 1, seq_cst: true,
                })
                &&& sequenced_before(publication@, attempted@.unwrap())
                &&& guard.is_some() ==> {
                    &&& guard.unwrap().active()
                    &&& guard.unwrap().custody_matches()
                    &&& guard.unwrap().ready(final_view@@)
                    &&& guard.unwrap().cell() == slot
                    &&& slot.valid(*guard.unwrap().payload_value())
                    &&& self.timestamp(guard.unwrap().claim_view()).is_some()
                    &&& self.initial() < self.timestamp(guard.unwrap().claim_view()).unwrap()
                }
                &&& guard.is_none() == failed@.is_some()
                &&& failed@.is_some() ==> slot.witnesses_failure(failed@.unwrap(), attempted@.unwrap())
                &&& guard.is_none() ==> match attempted@.unwrap().kind() {
                    EventKind::FailedCas { location, .. } => location == slot.location(),
                    _ => false,
                }
            },
        opens_invariants [self.namespace(), slot.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let (ticket, recorded) = self.progress().begin_fire();
        let tracked mut view = ViewSeen::new();
        let (already, publication, _publisher) = self.publish(local, Tracked(&mut view));
        if already {
            return (already, None, publication, Ghost(None), Tracked(None), Tracked(view), ticket, recorded);
        }
        let ticket = self.progress().advance(ticket, Ghost(Phase::Claiming));
        let ghost published_view = view@;
        let (guard, _claim, _claimer, failed) = slot.try_claim_event(local, Tracked(&mut view));
        proof {
            _publisher.get().agrees(_claimer.get());
            if guard.is_some() {
                let acquired = guard.unwrap().claim_view();
                assert(acquired.contains(published_view));
                self.inv@.constant().0.get_timestamp_monotonic(acquired, published_view);
            }
        }
        (already, guard, publication, Ghost(Some(_claim@)), failed, Tracked(view), ticket, recorded)
    }

    #[inline]
    pub(super) fn recheck_and_retry<'a, T>(
        &self,
        slot: &'a ClaimCell<T>,
        guard: ClaimGuard<'a, T>,
        local: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        ticket: Tracked<Pending>,
        site: Tracked<ReleaseSite>,
    ) -> ((fired, claimed, unlock, fence, read, retry, failed, final_view, pending, message, recorded): RetryResult<'a, T>)
        requires
            self.wf(),
            slot.wf(),
            guard.active(),
            guard.custody_matches(),
            guard.ready(initial_view@),
            guard.cell() == slot,
            slot.valid(*guard.payload_value()),
            site@.site.element() == ticket@.element().0,
            slot.valid_site(ReleaseOwner::registration(ticket@.element().0), Some(site@)),
            slot.valid_release(*guard.payload_value(), Some(ReleaseOwner::registration(ticket@.element().0))),
            self.ledger().owns(ticket@),
            ticket@.element().1 == Phase::Rechecking,
        ensures
            self.ledger().owns(pending@),
            pending@.element().0 == ticket@.element().0,
            pending@.callbacks() == ticket@.callbacks(),
            pending@.element().1 == if fired { Phase::Retrying } else { Phase::Rechecking },
            slot.witnesses_release(message@, unlock@),
            message@.element().owner == ReleaseOwner::registration(ticket@.element().0),
            Some(recorded@.instance_id()) == slot.registry(),
            recorded@.element() == (ticket@.element().0, Some(message@.element())),
            message@.element().acquired == (guard.claim_timestamp(), guard.claim_view()),
            unlock@.occurred(),
            fence@.occurred(),
            read@.occurred(),
            read@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            unlock@.execution() == fence@.execution(),
            fence@.execution() == read@.execution(),
            fence@.kind() == EventKind::Fence,
            sequenced_before(unlock@, fence@),
            sequenced_before(fence@, read@),
            match unlock@.kind() {
                EventKind::Write { location, seq_cst, .. } => !seq_cst && location == slot.location(),
                _ => false,
            },
            match read@.kind() {
                EventKind::Load { location, source } =>
                    location == self.loc() && (fired == (self.initial() < source))
                    && (self.timestamp(guard.claim_view()).is_some() ==> self.timestamp(guard.claim_view()).unwrap() <= source),
                _ => false,
            },
            self.timestamp(guard.claim_view()).is_some()
                && self.initial() < self.timestamp(guard.claim_view()).unwrap() ==> fired,
            !fired ==> claimed.is_none() && retry@.is_none() && failed@.is_none(),
            fired ==> {
                &&& retry@.is_some()
                &&& retry@.unwrap().occurred()
                &&& retry@.unwrap().execution() == fence@.execution()
                &&& sequenced_before(fence@, retry@.unwrap())
                &&& claimed.is_some() ==> {
                    &&& claimed.unwrap().active()
                    &&& claimed.unwrap().custody_matches()
                    &&& claimed.unwrap().ready(final_view@@)
                    &&& claimed.unwrap().cell() == slot
                    &&& slot.valid(*claimed.unwrap().payload_value())
                    &&& retry@.unwrap().kind() == (EventKind::Write {
                        location: slot.location(), timestamp: claimed.unwrap().claim_timestamp(), seq_cst: true,
                    })
                    &&& match unlock@.kind() {
                        EventKind::Write { timestamp, .. } => timestamp < claimed.unwrap().claim_timestamp(),
                        _ => false,
                    }
                }
                &&& claimed.is_none() == failed@.is_some()
                &&& failed@.is_some() ==> slot.witnesses_failure(failed@.unwrap(), retry@.unwrap())
                &&& claimed.is_none() ==> match retry@.unwrap().kind() {
                    EventKind::FailedCas { location, .. } => location == slot.location(),
                    _ => false,
                }
            },
        opens_invariants [self.namespace(), slot.namespace()]
        no_unwind
    {
        proof {
            if self.timestamp(guard.claim_view()).is_some() {
                self.timestamp_monotone(guard.claim_view(), initial_view@);
            }
        }
        let (fired, unlock, fence, read, _rechecking, Tracked(mut view), message, recorded) = self.recheck_after_releasing(
            guard, local, Tracked(initial_view), site,
        );
        if !fired {
            return (fired, None, unlock, fence, read, Ghost(None), Tracked(None), Tracked(view), ticket, message, recorded);
        }
        let ticket = self.progress().advance(ticket, Ghost(Phase::Retrying));
        let ghost retry_view = view@;
        let (claimed, _attempt, _claiming, failed) = slot.try_claim_event(local, Tracked(&mut view));
        proof {
            _rechecking.get().agrees(_claiming.get());
            assert(sequenced_before(read@, _attempt@));
            assert(_attempt@.execution() == fence@.execution());
            sequenced_before_transitive(fence@, read@, _attempt@);
            if claimed.is_some() {
                assert(slot.timestamp(retry_view).is_some());
                assert(slot.timestamp(retry_view).unwrap() < claimed.unwrap().claim_timestamp());
                if let EventKind::Write { timestamp, .. } = unlock@.kind() {
                    assert(timestamp <= slot.timestamp(retry_view).unwrap());
                    assert(timestamp < claimed.unwrap().claim_timestamp());
                }
            }
        }
        (fired, claimed, unlock, fence, read, Ghost(Some(_attempt@)), failed, Tracked(view), ticket, message, recorded)
    }

    #[inline]
    pub(super) fn hint(&self) -> bool
        requires self.wf(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let fired;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let (value, _) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&points_to));
            fired = value;
        });
        fired
    }
}

} // verus!
