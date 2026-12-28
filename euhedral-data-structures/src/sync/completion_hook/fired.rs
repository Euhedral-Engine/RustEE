// verus: proven
//! The first publication of the fired flag and the sources read by its rechecks.

#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::ReleaseOwner;
use crate::sync::claim_cell::{
    ClaimCursor, FailedRead, RecordedSite, ReleaseSite, ReleasedMessage, Visit,
};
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
use super::ProtocolKey;
#[cfg(verus_keep_ghost)]
use super::fired_history::fire_history;
use super::progress::{
    Call, Pending, Progress, Publication, PublishPermit, SharedMode, UnsharedMode,
};
#[cfg(verus_keep_ghost)]
use super::{CallState, Phase};
use super::{FireInvariant, FirstClaim, IsThread, ProgressSeed};

verus! {

/// A registration can carry the slot's ordered cursor while publication is still exclusive.
pub(super) type Access<'a, T> = (ViewSeen, Option<ClaimCursor<T>>, Option<&'a UnsharedMode>);

pub(super) open spec fn permitted<T>(fired: &FiredFlag, slot: &ClaimCell<T>, access: Access<'_, T>) -> bool {
    &&& slot.permits(access.1, access.0@)
    &&& access.1.is_some() ==> access.2.is_some() && access.2.unwrap().instance_id() == fired.ledger().id()
}

pub(super) open spec fn writing<T>(
    fired: &FiredFlag, slot: &ClaimCell<T>, access: Access<'_, T>, claim: nat,
) -> bool {
    &&& slot.returning(access.1, claim)
    &&& access.1.is_none() ==> slot.shared_access()
    &&& access.1.is_some() ==> access.2.is_some() && access.2.unwrap().instance_id() == fired.ledger().id()
}

pub(super) open spec fn contents<T>(access: Access<'_, T>) -> T {
    access.1.unwrap()@.unwrap().1.unwrap().0@
}

type RecheckResult = (
    bool, Ghost<Event>, Ghost<Event>, Ghost<Event>, Tracked<IsThread>, Tracked<ViewSeen>, Tracked<ReleasedMessage>, Tracked<RecordedSite>,
    Tracked<Option<FirstClaim>>,
);
type FireAttempt<'a, T> = (
    bool, Option<ClaimGuard<'a, T>>, Tracked<Publication>, Ghost<Option<Event>>, Tracked<Option<FailedRead>>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<RecordedSite>,
    Tracked<FirstClaim>,
);
type FirstFireAttempt<'a, T> = (
    Option<ClaimGuard<'a, T>>, Tracked<Publication>, Ghost<Event>, Tracked<Option<FailedRead>>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<RecordedSite>,
    Tracked<FirstClaim>,
);
type RetryResult<'a, T> = (
    bool, Option<ClaimGuard<'a, T>>, Ghost<Event>, Ghost<Event>, Ghost<Event>, Ghost<Option<Event>>, Tracked<Option<FailedRead>>, Tracked<ViewSeen>, Tracked<Pending>, Tracked<ReleasedMessage>, Tracked<RecordedSite>,
    Tracked<Option<FirstClaim>>,
);

pub(super) struct FiredFlag {
    atomic: PAtomicWeakBool,
    progress: Progress,
    #[allow(dead_code, reason = "the invariant is used only by Verus")]
    inv: Tracked<FireInvariant>,
}

impl FiredFlag {
    pub closed spec fn base_wf(&self) -> bool {
        &&& self.inv@.constant().0.loc() == self.loc()
        &&& self.ledger().base_wf()
        &&& self.ledger().namespace() == self.namespace()
        &&& self.ledger().key().initial == self.initial()
        &&& self.ledger().key().publication == self.inv@.constant().0
        &&& self.inv@.constant().2 == self.ledger().id()
    }

    pub open spec fn wf(&self) -> bool {
        self.base_wf() && self.ledger().is_shared()
    }

    #[inline]
    pub(super) fn progress(&self) -> (progress: &Progress)
        requires self.base_wf(),
        ensures
            progress == self.ledger(),
            progress.base_wf(),
            progress.is_shared() == self.ledger().is_shared(),
            progress.namespace() == self.namespace(),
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
        requires self.base_wf(),
        ensures
            self.ledger().base_wf(),
            self.ledger().is_shared() == self.wf(),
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

    /// The swap advances the publisher's view past every write it had already seen.
    pub(super) open spec fn advances_publication(
        &self, write: Publication, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.timestamp(after).is_some()
        &&& match write.value().kind() {
            EventKind::Write { timestamp, .. } => {
                &&& timestamp <= self.timestamp(after).unwrap()
                &&& self.timestamp(before).is_some() ==> self.timestamp(before).unwrap() < timestamp
            },
            _ => false,
        }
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
    pub(super) const fn new_unshared<T>(
        _slot: &ClaimCell<T>,
        seed: Tracked<ProgressSeed>,
        Ghost(namespace): Ghost<int>,
    ) -> ((flag, unshared): (Self, Tracked<UnsharedMode>))
        requires _slot.intact(), forall|key: ProtocolKey| #[trigger] seed@.wf(key),
        ensures
            flag.base_wf(),
            !flag.ledger().is_shared(),
            unshared@.instance_id() == flag.ledger().id(),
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
            assert forall|t: nat| #[trigger] history.contains_timestamp(t) implies t == initial by {
                assert(history.get(t).is_some());
            }
        }
        let ghost key = ProtocolKey {
            publication: points_to, initial, slot: _slot.location(), slot_instance: _slot.proof_instance(),
        };
        let (progress, Tracked(gate), unshared) = Progress::new_unshared(seed, Ghost(namespace), Ghost(key));
        let tracked inv = FireInvariant::new(
            (points_to, initial, progress.id()), (points_to, (Some(gate), None)), namespace,
        );
        (FiredFlag { atomic, progress, inv: Tracked(inv) }, unshared)
    }

    #[inline(always)]
    pub(super) const fn share(self, Tracked(unshared): Tracked<UnsharedMode>) -> (flag: Self)
        requires self.base_wf(), unshared.instance_id() == self.ledger().id(),
        ensures
            flag.wf(),
            flag.loc() == self.loc(),
            flag.initial() == self.initial(),
            flag.namespace() == self.namespace(),
            flag.ledger().id() == self.ledger().id(),
            flag.ledger().key() == self.ledger().key(),
            flag.ledger().registry() == self.ledger().registry(),
            flag.ledger().occupant_owner() == self.ledger().occupant_owner(),
            forall|view: ThreadView| #[trigger] flag.timestamp(view) == self.timestamp(view),
        opens_invariants none
        no_unwind
    {
        FiredFlag {
            atomic: self.atomic,
            progress: self.progress.share(Tracked(unshared)),
            inv: self.inv,
        }
    }

    #[inline(always)]
    #[allow(dead_code, reason = "used by UnsharedHook in Verus builds")]
    pub(super) fn install_shared(&mut self, Tracked(shared): Tracked<SharedMode>)
        requires old(self).base_wf(), shared.instance_id() == old(self).ledger().id(),
        ensures
            final(self).wf(),
            final(self).loc() == old(self).loc(),
            final(self).initial() == old(self).initial(),
            final(self).namespace() == old(self).namespace(),
            final(self).ledger().id() == old(self).ledger().id(),
            final(self).ledger().key() == old(self).ledger().key(),
            final(self).ledger().registry() == old(self).ledger().registry(),
            final(self).ledger().occupant_owner() == old(self).ledger().occupant_owner(),
            forall|view: ThreadView| #[trigger] final(self).timestamp(view) == old(self).timestamp(view),
            forall|ticket: Pending| #[trigger] final(self).ledger().owns(ticket) == old(self).ledger().owns(ticket),
            forall|call: Call, state: CallState| #[trigger] final(self).ledger().call_is(call, state) == old(self).ledger().call_is(call, state),
        opens_invariants none
        no_unwind
    {
        self.progress.install_shared(Tracked(shared));
    }

    #[inline]
    pub(super) const fn new<T>(
        _slot: &ClaimCell<T>,
        seed: Tracked<ProgressSeed>,
        Ghost(namespace): Ghost<int>,
    ) -> (flag: Self)
        requires _slot.intact(), forall|key: ProtocolKey| #[trigger] seed@.wf(key),
        ensures
            flag.wf(),
            flag.namespace() == namespace,
            flag.ledger().key().names(_slot),
            flag.ledger().id() == seed@.id(),
            flag.ledger().registry() == seed@.sites.id(),
            flag.ledger().occupant_owner() == seed@.occupancy.id(),
    {
        let (flag, unshared) = Self::new_unshared(_slot, seed, Ghost(namespace));
        flag.share(unshared)
    }

    #[inline]
    #[allow(dead_code, reason = "used by UnsharedHook in Verus builds")]
    pub(super) fn publish_first(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(ticket): Tracked<&Pending>,
        Tracked(permit): Tracked<PublishPermit>,
        Tracked(unshared): Tracked<UnsharedMode>,
    ) -> ((publication, thread, claim, shared): (Tracked<Publication>, Tracked<IsThread>, Tracked<FirstClaim>, Tracked<SharedMode>))
        requires
            self.base_wf(),
            self.ledger().owns(*ticket),
            ticket.element().1 == Phase::Publishing,
            permit.instance_id() == self.ledger().id(),
            permit.element() == ticket.element().0,
            unshared.instance_id() == self.ledger().id(),
        ensures
            final(view)@.contains(old(view)@),
            shared@.instance_id() == self.ledger().id(),
            claim@.instance_id() == self.ledger().id(),
            claim@.value() == ticket.element().0,
            publication@.instance_id() == self.ledger().id(),
            publication@.key() == ticket.element().0,
            self.advances_publication(publication@, old(view)@, final(view)@),
            publication@.value().occurred(),
            publication@.value().thread() == thread@@,
            final(local).last() == Some(publication@.value()),
            publication@.value().execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == publication@.value().thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), publication@.value(),
                ),
            publication@.value().kind() == (EventKind::Write {
                location: self.loc(), timestamp: self.initial() + 1, seq_cst: true,
            }),
            self.timestamp(final(view)@).is_some(),
            self.initial() + 1 <= self.timestamp(final(view)@).unwrap(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let tracked publication;
        let thread;
        let tracked claim;
        let tracked shared;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0.hist();
            proof {
                if state.1.1.is_some() {
                    self.tracked_ledger().unshared_excludes_first_claim(&unshared, state.1.1.tracked_borrow());
                }
                assert(state.1.1.is_none());
                assert(state.1.0.is_some());
                self.inv@.constant().0.get_timestamp_loc(state.0, view@);
            }
            let (_previous, Ghost(update), Ghost(written), witness) = self.atomic.swap_sc_event(
                true, local, Tracked(view), Tracked(&mut state.0),
            );
            proof {
                let ghost source = update.load_timestamp;
                assert(before.get_value(source) == Some(_previous));
                assert(before.get(source).is_some());
                assert(before.contains_timestamp(source));
                assert(source == self.initial());
                assert(!_previous);
                assert(!before.contains_timestamp(source + 1));
                self.inv@.constant().0.get_timestamp_loc(state.0, view@);
                let ghost after = state.0.hist();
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
                assert(after.contains_timestamp(self.initial() + 1));
                let tracked (first, recorded, shared_mode) = self.tracked_ledger().record_first_publication(
                    ticket, permit, written, state.1.0.tracked_unwrap(), unshared,
                );
                claim = first;
                publication = recorded;
                shared = shared_mode;
                state.1 = (None, Some(first));
            }
            thread = witness;
        });
        (Tracked(publication), thread, Tracked(claim), Tracked(shared))
    }

    #[inline]
    pub(super) fn publish(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(ticket): Tracked<&Pending>,
        Tracked(permit): Tracked<PublishPermit>,
    ) -> ((already, publication, thread, claim): (bool, Tracked<Publication>, Tracked<IsThread>, Tracked<FirstClaim>))
        requires
            self.wf(),
            self.ledger().owns(*ticket),
            ticket.element().1 == Phase::Publishing,
            permit.instance_id() == self.ledger().id(),
            permit.element() == ticket.element().0,
        ensures
            claim@.instance_id() == self.ledger().id(),
            (claim@.value() == ticket.element().0) == !already,
            publication@.instance_id() == self.ledger().id(),
            publication@.key() == ticket.element().0,
            self.advances_publication(publication@, old(view)@, final(view)@),
            publication@.value().occurred(),
            publication@.value().thread() == thread@@,
            final(local).last() == Some(publication@.value()),
            publication@.value().execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == publication@.value().thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), publication@.value(),
                ),
            match publication@.value().kind() {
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
        let tracked publication;
        let thread;
        let tracked claim;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0.hist();
            proof { self.inv@.constant().0.get_timestamp_loc(state.0, view@); }
            let (previous, Ghost(update), Ghost(written), witness) = self.atomic.swap_sc_event(
                true, local, Tracked(view), Tracked(&mut state.0),
            );
            proof {
                let ghost source = update.load_timestamp;
                assert(fire_history(before, self.initial()));
                assert(before.get_value(source) == Some(previous));
                assert(before.get(source).is_some());
                assert(before.contains_timestamp(source));
                assert(!before.contains_timestamp(source + 1));
                if previous {
                    assert(self.initial() < source);
                } else {
                    assert(source == self.initial());
                }
                self.inv@.constant().0.get_timestamp_loc(state.0, view@);
                let ghost after = state.0.hist();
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
                if previous {
                    assert(state.1.0.is_none());
                } else {
                    assert(state.1.1.is_none());
                    assert(after.contains_timestamp(self.initial() + 1));
                }
                let tracked (first, recorded) = self.tracked_ledger().record_publication(
                    ticket, permit, written, state.1.0, state.1.1,
                );
                claim = first;
                publication = recorded;
                state.1 = (None, Some(first));
            }
            already = previous;
            thread = witness;
        });
        (already, Tracked(publication), thread, Tracked(claim))
    }

    #[inline]
    pub(super) fn recheck(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((fired, read, thread, claim): (bool, Ghost<Event>, Tracked<IsThread>, Tracked<Option<FirstClaim>>))
        requires self.base_wf(),
        ensures
            claim@.is_some() == fired,
            fired ==> claim@.unwrap().instance_id() == self.ledger().id(),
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
        let tracked claim;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = view@;
            let (value, Ghost(load), observed, witness) = self.atomic.load_sc_event(
                local, Tracked(view), Tracked(&state.0),
            );
            proof {
                self.inv@.constant().0.get_timestamp_loc(state.0, before);
                let ghost history = state.0.hist();
                assert(fire_history(history, self.initial()));
                assert(history.get_value(load.timestamp) == Some(value));
                assert(history.get(load.timestamp).is_some());
                assert(history.contains_timestamp(load.timestamp));
                if value {
                    assert(self.initial() < load.timestamp);
                    assert(state.1.0.is_none());
                    claim = Some(*state.1.1.tracked_borrow());
                } else {
                    assert(load.timestamp == self.initial());
                    claim = None;
                }
            }
            fired = value;
            read = observed;
            thread = witness;
        });
        (fired, read, thread, Tracked(claim))
    }

    #[inline]
    pub(super) fn recheck_after_releasing<T>(
        &self,
        slot: ClaimGuard<'_, T>,
        local: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        Tracked(site): Tracked<ReleaseSite>,
        visit: Tracked<&mut Visit>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
    ) -> ((fired, unlock, fence, read, witness, view, message, recorded, claim): RecheckResult)
        requires
            self.base_wf(),
            slot.active(),
            slot.cell().returning(*old(cursor), slot.claim_timestamp()),
            slot.custody_matches(),
            slot.ready(initial_view@),
            slot.cell().valid(*slot.payload_value()),
            slot.cell().valid_site(ReleaseOwner::registration(site.site.element()), Some(site)),
            slot.cell().valid_release(*slot.payload_value(), Some(ReleaseOwner::registration(site.site.element()))),
        ensures
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& slot.cell().ready(final(cursor).unwrap(), view@@)
                &&& final(cursor).unwrap()@.unwrap().1.unwrap().0@ == *slot.payload_value()
            },
            claim@.is_some() == fired,
            fired ==> claim@.unwrap().instance_id() == self.ledger().id(),
            slot.cell().lends(final(visit@)@),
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
        let (unlock, fence, _fencing, Tracked(mut view), message, Tracked(recorded), _) =
            slot.release_seq_cst_with_view(local, Tracked(initial_view), Ghost(owner), Tracked(Some(site)), visit, Tracked(&mut *cursor));
        let ghost released_at = view@;
        proof {
            if self.timestamp(claim_view).is_some() {
                ThreadView::contains_trans(released_at, initial_view@, claim_view);
                self.timestamp_monotone(claim_view, released_at);
            }
        }
        let (fired, read, _rechecking, Tracked(claim)) = self.recheck(local, Tracked(&mut view));
        proof {
            _fencing.get().agrees(_rechecking.get());
            cell.timestamp_monotone(released_at, view@);
            if cursor.is_some() { cell.preserve_ready(*cursor, released_at, view@); }
        }
        (fired, unlock, fence, read, _rechecking, Tracked(view), message, Tracked(recorded.tracked_unwrap()), Tracked(claim))
    }

    #[inline]
    pub(super) fn publish_and_claim<'a, T>(
        &self,
        slot: &'a ClaimCell<T>,
        local: &mut LocalOrder,
        Tracked(call): Tracked<&mut Call>,
        Tracked(publisher): Tracked<&mut ViewSeen>,
    ) -> ((already, guard, publication, attempted, failed, final_view, ticket, recorded, claim): FireAttempt<'a, T>)
        requires
            self.wf(),
            slot.intact(), slot.shared_access(),
            slot.occupant_owner() == Some(self.ledger().occupant_owner()),
            self.ledger().call_is(*old(call), CallState::idle()),
        ensures
            self.ledger().call_is(*final(call), CallState::busy(ticket@.element().0)),
            claim@.instance_id() == self.ledger().id(),
            (claim@.value() == ticket@.element().0) == !already,
            publication@.instance_id() == self.ledger().id(),
            publication@.key() == ticket@.element().0,
            self.advances_publication(publication@, old(publisher)@, final(publisher)@),
            self.ledger().owns(ticket@),
            ticket@.callbacks().is_empty(),
            ticket@.ran().is_empty(),
            ticket@.visit@.is_some() == guard.is_none(),
            recorded@.instance_id() == self.ledger().registry(),
            recorded@.element() == (ticket@.element().0, None),
            ticket@.element().1 == if already { Phase::Publishing } else { Phase::Claiming },
            publication@.value().occurred(),
            publication@.value().execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            already ==> guard.is_none() && attempted@.is_none() && failed@.is_none(),
            already ==> match publication@.value().kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.loc() && seq_cst && self.initial() + 1 < timestamp,
                _ => false,
            },
            !already ==> {
                &&& attempted@.is_some()
                &&& attempted@.unwrap().occurred()
                &&& attempted@.unwrap().execution() == publication@.value().execution()
                &&& publication@.value().kind() == (EventKind::Write {
                    location: self.loc(), timestamp: self.initial() + 1, seq_cst: true,
                })
                &&& sequenced_before(publication@.value(), attempted@.unwrap())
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
        let (ticket, recorded, permit) = self.progress().begin_fire(Tracked(call));
        let (already, publication, _publisher, claim) = self.publish(local, Tracked(&mut *publisher), Tracked(ticket.borrow()), permit);
        let tracked mut view = *publisher;
        if already {
            return (already, None, publication, Ghost(None), Tracked(None), Tracked(view), ticket, recorded, claim);
        }
        let Tracked(mut ticket) = self.progress().advance(ticket, Ghost(Phase::Claiming));
        let ghost published_view = view@;
        let ghost entered = ticket;
        proof { self.ledger().visit_custody(entered, entered.visit); }
        let (guard, _claim, _claimer, failed) = slot.try_claim_visiting(local, Tracked(&mut view), Tracked(&mut ticket.visit), Tracked(&mut None), Tracked(None));
        proof {
            self.ledger().visit_custody(entered, ticket.visit);
            _publisher.get().agrees(_claimer.get());
            if guard.is_some() {
                let acquired = guard.unwrap().claim_view();
                assert(acquired.contains(published_view));
                self.inv@.constant().0.get_timestamp_monotonic(acquired, published_view);
            }
        }
        (already, guard, publication, Ghost(Some(_claim@)), failed, Tracked(view), Tracked(ticket), recorded, claim)
    }

    #[inline]
    #[allow(dead_code, reason = "used by UnsharedHook in Verus builds")]
    pub(super) fn publish_first_and_claim<'a, T>(
        &mut self,
        slot: &'a ClaimCell<T>,
        local: &mut LocalOrder,
        Tracked(call): Tracked<&mut Call>,
        Tracked(publisher): Tracked<&mut ViewSeen>,
        Tracked(unshared): Tracked<UnsharedMode>,
        Tracked(cursor): Tracked<&mut Option<ClaimCursor<T>>>,
    ) -> ((guard, publication, attempted, failed, final_view, ticket, recorded, claim): FirstFireAttempt<'a, T>)
        requires
            old(self).base_wf(),
            slot.intact(), slot.permits(*old(cursor), old(publisher)@),
            slot.occupant_owner() == Some(old(self).ledger().occupant_owner()),
            old(self).ledger().call_is(*old(call), CallState::idle()),
            unshared.instance_id() == old(self).ledger().id(),
        ensures
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> {
                &&& guard.is_some()
                &&& *guard.unwrap().payload_value() == old(cursor).unwrap()@.unwrap().1.unwrap().0@
                &&& final(cursor).unwrap().id() == slot.cursor_id()
            },
            final(self).wf(),
            final(self).loc() == old(self).loc(),
            final(self).initial() == old(self).initial(),
            final(self).namespace() == old(self).namespace(),
            final(self).ledger().id() == old(self).ledger().id(),
            final(self).ledger().key() == old(self).ledger().key(),
            final(self).ledger().registry() == old(self).ledger().registry(),
            final(self).ledger().occupant_owner() == old(self).ledger().occupant_owner(),
            forall|view: ThreadView| #[trigger] final(self).timestamp(view) == old(self).timestamp(view),
            final(self).ledger().call_is(*final(call), CallState::busy(ticket@.element().0)),
            claim@.instance_id() == final(self).ledger().id(),
            claim@.value() == ticket@.element().0,
            publication@.instance_id() == final(self).ledger().id(),
            publication@.key() == ticket@.element().0,
            final(self).advances_publication(publication@, old(publisher)@, final(publisher)@),
            final(self).ledger().owns(ticket@),
            ticket@.callbacks().is_empty(),
            ticket@.ran().is_empty(),
            ticket@.visit@.is_some() == guard.is_none(),
            recorded@.instance_id() == final(self).ledger().registry(),
            recorded@.element() == (ticket@.element().0, None),
            ticket@.element().1 == Phase::Claiming,
            publication@.value().occurred(),
            publication@.value().execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            attempted@.occurred(),
            attempted@.execution() == publication@.value().execution(),
            publication@.value().kind() == (EventKind::Write {
                location: final(self).loc(), timestamp: final(self).initial() + 1, seq_cst: true,
            }),
            sequenced_before(publication@.value(), attempted@),
            guard.is_some() ==> {
                &&& guard.unwrap().active()
                &&& guard.unwrap().custody_matches()
                &&& guard.unwrap().ready(final_view@@)
                &&& guard.unwrap().cell() == slot
                &&& slot.valid(*guard.unwrap().payload_value())
                &&& final(self).timestamp(guard.unwrap().claim_view()).is_some()
                &&& final(self).initial() < final(self).timestamp(guard.unwrap().claim_view()).unwrap()
            },
            guard.is_none() == failed@.is_some(),
            failed@.is_some() ==> slot.witnesses_failure(failed@.unwrap(), attempted@),
            guard.is_none() ==> match attempted@.kind() {
                EventKind::FailedCas { location, .. } => location == slot.location(),
                _ => false,
            },
        opens_invariants [old(self).namespace(), slot.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let ghost before = publisher@;
        let (ticket, recorded, permit) = self.progress().begin_first_fire(Tracked(call), Tracked(&unshared));
        let (publication, _publisher, claim, shared) =
            self.publish_first(local, Tracked(&mut *publisher), Tracked(ticket.borrow()), permit, Tracked(unshared));
        self.install_shared(shared);
        proof { slot.preserve_ready(*cursor, before, publisher@); }
        let tracked mut view = *publisher;
        let Tracked(mut ticket) = self.progress().advance(ticket, Ghost(Phase::Claiming));
        let ghost published_view = view@;
        let ghost entered = ticket;
        proof { self.ledger().visit_custody(entered, entered.visit); }
        let (guard, _claim, _claimer, failed) = slot.try_claim_visiting(local, Tracked(&mut view), Tracked(&mut ticket.visit), Tracked(cursor), Tracked(None));
        proof {
            self.ledger().visit_custody(entered, ticket.visit);
            _publisher.get().agrees(_claimer.get());
            if guard.is_some() {
                let acquired = guard.unwrap().claim_view();
                assert(acquired.contains(published_view));
                self.inv@.constant().0.get_timestamp_monotonic(acquired, published_view);
            }
        }
        (guard, publication, _claim, failed, Tracked(view), Tracked(ticket), recorded, claim)
    }

    #[inline]
    pub(super) fn recheck_and_retry<'a, T>(
        &self,
        slot: &'a ClaimCell<T>,
        guard: ClaimGuard<'a, T>,
        local: &mut LocalOrder,
        Tracked(initial_view): Tracked<ViewSeen>,
        (ticket, site): (Tracked<Pending>, Tracked<ReleaseSite>),
        Tracked(access): Tracked<&mut Access<'_, T>>,
    ) -> ((fired, claimed, unlock, fence, read, retry, failed, final_view, pending, message, recorded, fire_claim): RetryResult<'a, T>)
        requires
            self.base_wf(),
            slot.intact(), writing(self, slot, *old(access), guard.claim_timestamp()),
            slot.occupant_owner() == Some(self.ledger().occupant_owner()),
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
            permitted(self, slot, *final(access)),
            final(access).1.is_some() == old(access).1.is_some(),
            old(access).1.is_some() ==> !fired && contents(*final(access)) == *guard.payload_value(),
            fire_claim@.is_some() == fired,
            fired ==> fire_claim@.unwrap().instance_id() == self.ledger().id(),
            self.ledger().owns(pending@),
            pending@.element().0 == ticket@.element().0,
            pending@.callbacks() == ticket@.callbacks(),
            pending@.ran() == ticket@.ran(),
            pending@.visit@.is_some() == claimed.is_none(),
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
        let Tracked(mut ticket) = ticket;
        let ghost holding = ticket;
        let (fired, unlock, fence, read, _rechecking, Tracked(mut view), message, recorded, Tracked(fire_claim)) = self.recheck_after_releasing(
            guard, local, Tracked(initial_view), site, Tracked(&mut ticket.visit), Tracked(&mut access.1),
        );
        proof {
            self.ledger().visit_custody(holding, ticket.visit);
            access.0 = view;
            if fired && access.1.is_some() {
                self.tracked_ledger().unshared_excludes_first_claim(access.2.tracked_unwrap(), fire_claim.tracked_borrow());
            }
        }
        if !fired {
            return (fired, None, unlock, fence, read, Ghost(None), Tracked(None), Tracked(view), Tracked(ticket), message, recorded, Tracked(fire_claim));
        }
        let Tracked(mut ticket) = self.progress().advance(Tracked(ticket), Ghost(Phase::Retrying));
        let ghost retry_view = view@;
        let ghost entered = ticket;
        proof { self.ledger().visit_custody(entered, entered.visit); }
        let (claimed, _attempt, _claiming, failed) = slot.try_claim_visiting(local, Tracked(&mut view), Tracked(&mut ticket.visit), Tracked(&mut None), Tracked(None));
        proof {
            self.ledger().visit_custody(entered, ticket.visit);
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
        (fired, claimed, unlock, fence, read, Ghost(Some(_attempt@)), failed, Tracked(view), Tracked(ticket), message, recorded, Tracked(fire_claim))
    }

    #[inline]
    pub(super) fn hint(&self) -> bool
        requires self.base_wf(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let fired;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (value, _) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            fired = value;
        });
        fired
    }
}

} // verus!
