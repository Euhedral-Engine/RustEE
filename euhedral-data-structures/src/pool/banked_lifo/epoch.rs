// verus: proven
//! Reusable cursor and suffix fields of a detached epoch.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::epoch_count::EpochCount;
#[cfg(verus_keep_ghost)]
use super::epoch_count::{EpochPred, State as CountState};
use super::free_ids::{FreeIds, StorageError};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::{EpochSlot, MetadataVacancy, VacantEpoch};
use super::trusted::{EpochReset, EpochWriter};
#[cfg(verus_keep_ghost)]
use super::trusted::{IdStart, MetadataKey};
use super::word::INIT;

#[cfg(verus_keep_ghost)]
pub(super) use super::trusted::epoch_retirement::EpochRetirement;

#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{EpochLease, EpochPublication, EpochZero};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{
    EpochAccess, EpochRegion, advance_epoch_word, epoch_last, reset_epoch_word, start_epoch_word,
};
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::FieldStamp;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) type FieldKey = (CellId, CellId, Loc);
type Points = (AtomicPointsTo<u64>, AtomicPointsTo<u32>);
pub(super) type Fields = (Points, GhostVarAuth<EpochReset>);
pub(super) type FieldInvariant = ObjectiveInvariant<FieldKey, Fields, FieldsPred>;

pub(super) struct Epoch {
    refs: EpochCount,
    cursor: PAtomicWeakU64,
    suffix: PAtomicWeakU32,
    #[allow(dead_code, reason = "only proofs open the reset and field history invariant")]
    fields: Tracked<FieldInvariant>,
    #[allow(dead_code, reason = "only proofs borrow the first epoch's permanent writer")]
    permanent: Tracked<Option<EpochWriter>>,
}

pub(super) struct FieldsPred;

impl InvariantPredicate<FieldKey, Fields> for FieldsPred {
    closed spec fn inv(key: FieldKey, fields: Fields) -> bool {
        let ((cursor, suffix), writer) = fields;
        let reset = writer@;
        &&& cursor.loc() == key.0 && suffix.loc() == key.1 && writer.id() == key.2
        &&& reset.initialized()
        &&& reset.cursor_fresh ==> reset.cursor.last == epoch_last(cursor)
        &&& reset.suffix_fresh ==> reset.suffix.last == epoch_last(suffix)
        &&& reset.cursor.point.loc() == key.0 && reset.suffix.point.loc() == key.1
        &&& (EpochRegion { first: reset.cursor.last, last: epoch_last(cursor) }).covers(cursor.hist())
        &&& (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist())
        &&& cursor.hist().get(reset.cursor.last) == reset.cursor.point.hist().get(reset.cursor.last)
        &&& suffix.hist().get(reset.suffix.last) == reset.suffix.point.hist().get(reset.suffix.last)
    }
}

impl FieldsPred {
    pub(super) proof fn publish_reset(
        key: FieldKey, tracked fields: &mut Fields, tracked slot: &mut EpochSlot,
        reset: EpochReset, prior: ThreadView, later: ThreadView,
    )
        requires
            Self::inv(key, *old(fields)), key.2 == old(slot).key().writer,
            old(slot).ready(prior), old(slot).reset() == reset, reset.fresh(),
            later.contains(prior),
        ensures
            Self::inv(key, *final(fields)), final(slot).ready(later),
            final(slot).binding() == old(slot).binding(),
            final(slot).reset() == reset.published(),
            final(slot).reset().initialized(), final(slot).reset().seen(later),
            reset.cursor.last == epoch_last(final(fields).0.0),
            reset.suffix.last == epoch_last(final(fields).0.1),
    {
        let tracked writer = slot.writer(prior);
        fields.1.agree(writer);
        slot.publish_reset(&mut fields.1, prior, later);
    }
}

impl Epoch {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.fields@.constant();
        &&& self.refs.wf() && self.key().is_epoch
        &&& self.ref_count().namespace() != self.namespace()
        &&& key.0 == self.cursor.loc() && key.1 == self.suffix.loc()
        &&& key.2 == self.key().writer
        &&& self.permanent@.is_some() ==> self.permanent@.unwrap().id() == key.2
    }

    pub(super) closed spec fn namespace(&self) -> int { self.fields@.namespace() }

    pub(super) open spec fn key(&self) -> MetadataKey { self.ref_count().key().0 }

    pub(super) closed spec fn ref_count(&self) -> &EpochCount { &self.refs }

    pub(super) closed spec fn permanent(&self) -> bool { self.permanent@.is_some() }

    pub(super) closed spec fn initial_seen(&self, view: ThreadView) -> bool {
        &&& self.permanent@.is_some()
        &&& self.permanent@.unwrap()@.seen(view)
        &&& self.permanent@.unwrap()@.initialized()
        &&& self.permanent@.unwrap()@.live()
    }

    pub(super) proof fn inline_publication(&self, view: ThreadView) -> (publication: EpochPublication)
        requires self.wf(), self.initial_seen(view),
        ensures
            publication.key == self.key(), publication.key.is_epoch,
            publication.reset.initialized(), publication.reset.live(), publication.reset.seen(view),
            publication.view == view,
    {
        EpochPublication { key: self.key(), reset: self.permanent@.unwrap()@, view }
    }

    pub(super) open spec fn vacant(&self, zero: EpochZero, writer: EpochWriter, view: ThreadView) -> bool {
        &&& !self.permanent()
        &&& zero.acquired(self.key().refs, view)
        &&& writer.id() == self.key().writer && writer@.seen(view) && writer@.initialized()
    }
    pub(super) open spec fn can_access(&self, access: EpochAccess, view: ThreadView) -> bool {
        match access {
            EpochAccess::Permanent => self.initial_seen(view),
            EpochAccess::Counted(lease) => !self.permanent() && lease.acquired(self.key(), view),
        }
    }

    pub(super) closed spec fn owns_fields(&self, fields: FieldInvariant) -> bool {
        self.fields@ == fields
    }

    pub(super) closed spec fn cursor_loc(&self) -> CellId { self.cursor.loc() }

    pub(super) closed spec fn suffix_loc(&self) -> CellId { self.suffix.loc() }

    proof fn live_writer<'a>(
        tracked &'a self, tracked count: &'a CountState, tracked access: &EpochAccess, view: ThreadView,
    ) -> (tracked writer: &'a EpochWriter)
        requires self.wf(), self.can_access(*access, view), EpochPred::inv(self.ref_count().key(), *count),
        ensures writer.id() == self.key().writer, writer@.seen(view), writer@.live(),
    {
        match access {
            EpochAccess::Permanent => self.permanent.borrow().tracked_borrow(),
            EpochAccess::Counted(lease) => self.refs.writer(count, *lease, view),
        }
    }

}

pub(super) closed spec fn directory(
    epochs: Seq<Epoch>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int, budget: InstanceId, limit: int,
) -> bool {
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs.len()
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) ==> {
        let epoch = epochs[id as int];
        &&& epoch.wf() && !epoch.permanent()
        &&& epoch.namespace() == ns && epoch.ref_count().namespace() == refs_ns
        &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == limit
        &&& keys[id] == epoch.key()
    }
}

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(count =>
        ensures count == self.ref_count(), self.wf() ==> count.wf(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn count(&self) -> &EpochCount {
        &self.refs
    }

    #[inline]
    #[verus_spec(epoch =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>,
            Ghost(limit): Ghost<int>, Ghost(permanent): Ghost<bool>, Ghost(registry): Ghost<InstanceId>,
            Ghost(index): Ghost<usize>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(Option<VacantEpoch>, ViewSeen)>
        requires ns != refs_ns, 0 <= limit <= u64::MAX,
        ensures
            epoch.wf(), epoch.namespace() == ns, epoch.ref_count().namespace() == refs_ns,
            epoch.ref_count().key().1 == budget, epoch.ref_count().key().2 == limit, epoch.permanent() == permanent,
            epoch.key().registry == registry, epoch.key().index == index, epoch.key().is_epoch,
            created@.1@.contains(initial@),
            created@.0.is_some() == !permanent,
            if permanent { epoch.initial_seen(created@.1@) } else {
                let vacancy = created@.0.unwrap();
                epoch.vacant(vacancy.zero, vacancy.writer, created@.1@)
                    && vacancy.ready_at(epoch.key(), created@.1@)
            },
    )]
    pub(super) fn new() -> Self {
        proof_decl! {
            let tracked created;
            let tracked counted;
            let tracked (mut authority, mut writer) = GhostVarAuth::<EpochReset>::new(arbitrary());
        }
        let refs = {
            proof_with! { Ghost(refs_ns), Ghost(budget), Ghost(limit), Ghost(writer.id()), Ghost(registry), Ghost(index), Tracked(initial) => Tracked(counted) }
            EpochCount::new()
        };
        let epoch = verus_exec_expr! {{
            let tracked (zero, view) = counted;
            let ghost counted_view = view@;
            let value = INIT as u64;
            let (cursor, Tracked(cursor_point), Tracked(view), Ghost(cursor_at)) = PAtomicWeakU64::new_incl(value, Tracked(view));
            let ghost cursor_view = view@;
            let (suffix, Tracked(suffix_point), Tracked(view), Ghost(suffix_at)) = PAtomicWeakU32::new_incl(INIT, Tracked(view));
            let ghost reset = EpochReset {
                cursor: FieldStamp { point: cursor_point, last: cursor_at },
                suffix: FieldStamp { point: suffix_point, last: suffix_at },
                cursor_fresh: false,
                suffix_fresh: false,
            };
            proof {
                start_epoch_word(cursor_point, cursor_at, value, cursor_view);
                start_epoch_word(suffix_point, suffix_at, INIT, view@);
                authority.update(&mut writer, reset);
                cursor_point.get_timestamp_monotonic(view@, cursor_view);
                zero.point.get_timestamp_monotonic(view@, counted_view);
            }
            let tracked fields = FieldInvariant::new(
                (cursor.loc(), suffix.loc(), writer.id()),
                ((cursor_point, suffix_point), authority),
                ns,
            );
            let tracked stored;
            proof {
                if permanent {
                    stored = Some(writer);
                    created = (None, view);
                } else {
                    stored = None;
                    created = (Some(VacantEpoch { zero, writer }), view);
                }
            }
            Self { refs, cursor, suffix, fields: Tracked(fields), permanent: Tracked(stored) }
        }};
        proof_with! { |= Tracked(created) }
        epoch
    }

    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(bitmap_ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires ns != refs_ns,
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (epochs, ids) = result.unwrap();
                &&& epochs@.len() == count
                &&& ids.wf() && ids.capacity() == count && ids.namespace() == bitmap_ns
                &&& directory(epochs@, ids.keys(), ns, refs_ns, budget, count as int)
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
            },
    )]
    pub(super) fn allocate(count: usize) -> Result<(Vec<Self>, FreeIds), StorageError> {
        let mut epochs = Vec::new();
        if epochs.try_reserve_exact(count).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked (Tracked(startup), Tracked(start), _) = IdStart::Instance::new();
            let tracked permit = start.tracked_unwrap();
            let tracked mut view = initial;
            let tracked mut zeroes = Map::tracked_empty();
            let ghost mut keys = Map::empty();
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= count, epochs@.len() == index, directory(epochs@, keys, ns, refs_ns, budget, count as int),
                ns != refs_ns,
                super::free_ids::pending_zeroes(keys, zeroes, 0, count, view@),
                view@.contains(initial@),
                super::free_ids::registered_keys(keys, startup.id(), count), permit.instance_id() == startup.id(),
            decreases count - index,
        ))]
        while index < count {
            proof_decl! { let ghost old_epochs = epochs@; let tracked created; }
            let epoch = {
                proof_with! { Ghost(ns), Ghost(refs_ns), Ghost(budget), Ghost(count as int), Ghost(false), Ghost(startup.id()), Ghost(index), Tracked(view) => Tracked(created) }
                Self::new()
            };
            proof_decl! { let ghost key = epoch.key(); }
            epochs.push(epoch);
            proof! {
                let ghost previous_keys = keys;
                let ghost previous_zeroes = zeroes;
                let ghost previous_view = view@;
                let tracked (zero, updated) = created;
                keys = keys.insert(index as nat, key);
                zeroes.tracked_insert(index as nat, MetadataVacancy::Epoch(zero.tracked_unwrap()));
                view = updated;
                assert forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs@.len() by {
                    if id != index { assert(previous_keys.dom().contains(id) == (id < old_epochs.len())); }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies {
                    let epoch = epochs@[id as int];
                    &&& epoch.wf() && !epoch.permanent()
                    &&& epoch.namespace() == ns
                    &&& epoch.ref_count().namespace() == refs_ns
                    &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == count as int
                    &&& keys[id] == epoch.key()
                } by {
                    if id != index {
                        assert(previous_keys.dom().contains(id));
                        assert(epochs@[id as int] == old_epochs[id as int]);
                    }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies
                    id < count && keys[id].registry == startup.id() && keys[id].index == id by {}
                assert forall|id: nat| #[trigger] zeroes.dom().contains(id) <==> keys.dom().contains(id) by {
                    if id != index { assert(previous_zeroes.dom().contains(id) == previous_keys.dom().contains(id)); }
                }
                assert forall|id: nat| #[trigger] zeroes.dom().contains(id) implies
                    id < count && zeroes[id].ready_at(keys[id], view@) by {
                    if id != index {
                        assert(previous_zeroes.dom().contains(id));
                        assert(previous_zeroes[id] == zeroes[id]);
                        zeroes[id].forward(keys[id], previous_view, view@);
                    }
                }
            }
            index += 1;
        }
        proof_decl! { let tracked installed; }
        let ids = {
            proof_with! { Ghost(bitmap_ns), Tracked(view), Ghost(keys), Tracked(zeroes),
            Tracked(startup), Tracked(permit) => Tracked(installed) }
            FreeIds::new(count)
        };
        if ids.is_err() {
            return {
                proof_with! { |= Tracked(installed) }
                Err(StorageError)
            };
        }
        let ids = ids.unwrap();
        proof_with! { |= Tracked(installed) }
        Ok((epochs, ids))
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacancy): Tracked<VacantEpoch>,
            Tracked(bit): Tracked<IdLease>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(charge): Tracked<epoch_charges::slots>, Ghost(ids): Ghost<&FreeIds>, Ghost(id): Ghost<usize>
            -> published: Tracked<EpochLease>
        requires
            self.wf(), self.vacant(vacancy.zero, vacancy.writer, old(vs)@), vacancy.ready_at(self.key(), old(vs)@),
            ids.wf(), ids.started(*ready), ids.owns(id, bit), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().is_epoch, self.ref_count().accepts(charge),
        ensures
            final(vs)@.contains(old(vs)@),
            published@.acquired(self.key(), final(vs)@),
            published@.pin.element().0 == charge.element(),
            published@.written() == final(vs)@,
            published@.origin.value().reset.initialized(),
            published@.origin.value().reset.cursor.last > vacancy.writer@.cursor.last,
            published@.origin.value().reset.suffix.last > vacancy.writer@.suffix.last,
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the published epoch pin to the unit result"
    )]
    pub(super) fn start(&self) {
        proof_decl! {
            let tracked VacantEpoch { zero, mut writer } = vacancy;
            let tracked counts;
            let ghost reset;
        }
        proof_with! { Tracked(&mut *vs), Tracked(&zero), Tracked(&mut writer) => Ghost(reset) }
        self.reset();
        proof_decl! {
            let tracked slot = EpochSlot::claim(ids, id, bit, writer, ready.clone(), self.key(), vs@);
        }
        proof_with! { Tracked(vs), Tracked(zero), Tracked(charge), Tracked(slot),
        Tracked(self.fields.borrow()), Ghost(reset) => Tracked(counts) }
        self.refs.publish();
        proof_decl! { let tracked (published, _) = counts; }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<EpochLease>,
            Tracked(ready): Tracked<&IdStart::ready> -> retired: Tracked<EpochRetirement>
        requires
            self.wf(), !self.permanent(), lease.acquired(self.key(), old(vs)@),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures
            final(vs)@.contains(old(vs)@),
            retired@.origin() == lease.origin,
            retired@.charge().element() == lease.pin.element().0, self.ref_count().accepts(retired@.charge()),
            retired@.witnessed(self.key().refs.0, ids, id, old(vs)@, final(vs)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retirement to the unit result"
    )]
    pub(super) fn release_pin(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            let tracked origin = lease.origin.clone();
            let tracked dropped;
            let ghost entered = vs@;
            let ghost mut returned = None;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(lease) => Tracked(dropped) }
            self.refs.release()
        };
        debug_assert!(before > 0);
        if before == 1 {
            proof_decl! {
                let tracked (zero, slot) = dropped.1.tracked_unwrap();
                let ghost cleaned = vs@;
                let ghost released;
            }
            proof_with! { Tracked(&mut *vs), Tracked(zero), Tracked(slot), Tracked(ready) => Ghost(released) }
            self.return_slot(ids, id);
            proof! { returned = Some((released, cleaned)); }
        }
        proof_decl! {
            let tracked retired = EpochRetirement::new(
                self, self.fields.borrow(), dropped.0, origin, ids, id, entered, vs@, before, dropped.2@, returned,
            );
        }
        proof_with! { |= Tracked(retired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(slot): Tracked<EpochSlot>, Tracked(ready): Tracked<&IdStart::ready>
            -> released: Ghost<IdRelease>
        requires
            self.wf(), !self.permanent(), slot.key() == self.key(), slot.ready(old(vs)@), slot.reset().live(),
            zero.acquired(self.key().refs, old(vs)@),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures final(vs)@.contains(old(vs)@), ids.released(id, released@, old(vs)@, final(vs)@),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the epoch ID return to the unit result"
    )]
    fn return_slot(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            let tracked (bit, vacancy) = slot.for_return(ids, id, ready, zero, vs@);
            let ghost released;
        }
        proof_with! { Tracked(vs), Tracked(bit), Tracked(Some(vacancy)) => Ghost(released) }
        ids.release(id);
        proof_with! { |= Ghost(released) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<&EpochZero>,
            Tracked(writer): Tracked<&mut EpochWriter> -> reset: Ghost<EpochReset>
        requires self.wf(), self.vacant(*zero, *old(writer), old(vs)@), old(writer)@.live(),
        ensures
            final(vs)@.contains(old(vs)@), self.vacant(*zero, *final(writer), final(vs)@),
            final(writer)@.cursor.point.hist().value(final(writer)@.cursor.last) == INIT as u64,
            final(writer)@.suffix.point.hist().value(final(writer)@.suffix.last) == INIT,
            final(writer)@.cursor.last > old(writer)@.cursor.last,
            final(writer)@.suffix.last > old(writer)@.suffix.last,
            final(writer)@.fresh(), final(writer)@ == reset@,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the fresh reset to the unit result"
    )]
    pub(super) fn reset(&self) {
        let initial_cursor = INIT as u64;
        proof_decl! { let ghost incoming = vs@; let ghost reset; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((mut cursor, other), mut authority) = state;
                let ghost entered = vs@;
                let ghost before = cursor;
                let Ghost(step) = self.cursor.store(initial_cursor, Ordering::Relaxed, Tracked(vs), Tracked(&mut cursor));
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    let region = EpochRegion { first: previous.cursor.last, last: epoch_last(before) };
                    previous.cursor.point.get_timestamp_loc(before, entered);
                    let next = reset_epoch_word(before, cursor, region, initial_cursor, step.timestamp, entered, step.message_view);
                    let reset = EpochReset { cursor: FieldStamp { point: cursor, last: next.first },
                        cursor_fresh: true, ..previous };
                    previous.forward(entered, vs@);
                    authority.update(writer, reset);
                    assert(writer@.cursor.point.hist().value(writer@.cursor.last) == INIT as u64);
                    state = ((cursor, other), authority);
                }
            });
            let ghost initialized_cursor = writer@.cursor;
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((other, mut suffix), mut authority) = state;
                let ghost entered = vs@;
                let ghost before = suffix;
                let Ghost(step) = self.suffix.store(INIT, Ordering::Relaxed, Tracked(vs), Tracked(&mut suffix));
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    let region = EpochRegion { first: previous.suffix.last, last: epoch_last(before) };
                    previous.suffix.point.get_timestamp_loc(before, entered);
                    let next = reset_epoch_word(before, suffix, region, INIT, step.timestamp, entered, step.message_view);
                    reset = EpochReset { suffix: FieldStamp { point: suffix, last: next.first },
                        suffix_fresh: true, ..previous };
                    previous.forward(entered, vs@);
                    authority.update(writer, reset);
                    assert(writer@.cursor == initialized_cursor);
                    state = ((other, suffix), authority);
                }
            });
            proof {
                zero.point.get_timestamp_monotonic(vs@, incoming);
            }
        }};
        proof_with! { |= Ghost(reset) }
        ()
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@), order == Ordering::Acquire || order == Ordering::AcqRel,
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.cursor_loc() && receipt@.1.loc() == self.cursor_loc(),
            receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp),
            receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1),
            update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                result, result | mask, order, receipt@.2),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn fetch_or_cursor(&self, mask: u64, order: Ordering) -> u64 {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) =
                        self.cursor.fetch_or(mask, order, Tracked(vs), Tracked(&mut words.0));
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.cursor;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        first.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.0, region, word | mask, event);
                        receipt = (before, words.0, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.cursor_loc() && receipt@.1.loc() == self.cursor_loc(),
            match result {
                Ok(value) => {
                    &&& value == expected
                    &&& receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp)
                    &&& receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1)
                    &&& update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                        expected, next, Ordering::AcqRel, receipt@.2)
                },
                Err(actual) => {
                    &&& actual != expected && receipt@.0 == receipt@.1
                    &&& update_fail(receipt@.0, receipt@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, receipt@.2)
                },
            },
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn compare_cursor(&self, expected: u64, next: u64) -> Result<u64, u64> {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) = self.cursor.compare_exchange(
                        expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.0),
                    );
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.cursor;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        if word.is_ok() {
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == expected);
                            advance_epoch_word(before, words.0, region, next, event);
                        }
                        receipt = (before, words.0, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@), order == Ordering::Acquire || order == Ordering::AcqRel,
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.suffix_loc() && receipt@.1.loc() == self.suffix_loc(),
            receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp),
            receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1),
            update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                result, result | 0, order, receipt@.2),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn sample_suffix(&self, order: Ordering) -> u32 {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.1;
                    let (word, Ghost(event)) =
                        self.suffix.fetch_or(0, order, Tracked(vs), Tracked(&mut words.1));
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.suffix;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        first.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.1, region, word | 0, event);
                        receipt = (before, words.1, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>
            -> receipt: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>
        requires self.wf(), self.can_access(*access, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.loc() == self.suffix_loc() && receipt@.1.loc() == self.suffix_loc(),
            match result {
                Ok(value) => {
                    &&& value == expected
                    &&& receipt@.0.hist().is_max_timestamp(receipt@.2.load_timestamp)
                    &&& receipt@.1.hist().is_max_timestamp(receipt@.2.load_timestamp + 1)
                    &&& update_success(receipt@.0, receipt@.1, old(vs)@, final(vs)@,
                        expected, next, Ordering::AcqRel, receipt@.2)
                },
                Err(actual) => {
                    &&& actual != expected && receipt@.0 == receipt@.1
                    &&& update_fail(receipt@.0, receipt@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, receipt@.2)
                },
            },
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    pub(super) fn compare_suffix(&self, expected: u32, next: u32) -> Result<u32, u32> {
        proof_decl! { let ghost receipt; }
        let value = verus_exec_expr! {{
            let value;
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller);
                open_atomic_invariant!(self.fields.borrow().inner() => fields => {
                    let tracked (mut words, authority) = fields;
                    let ghost before = words.1;
                    let (word, Ghost(event)) = self.suffix.compare_exchange(
                        expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.1),
                    );
                    value = word;
                    proof {
                        authority.agree(writer);
                        let first = writer@.suffix;
                        let region = EpochRegion { first: first.last, last: epoch_last(before) };
                        if word.is_ok() {
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(before.hist().value(event.load_timestamp) == expected);
                            advance_epoch_word(before, words.1, region, next, event);
                        }
                        receipt = (before, words.1, event);
                        fields = (words, authority);
                    }
                });
            });
            value
        }};
        proof_with! { |= Ghost(receipt) }
        value
    }
}
