// verus: proven
//! Reusable cursor and suffix fields of a detached epoch.

mod cursor;
#[cfg(verus_keep_ghost)]
mod proof;
mod suffix;

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

use super::epoch_count::EpochCount;
use super::free_ids::{FreeIds, StorageError};
#[cfg(verus_keep_ghost)]
use super::trusted::backings::BackingInvariant;
#[cfg(verus_keep_ghost)]
use super::trusted::chain::LinkDirectory;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{EpochIdentity, EpochLease, EpochStartPublication, EpochZero};
#[cfg(verus_keep_ghost)]
pub(super) use super::trusted::epoch_retirement::EpochRetirement;
#[cfg(verus_keep_ghost)]
pub(super) use super::trusted::epoch_word::{CursorObservation, CursorUser};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{
    EpochAccess, EpochRegion, epoch_last, epoch_presence, reset_epoch_word, start_epoch_word,
};
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::{EpochSlot, MetadataVacancy, VacantEpoch};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::PendingEpoch;
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::FieldStamp;
#[cfg(verus_keep_ghost)]
use super::trusted::{EpochAnchorNumber, EpochReset, IdStart, MetadataKey};
use super::trusted::{EpochFieldKey as FieldKey, EpochFields as Fields, EpochWriter};
use super::word::INIT;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) type FieldInvariant = ObjectiveInvariant<FieldKey, Fields, FieldsPred>;

pub(super) struct Epoch {
    refs: EpochCount,
    pub(super) cursor: PAtomicWeakU64,
    suffix: PAtomicWeakU32,
    #[allow(dead_code, reason = "only proofs open the reset and field history invariant")]
    fields: Tracked<FieldInvariant>,
    #[allow(dead_code, reason = "only proofs borrow the first epoch's permanent writer")]
    permanent: Tracked<Option<EpochWriter>>,
}

pub(super) struct FieldsPred;

impl InvariantPredicate<FieldKey, Fields> for FieldsPred {
    closed spec fn inv(key: FieldKey, fields: Fields) -> bool {
        let ((cursor, suffix), (writer, (events, (live, present)))) = fields;
        let segments = live.value().active;
        let reset = writer@;
        &&& cursor.loc() == key.0 && suffix.loc() == key.1 && writer.id() == key.2
        &&& reset.initialized()
        &&& reset.presence == key.4
        &&& events.id() == key.4 && live.instance_id() == key.4
        &&& live.value().generation == reset.cursor.last
        &&& live.value().present == segments.is_some()
        &&& present.is_some() == segments.is_some()
        &&& present.is_some() ==> present.unwrap().instance_id() == key.4
            && present.unwrap().element() == reset.cursor.last
        &&& reset.cursor_fresh ==> reset.cursor.last == epoch_last(cursor)
        &&& reset.suffix_fresh ==> reset.suffix.last == epoch_last(suffix)
        &&& reset.cursor.point.loc() == key.0 && reset.suffix.point.loc() == key.1
        &&& (EpochRegion { first: reset.cursor.last, last: epoch_last(cursor) }).covers(cursor.hist())
        &&& (EpochRegion { first: reset.suffix.last, last: epoch_last(suffix) }).covers(suffix.hist())
        &&& cursor.hist().get(reset.cursor.last) == reset.cursor.point.hist().get(reset.cursor.last)
        &&& suffix.hist().get(reset.suffix.last) == reset.suffix.point.hist().get(reset.suffix.last)
        &&& match segments {
            None => {
                &&& epoch_last(cursor) == reset.cursor.last
                &&& (reset.live() || reset.suffix_fresh) ==> {
                    forall|at: nat| reset.suffix.last <= at <= epoch_last(suffix) ==>
                        #[trigger] suffix.hist().value(at) == INIT
                }
            },
            Some(state) => {
                &&& state.valid(cursor, suffix, reset)
                &&& state.pending.covered(key.5)
                &&& reset.birth.is_some() == !key.6
                &&& reset.live()
                &&& state.binding.identity == (EpochIdentity { key: key.3, birth: reset.birth })
            },
        }
    }
}

impl Epoch {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.fields@.constant();
        &&& self.refs.wf() && self.key().is_epoch
        &&& self.ref_count().namespace() != self.namespace()
        &&& key.0 == self.cursor.loc() && key.1 == self.suffix.loc()
        &&& key.2 == self.key().writer && key.3 == self.key() && key.5 == self.ref_count().key().3
        &&& key.6 == self.permanent()
        &&& self.permanent@.is_some() ==> {
            &&& self.permanent@.unwrap().id() == key.2
            &&& self.permanent@.unwrap()@.presence == key.4
        }
    }

    pub(super) closed spec fn namespace(&self) -> int { self.fields@.namespace() }

    pub(super) open spec fn key(&self) -> MetadataKey { self.ref_count().key().0 }

    pub(super) closed spec fn ref_count(&self) -> &EpochCount { &self.refs }

    pub(super) proof fn count_budget(&self)
        requires self.wf(),
        ensures self.key().budget == (self.ref_count().key().1, self.ref_count().key().2),
    {
        self.ref_count().expose_budget();
    }

    pub(super) closed spec fn permanent(&self) -> bool { self.permanent@.is_some() }

    pub(super) open spec fn vacant(&self, zero: EpochZero, writer: EpochWriter, view: ThreadView) -> bool {
        &&& !self.permanent()
        &&& zero.acquired(self.key().refs, view)
        &&& writer.id() == self.key().writer && writer@.seen(view) && writer@.initialized()
    }

    pub(super) closed spec fn owns_fields(&self, fields: FieldInvariant) -> bool {
        self.fields@ == fields
    }

    pub(super) closed spec fn cursor_loc(&self) -> CellId { self.cursor.loc() }

    pub(super) closed spec fn suffix_loc(&self) -> CellId { self.suffix.loc() }

    pub(super) proof fn fields_invariant(tracked &self) -> (tracked fields: &FieldInvariant)
        requires self.wf(),
        ensures self.owns_fields(*fields), fields.namespace() == self.namespace(),
            self.namespace() != self.ref_count().namespace(),
            fields.constant().0 == self.cursor_loc(), fields.constant().1 == self.suffix_loc(),
            fields.constant().2 == self.key().writer, fields.constant().3 == self.key(),
            fields.constant().4 == self.presence_id(),
            fields.constant().5 == self.ref_count().key().3, fields.constant().6 == self.permanent(),
    {
        self.fields.borrow()
    }

    pub(super) closed spec fn initial_seen(&self, view: ThreadView) -> bool {
        &&& self.permanent@.is_some()
        &&& self.permanent@.unwrap()@.seen(view)
        &&& self.permanent@.unwrap()@.initialized()
        &&& self.permanent@.unwrap()@.live()
        &&& self.permanent@.unwrap()@.pending.is_some() && self.permanent@.unwrap()@.birth.is_none()
        &&& self.permanent@.unwrap()@.domain.is_some()
    }

    pub(super) closed spec fn access_reset(&self, access: EpochAccess) -> EpochReset {
        match access {
            EpochAccess::Permanent => self.permanent@.unwrap()@,
            EpochAccess::Counted(lease) => lease.origin.value().reset,
            EpochAccess::Record(_, support, _, _) => support.snapshot().unwrap().publication.value().epoch_reset,
            EpochAccess::DrainRecord { handle, .. } => handle.value().record().unwrap().publication.value().epoch_reset,
        }
    }

    pub(super) proof fn project_counted_reset(&self, tracked lease: &EpochLease)
        ensures self.access_reset(EpochAccess::Counted(lease)) == lease.origin.value().reset,
    {}

    pub(super) proof fn project_record_access(&self, access: EpochAccess, view: ThreadView)
        requires self.can_access(access, view),
        ensures
            match access {
                EpochAccess::Record(_, support, _, _) => {
                    let publication = support.snapshot().unwrap().publication.value();
                    &&& self.access_identity(access) == publication.epoch
                    &&& self.access_reset(access) == publication.epoch_reset
                },
                EpochAccess::DrainRecord { handle, .. } => {
                    let publication = handle.value().record().unwrap().publication.value();
                    &&& self.access_identity(access) == publication.epoch
                    &&& self.access_reset(access) == publication.epoch_reset
                },
                _ => true,
            },
    {}

    pub(super) closed spec fn presence_id(&self) -> InstanceId { self.fields@.constant().4 }

}

pub(super) closed spec fn directory(
    epochs: Seq<Epoch>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int, budget: InstanceId, limit: int, backing: InstanceId,
) -> bool {
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs.len()
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) ==> {
        let epoch = epochs[id as int];
        &&& epoch.wf() && !epoch.permanent()
        &&& epoch.namespace() == ns && epoch.ref_count().namespace() == refs_ns
        &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == limit && epoch.ref_count().key().3 == backing
        &&& keys[id] == epoch.key()
    }
}

pub(super) proof fn directory_entry(
    epochs: Seq<Epoch>, keys: Map<nat, MetadataKey>, ns: int, refs_ns: int,
    budget: InstanceId, limit: int, backing: InstanceId, id: usize,
)
    requires
        directory(epochs, keys, ns, refs_ns, budget, limit, backing),
        id < epochs.len() || keys.dom().contains(id as nat),
    ensures
        id < epochs.len(), keys.dom().contains(id as nat), keys[id as nat] == epochs[id as int].key(),
        epochs[id as int].wf(), !epochs[id as int].permanent(), epochs[id as int].key().is_epoch,
        epochs[id as int].namespace() == ns, epochs[id as int].ref_count().namespace() == refs_ns,
        epochs[id as int].ref_count().key().1 == budget, epochs[id as int].ref_count().key().2 == limit,
        epochs[id as int].ref_count().key().3 == backing,
        epochs[id as int].key().budget == (budget, limit),
{
    assert(keys.dom().contains(id as nat));
    epochs[id as int].ref_count().expose_budget();
}

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(cell =>
        ensures cell.loc() == self.cursor_loc(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn cursor_cell(&self) -> &PAtomicWeakU64 {
        &self.cursor
    }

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
            Ghost(limit): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Ghost(permanent): Ghost<bool>, Ghost(registry): Ghost<InstanceId>,
            Ghost(index): Ghost<usize>, Ghost(domain): Ghost<(LinkDirectory, u32)>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(Option<VacantEpoch>, ViewSeen, Option<PendingEpoch>)>
        requires ns != refs_ns, 0 <= limit <= u64::MAX,
        ensures
            epoch.wf(), epoch.namespace() == ns, epoch.ref_count().namespace() == refs_ns,
            epoch.ref_count().key().1 == budget, epoch.ref_count().key().2 == limit, epoch.ref_count().key().3 == backing, epoch.permanent() == permanent,
            epoch.key().registry == registry, epoch.key().index == index, epoch.key().is_epoch,
            created@.1@.contains(initial@),
            created@.0.is_some() == !permanent, created@.2.is_some() == permanent,
            if permanent {
                let pending = created@.2.unwrap();
                &&& epoch.initial_seen(created@.1@)
                &&& pending.wf() && pending.epoch() == (EpochIdentity { key: epoch.key(), birth: None })
                &&& pending.instance() == epoch.access_pending_id(EpochAccess::Permanent).unwrap()
                &&& pending.domain() == domain && epoch.access_domain(EpochAccess::Permanent) == Some(domain)
                &&& pending.covered(backing)
                &&& pending.pending() == 0 && pending.cut().is_none() && pending.suffix().is_none()
                &&& pending.binding().is_none() && pending.sealed().is_none() && pending.installed().is_none()
            } else {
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
            proof_with! { Ghost(refs_ns), Ghost(budget), Ghost(limit), Ghost(backing), Ghost(writer.id()), Ghost(registry), Ghost(index), Tracked(initial) => Tracked(counted) }
            EpochCount::new()
        };
        let epoch = verus_exec_expr! {{
            let tracked (zero, view) = counted;
            let ghost counted_view = view@;
            let value = INIT as u64;
            let (cursor, Tracked(cursor_point), Tracked(view), Ghost(cursor_at)) = PAtomicWeakU64::new_incl(value, Tracked(view));
            let ghost cursor_view = view@;
            let (suffix, Tracked(suffix_point), Tracked(view), Ghost(suffix_at)) = PAtomicWeakU32::new_incl(INIT, Tracked(view));
            let tracked mut pending = None;
            let ghost mut pending_id = None;
            proof {
                if permanent {
                    let tracked initialized = PendingEpoch::start(EpochIdentity { key: refs.key().0, birth: None }, domain);
                    pending_id = Some(initialized.instance());
                    pending = Some(initialized);
                }
            }
            let tracked (Tracked(events), Tracked(live), _, _) = epoch_presence::Instance::initialize(cursor_at, Map::tracked_empty());
            let ghost reset = EpochReset {
                presence: events.id(),
                cursor: FieldStamp { point: cursor_point, last: cursor_at },
                suffix: FieldStamp { point: suffix_point, last: suffix_at },
                cursor_fresh: false,
                suffix_fresh: false,
                pending: pending_id, birth: None, domain: if permanent { Some(domain) } else { None },
            };
            proof {
                start_epoch_word(cursor_point, cursor_at, value, cursor_view);
                start_epoch_word(suffix_point, suffix_at, INIT, view@);
                authority.update(&mut writer, reset);
                cursor_point.get_timestamp_monotonic(view@, cursor_view);
                zero.point.get_timestamp_monotonic(view@, counted_view);
            }
            let tracked tracked_presence = (events, (live, None));
            let tracked fields = FieldInvariant::new(
                (cursor.loc(), suffix.loc(), writer.id(), refs.key().0, events.id(), backing, permanent),
                ((cursor_point, suffix_point), (authority, tracked_presence)),
                ns,
            );
            let tracked stored;
            proof {
                if permanent {
                    stored = Some(writer);
                    created = (None, view, pending);
                } else {
                    stored = None;
                    created = (Some(VacantEpoch { zero, writer }), view, None);
                }
            }
            Self { refs, cursor, suffix, fields: Tracked(fields), permanent: Tracked(stored) }
        }};
        proof_with! { |= Tracked(created) }
        epoch
    }

    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(budget): Ghost<InstanceId>, Ghost(bitmap_ns): Ghost<int>, Ghost(backing): Ghost<InstanceId>, Tracked(initial): Tracked<ViewSeen>,
            Tracked(startup): Tracked<IdStart::Instance>, Tracked(permit): Tracked<IdStart::unstarted>,
            Ghost(inventory_ns): Ghost<int>, Ghost(catalog): Ghost<InstanceId>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires ns != refs_ns, permit.instance_id() == startup.id(), inventory_ns != bitmap_ns,
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (epochs, ids) = result.unwrap();
                &&& epochs@.len() == count
                &&& ids.wf() && ids.capacity() == count && ids.namespace() == bitmap_ns
                &&& ids.anchor_budget().is_some()
                &&& ids.claim_catalog() == catalog
                &&& (ids.anchor_budget().unwrap().0, ids.anchor_budget().unwrap().1) == (budget, count as int)
                &&& ids.inventory_namespace() == inventory_ns
                &&& directory(epochs@, ids.keys(), ns, refs_ns, budget, count as int, backing)
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
                &&& ids.start_id() == startup.id()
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
            let tracked mut view = initial;
            let tracked mut zeroes = Map::tracked_empty();
            let ghost mut keys = Map::empty();
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= count, epochs@.len() == index, directory(epochs@, keys, ns, refs_ns, budget, count as int, backing),
                ns != refs_ns, inventory_ns != bitmap_ns,
                super::free_ids::pending_zeroes(keys, zeroes, 0, count, view@),
                view@.contains(initial@),
                super::free_ids::registered_keys(keys, startup.id(), count), permit.instance_id() == startup.id(),
            decreases count - index,
        ))]
        while index < count {
            proof_decl! { let ghost old_epochs = epochs@; let tracked created; }
            let epoch = {
                proof_with! { Ghost(ns), Ghost(refs_ns), Ghost(budget), Ghost(count as int), Ghost(backing), Ghost(false), Ghost(startup.id()), Ghost(index), Ghost(arbitrary::<(LinkDirectory, u32)>()), Tracked(view) => Tracked(created) }
                Self::new()
            };
            proof_decl! { let ghost key = epoch.key(); }
            epochs.push(epoch);
            proof! {
                let ghost previous_keys = keys;
                let ghost previous_zeroes = zeroes;
                let ghost previous_view = view@;
                let tracked (zero, updated, _) = created;
                keys = keys.insert(index as nat, key);
                zeroes.tracked_insert(index as nat, MetadataVacancy::for_epoch(zero.tracked_unwrap()));
                view = updated;
                assert forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < epochs@.len() by {
                    if id != index { assert(previous_keys.dom().contains(id) == (id < old_epochs.len())); }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies {
                    let epoch = epochs@[id as int];
                    &&& epoch.wf() && !epoch.permanent()
                    &&& epoch.namespace() == ns
                    &&& epoch.ref_count().namespace() == refs_ns
                    &&& epoch.ref_count().key().1 == budget && epoch.ref_count().key().2 == count as int && epoch.ref_count().key().3 == backing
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
            Tracked(startup), Tracked(permit), Ghost(inventory_ns), Ghost(Some((budget, count as int, catalog))), Ghost(None) => Tracked(installed) }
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
            Tracked(number): Tracked<EpochAnchorNumber>, Ghost(ids): Ghost<&FreeIds>, Ghost(id): Ghost<usize>,
            Ghost(domain): Ghost<(LinkDirectory, u32)>, Tracked(backing): Tracked<&BackingInvariant>
            -> published: Tracked<(EpochLease, PendingEpoch, Ghost<EpochStartPublication>)>
        requires
            self.wf(), self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(), self.vacant(vacancy.zero, vacancy.writer, old(vs)@), vacancy.ready_at(self.key(), old(vs)@),
            ids.wf(), ids.started(*ready), ids.owns(id, bit), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().is_epoch,
            ids.owns_number(bit, Some(number)), 0 <= number.value() < self.ref_count().key().2,
            ids.anchor_budget().is_some(),
            (ids.anchor_budget().unwrap().0, ids.anchor_budget().unwrap().1) == self.key().budget,
        ensures
            final(vs)@.contains(old(vs)@),
            published@.0.acquired(self.key(), final(vs)@), published@.0.idle(),
            published@.0.backing == self.ref_count().key().3,
            published@.0.pin.element().0 == number.value(),
            published@.0.written() == final(vs)@,
            published@.0.origin.value().reset.initialized(),
            published@.0.origin.value().reset.cursor.last > vacancy.writer@.cursor.last,
            published@.0.origin.value().reset.suffix.last > vacancy.writer@.suffix.last,
            published@.1.wf(), published@.1.domain() == domain, published@.1.covered(self.ref_count().key().3),
            published@.1.epoch() == (EpochIdentity { key: self.key(), birth: Some(published@.0.pin.element().1) }),
            published@.0.origin.value().reset.pending == Some(published@.1.instance()),
            published@.0.origin.value().reset.domain == Some(domain),
            published@.1.pending() == 0 && published@.1.cut().is_none() && published@.1.suffix().is_none(),
            published@.1.binding().is_none(), published@.1.sealed().is_none(), published@.1.installed().is_none(),
            published@.0.origin.value().binding.is_some(),
            published@.0.origin.value().binding.unwrap().matches(ids, id),
            published@.0.origin.value().binding.unwrap().registered_by(*ready),
            published@.0.origin.value().binding.unwrap().instance == bit.instance_id(),
            published@.0.origin.value().binding.unwrap().bit == bit.bit(),
            published@.0.origin.value().binding.unwrap().occupation == bit.occupation_id(),
            published@.2@.witnessed(self.key(), vacancy.zero.zero.value(), old(vs)@, final(vs)@),
            published@.0.point == published@.2@.after,
            published@.0.pin.element().1 == published@.2@.event.timestamp,
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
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
        proof_with! { Tracked(&mut *vs), Tracked(&zero), Tracked(&mut writer), Tracked(backing) => Ghost(reset) }
        self.reset();
        proof_decl! {
            ids.project_number(bit, number);
            self.ref_count().expose_budget();
            let tracked slot = EpochSlot::claim(ids, id, bit, writer, ready.clone(), self.key(), vs@);
            let ghost entered = vs@;
        }
        proof_with! { Tracked(vs), Tracked(zero), Tracked(number), Tracked(slot),
        Tracked(self.fields.borrow()), Tracked(backing), Ghost(reset), Ghost(domain) => Tracked(counts) }
        self.refs.publish();
        proof_decl! {
            let tracked (pin, pending, write) = counts;
            let ghost (before, after, event) = write@;
            let ghost publication = EpochStartPublication { entered, before, after, event };
        }
        proof_with! { |= Tracked((pin, pending, Ghost(publication))) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<EpochLease>,
            Tracked(ready): Tracked<&IdStart::ready>, Tracked(backing): Tracked<&BackingInvariant> -> retired: Tracked<EpochRetirement>
        requires
            self.wf(), !self.permanent(), lease.acquired(self.key(), old(vs)@), lease.idle(),
            self.ref_count().owns_backing(*backing), lease.backing == self.ref_count().key().3,
            backing.namespace() != self.namespace(),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat),
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
            ids.anchor_budget().is_some(),
            (ids.anchor_budget().unwrap().0, ids.anchor_budget().unwrap().1) == self.key().budget,
            ids.inventory_namespace() != self.ref_count().namespace(), ids.inventory_namespace() != self.namespace(),
            ids.inventory_namespace() != backing.namespace(),
        ensures
            final(vs)@.contains(old(vs)@),
            retired@.origin() == lease.origin,
            EpochRetirement::returned_occupation(retired@.origin(), retired@.returned_slot()),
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
            self.ref_count().expose_budget();
            let tracked bitmap = ids.inventory();
            let tracked origin = lease.origin.clone();
            let tracked dropped;
            let ghost entered = vs@;
            let ghost mut returned = None;
        }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(lease), Tracked(backing), Tracked(self.fields.borrow()),
            Tracked(bitmap), Tracked(ready) => Tracked(dropped) }
            self.refs.release()
        };
        debug_assert!(before > 0);
        proof_decl! { let tracked mut recovered = dropped.0; }
        if before == 1 {
            proof_decl! {
                let tracked (zero, slot, number) = dropped.1.tracked_unwrap();
                ids.agree_anchor_number(bitmap, slot.bit_lease(), Some(number));
                let ghost cleaned = vs@;
                let tracked released;
            }
            proof_with! { Tracked(&mut *vs), Tracked(zero), Tracked(slot), Tracked(ready), Tracked(number) => Tracked(released) }
            self.return_slot(ids, id);
            proof! { returned = Some((released.0@, cleaned)); recovered = Some(released.1); }
        }
        proof_decl! {
            let tracked retired = EpochRetirement::new(
                self, self.fields.borrow(), recovered.tracked_unwrap(), origin, ids, id, entered, vs@, before, dropped.2@, returned,
            );
        }
        proof_with! { |= Tracked(retired) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<EpochZero>,
            Tracked(slot): Tracked<EpochSlot>, Tracked(ready): Tracked<&IdStart::ready>,
            Tracked(number): Tracked<EpochAnchorNumber>
            -> released: Tracked<(Ghost<IdRelease>, epoch_charges::slots)>
        requires
            self.wf(), !self.permanent(), slot.key() == self.key(), slot.ready(old(vs)@), slot.reset().live(),
            zero.acquired(self.key().refs, old(vs)@),
            zero.retired.is_some(), zero.retired.unwrap().value().associates(slot),
            ids.wf(), ids.started(*ready), ids.keys().dom().contains(id as nat), ids.owns_number(slot.bit_lease(), Some(number)),
            ids.anchor_budget().is_some(),
            (ids.anchor_budget().unwrap().0, ids.anchor_budget().unwrap().1) == self.key().budget,
            ids.keys()[id as nat] == self.key(), self.key().index == id, self.key().registry == ids.start_id(),
        ensures final(vs)@.contains(old(vs)@), ids.released(id, released@.0@, old(vs)@, final(vs)@),
            released@.0@.occupation == slot.binding().occupation,
            released@.1.element() == number.value(), self.ref_count().accepts(released@.1),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the epoch ID return to the unit result"
    )]
    fn return_slot(&self, ids: &FreeIds, id: usize) {
        proof_decl! {
            let tracked (bit, vacancy) = slot.for_return(ids, id, ready, zero, vs@);
            let tracked released;
        }
        proof_with! { Tracked(vs), Tracked(bit), Tracked(Some(vacancy)), Tracked(Some(number)), Tracked(None) => Tracked(released) }
        ids.release(id);
        proof_decl! {
            let tracked charge = released.2.tracked_unwrap();
            ids.project_charge(charge);
            let tracked returned = (released.0, charge);
        }
        proof_with! { |= Tracked(returned) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<&EpochZero>,
            Tracked(writer): Tracked<&mut EpochWriter>, Tracked(backing): Tracked<&BackingInvariant> -> reset: Ghost<EpochReset>
        requires self.wf(), self.vacant(*zero, *old(writer), old(vs)@), old(writer)@.live(),
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
        ensures
            final(vs)@.contains(old(vs)@), self.vacant(*zero, *final(writer), final(vs)@),
            final(writer)@.cursor.point.hist().value(final(writer)@.cursor.last) == INIT as u64,
            final(writer)@.suffix.point.hist().value(final(writer)@.suffix.last) == INIT,
            final(writer)@.cursor.last > old(writer)@.cursor.last,
            final(writer)@.suffix.last > old(writer)@.suffix.last,
            final(writer)@.fresh(), final(writer)@ == reset@,
        opens_invariants [self.namespace(), self.ref_count().namespace(), backing.namespace()]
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
            let tracked count_inv = self.refs.proof_invariant();
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(count_inv.inner() => count => {
                    open_atomic_invariant!(self.fields.borrow().inner() => state => {
                        proof {
                            self.refs.vacant_state(&count, zero);
                            self.refs.prove_retirable(&count.1.0, &registered, self.fields@.constant(), &state);
                        }
                        let ghost departing = state;
                        let tracked ((mut cursor, other), (mut authority, (events, (mut live, _)))) = state;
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
                                cursor_fresh: true, pending: None, birth: None, domain: None, ..previous };
                            previous.forward(entered, vs@);
                            authority.update(writer, reset);
                            assert(writer@.cursor.point.hist().value(writer@.cursor.last) == INIT as u64);
                            if live.value().active.is_some() {
                                FieldsPred::project_retirement(self.fields@.constant(), departing);
                                let tracked _empty = events.retire_empty(next.first, live.value().active.unwrap(), &mut live);
                            } else {
                                events.reset(next.first, &mut live);
                            }
                            state = ((cursor, other), (authority, (events, (live, None))));
                        }
                    });
                });
            });
            let ghost initialized_cursor = writer@.cursor;
            open_atomic_invariant!(self.fields.borrow().inner() => state => {
                let tracked ((other, mut suffix), (mut authority, presence)) = state;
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
                    state = ((other, suffix), (authority, presence));
                }
            });
            proof {
                zero.point.get_timestamp_monotonic(vs@, incoming);
            }
        }};
        proof_with! { |= Ghost(reset) }
        ()
    }
}
