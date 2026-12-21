// verus: proven
//! Counted and inline epoch ownership for record storage.

use super::encoding::{Encoding, FIRST_EPOCH};
use super::epoch::Epoch;
use super::free_ids::FreeIds;
use super::link::NextLink;
use super::record::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::epoch::EpochRetirement;
#[cfg(verus_keep_ghost)]
use super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_charges::epoch_charges;
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_refs::{EpochIdentity, EpochLifetime};
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease};
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::{EpochRead, FieldState, FieldWrites, VacantRecord};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{RecordDecrement, ReferenceUnits};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::pool) struct BankedLifo {
    pub(super) encoding: Encoding,
    pub(super) free_records: FreeIds,
    pub(super) free_epochs: FreeIds,
    pub(super) records: Vec<Record>,
    pub(super) epochs: Vec<Epoch>,
    pub(super) links: Vec<NextLink>,
}

impl BankedLifo {
    pub(super) closed spec fn record_at(&self, id: usize) -> bool {
        &&& id != FIRST_EPOCH && id < self.records@.len()
        &&& self.records@[id as int].wf()
        &&& self.free_records.wf()
        &&& self.free_records.keys().dom().contains(id as nat)
        &&& self.free_records.keys()[id as nat] == self.records@[id as int].key()
        &&& self.records@[id as int].key().index == id
        &&& self.records@[id as int].key().registry == self.free_records.start_id()
    }

    pub(super) closed spec fn epoch_at(&self, id: usize, epoch: EpochIdentity) -> bool {
        &&& epoch.index() == id
        &&& if id == FIRST_EPOCH {
            epoch.birth.is_none()
        } else {
            &&& epoch.birth.is_some()
            &&& id < self.epochs@.len()
            &&& self.epochs@[id as int].wf() && !self.epochs@[id as int].permanent()
            &&& self.epochs@[id as int].key() == epoch.key
            &&& self.free_epochs.wf()
            &&& self.free_epochs.keys().dom().contains(id as nat)
            &&& self.free_epochs.keys()[id as nat] == epoch.key
            &&& epoch.key.index == id && epoch.key.registry == self.free_epochs.start_id()
        }
    }

    pub(super) closed spec fn epoch_charge(&self, id: usize, charge: Option<epoch_charges::slots>) -> bool {
        &&& charge.is_some() == (id != FIRST_EPOCH)
        &&& charge.is_some() ==> {
            &&& id < self.epochs@.len()
            &&& self.epochs@[id as int].ref_count().accepts(charge.unwrap())
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(origin): Tracked<&EpochLifetime>,
            Tracked(charge): Tracked<Option<epoch_charges::slots>> -> retained: Tracked<EpochLifetime>
        requires
            self.epoch_at(id, origin.identity()), self.epoch_charge(id, charge), origin.seen(old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@), retained@.seen(final(vs)@), retained@.identity() == origin.identity(),
            retained@.charge() == if charge.is_some() { Some(charge.unwrap().element()) } else { None },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retained pin to the unit return"
    )]
    pub(super) fn retain_epoch(&self, id: usize) {
        proof_decl! { let tracked retained; }
        if id != FIRST_EPOCH {
            let epoch = &self.epochs[id];
            proof_decl! {
                let tracked current = origin.borrow_pin(vs@);
                let tracked incoming = charge.tracked_unwrap();
                let tracked incremented;
            }
            proof_with! { Tracked(vs), Tracked(current), Tracked(incoming) => Tracked(incremented) }
            epoch.count().retain();
            proof! { retained = EpochLifetime::counted(incremented.0, epoch.key(), vs@); }
            return {
                proof_with! { |= Tracked(retained) }
                ()
            };
        }
        proof! { retained = origin.clone_inline(vs@); }
        proof_with! { |= Tracked(retained) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lifetime): Tracked<EpochLifetime>,
            Tracked(ready): Tracked<&IdStart::ready> -> retired: Tracked<Option<EpochRetirement>>
        requires
            lifetime.seen(old(vs)@), self.epoch_at(id, lifetime.identity()),
            self.free_epochs.started(*ready),
        ensures
            final(vs)@.contains(old(vs)@), retired@.is_some() == (id != FIRST_EPOCH),
            retired@.is_some() ==> retired@.unwrap().matches(lifetime.identity(), lifetime.charge().unwrap()),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the retired pin to the unit return"
    )]
    pub(super) fn release_epoch(&self, id: usize) {
        if id == FIRST_EPOCH {
            return {
                proof_with! { |= Tracked(None) }
                ()
            };
        }
        let epoch = &self.epochs[id];
        proof_decl! {
            let tracked pin = lifetime.into_pin(vs@);
            let tracked retired;
        }
        proof_with! { Tracked(vs), Tracked(pin), Tracked(ready) => Tracked(retired) }
        epoch.release_pin(&self.free_epochs, id);
        proof_with! { |= Tracked(Some(retired)) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(vacant): Tracked<VacantRecord>,
            Tracked(ready): Tracked<&IdStart::ready>, Tracked(bit): Tracked<IdLease>,
            Tracked(origin): Tracked<&EpochLifetime>, Tracked(charge): Tracked<Option<epoch_charges::slots>>
            -> published: Tracked<(ReferenceUnits, Ghost<(FieldWrites, FieldState)>)>
        requires
            self.record_at(id), vacant.ready_at(self.records@[id as int].key(), old(vs)@),
            self.free_records.started(*ready), self.free_records.owns(id, bit),
            self.epoch_at(epoch, origin.identity()), self.epoch_charge(epoch, charge), origin.seen(old(vs)@),
            charge.is_some() ==> charge.unwrap().element() == id,
        ensures
            final(vs)@.contains(old(vs)@),
            published@.0.acquired(self.records@[id as int].ref_count(), final(vs)@, (available as nat + 1) as u64),
            published@.0.publication.value().epoch == origin.identity(),
            published@.0.publication.value().fields == published@.1@.1,
            published@.1@.0.current(published@.1@.1),
            published@.1@.0.published(&self.records@[id as int], old(vs)@,
                published@.0.publication_view, slot, available, epoch, debt),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the published record to the unit return"
    )]
    pub(super) fn write_record(
        &self,
        id: usize,
        slot: u32,
        epoch: usize,
        available: u32,
        debt: usize,
    ) {
        let record = &self.records[id];
        proof_decl! {
            let ghost entered = vs@;
            let tracked lifetime;
            let tracked published;
        }
        proof_with! { Tracked(&mut *vs), Tracked(origin), Tracked(charge) => Tracked(lifetime) }
        self.retain_epoch(epoch);
        proof_decl! {
            let ghost retained = vs@;
            vacant.forward(record.key(), entered, retained);
        }
        proof_with! { Tracked(vs), Tracked(vacant), Tracked(ready), Tracked(bit), Ghost(&self.free_records), Ghost(id),
        Tracked(lifetime) => Tracked(published) }
        record.write(slot, epoch, available, debt);
        proof! {
            let writes = published.1@.0;
            writes.slot.0.get_timestamp_monotonic(retained, entered);
            writes.birth.0.get_timestamp_monotonic(retained, entered);
            writes.epoch.0.get_timestamp_monotonic(retained, entered);
            writes.debt.0.get_timestamp_monotonic(retained, entered);
        }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(held): Tracked<Option<ReferenceUnits>>,
            Tracked(records): Tracked<&IdStart::ready>, Tracked(epochs): Tracked<&IdStart::ready>
            -> outcome: Tracked<(Ghost<Option<RecordDecrement>>,
                Option<(Ghost<(IdRelease, ThreadView)>, Option<epoch_charges::slots>)>)>
        requires
            held.is_some() == (id != FIRST_EPOCH),
            self.free_records.started(*records), self.free_epochs.started(*epochs),
            held.is_some() ==> {
                let units = held.unwrap();
                &&& self.record_at(id)
                &&& units.acquired(self.records@[id as int].ref_count(), old(vs)@, refs)
                &&& self.epoch_at(units.publication.value().epoch.index(), units.publication.value().epoch)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            outcome@.0@.is_some() == held.is_some(),
            if outcome@.0@.is_some() {
                let dec = outcome@.0@.unwrap();
                &&& dec.witnessed(self.records@[id as int].ref_count(), refs, old(vs)@)
                &&& outcome@.1.is_some() == (dec.before == refs)
                &&& if outcome@.1.is_some() {
                    let (receipt, charge) = outcome@.1.unwrap();
                    let (returned, entered) = receipt@;
                    &&& entered.contains(dec.view)
                    &&& self.free_records.released(id, returned, entered, final(vs)@)
                    &&& charge.is_some() == held.unwrap().publication.value().epoch.birth.is_some()
                    &&& charge.is_some() ==> charge.unwrap().element() == id
                } else { final(vs)@ == dec.view }
            } else { outcome@.1.is_none() && final(vs)@ == old(vs)@ },
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches record release evidence to the unit return"
    )]
    pub(super) fn release_record(&self, id: usize, refs: u64) {
        if id == FIRST_EPOCH {
            return {
                proof_decl! { let tracked result = (Ghost(None::<RecordDecrement>), None); }
                proof_with! { |= Tracked(result) }
                ()
            };
        }
        let record = &self.records[id];
        proof_decl! { let tracked have = held.tracked_unwrap(); let tracked released; }
        let before = {
            proof_with! { Tracked(&mut *vs), Tracked(have) => Tracked(released) }
            record.count().release(refs)
        };
        debug_assert!(before >= refs);
        proof_decl! {
            let ghost (prior, after, event) = released.1@;
            let ghost decrement = RecordDecrement { before, prior, after, event, view: vs@ };
        }
        if before == refs {
            proof_decl! { let tracked (zero, mut slot) = released.0.tracked_unwrap(); let ghost seen; }
            let epoch = {
                proof_with! { Tracked(&mut *vs), Tracked(EpochRead::Retired(&slot, &zero)), Ghost(refs) => Ghost(seen) }
                record.epoch()
            } as usize;
            proof_decl! {
                slot.forward_epoch(decrement.view, vs@);
                let tracked lifetime = slot.take_epoch(&zero, vs@);
                let tracked retired;
                let tracked returned;
            }
            proof_with! { Tracked(&mut *vs), Tracked(lifetime), Tracked(epochs) => Tracked(retired) }
            self.release_epoch(epoch);
            proof_decl! {
                let ghost entered = vs@;
                slot.fields().forward(decrement.view, entered);
                zero.forward(record.key().refs, decrement.view, entered);
            }
            proof_with! { Tracked(vs), Tracked(zero), Tracked(slot), Tracked(records), Tracked(retired) => Tracked(returned) }
            record.return_slot(&self.free_records, id);
            proof_decl! {
                let tracked result = (Ghost(Some(decrement)), Some((Ghost((returned.0@, entered)), returned.1)));
            }
            return {
                proof_with! { |= Tracked(result) }
                ()
            };
        }
        proof_decl! { let tracked result = (Ghost(Some(decrement)), None); }
        proof_with! { |= Tracked(result) }
        ()
    }
}
