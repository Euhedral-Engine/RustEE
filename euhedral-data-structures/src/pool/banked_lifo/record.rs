// verus: proven
//! Atomic fields and reference publication of one reusable head snapshot.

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
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

use super::END;
#[cfg(verus_keep_ghost)]
use super::free_ids::RefKey;
use super::free_ids::{FreeIds, StorageError};
use super::references::ReferenceCount;
use super::trusted::FieldState;
#[cfg(verus_keep_ghost)]
use super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::trusted::record_fields::{FieldStamp, FieldWriter, FieldWrites, newest_store};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::{ReferenceUnits, ZeroReferenceCount};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) const NO_DEBT: usize = usize::MAX;

type Key = (CellId, CellId, CellId, CellId, Loc);
type Fields = (AtomicPointsTo<u64>, (AtomicPointsTo<u32>, (AtomicPointsTo<u32>, AtomicPointsTo<u64>)));
type Contents = (Fields, GhostVarAuth<FieldState>);
type Inv = ObjectiveInvariant<Key, Contents, MetadataPred>;

pub(super) struct Record {
    pub(super) refs: ReferenceCount,
    debt: PAtomicWeakU64,
    slot: PAtomicWeakU32,
    birth: PAtomicWeakU32,
    epoch: PAtomicWeakU64,
    #[allow(dead_code, reason = "only proofs use the field permissions")]
    metadata: Tracked<Inv>,
}

struct MetadataPred;

impl InvariantPredicate<Key, Contents> for MetadataPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let (fields, state) = contents;
        let writes = state@;
        &&& fields.0.loc() == key.0
        &&& fields.1.0.loc() == key.1
        &&& fields.1.1.0.loc() == key.2
        &&& fields.1.1.1.loc() == key.3
        &&& state.id() == key.4
        &&& writes.debt.point == fields.0
        &&& writes.slot.point == fields.1.0
        &&& writes.birth.point == fields.1.1.0
        &&& writes.epoch.point == fields.1.1.1
        &&& writes.debt_suffix()
        &&& writes.slot.point.hist().is_max_timestamp(writes.slot.last)
        &&& writes.birth.point.hist().is_max_timestamp(writes.birth.last)
        &&& writes.epoch.point.hist().is_max_timestamp(writes.epoch.last)
    }
}

impl Record {
    pub(super) closed spec fn wf(&self) -> bool {
        let key = self.metadata@.constant();
        &&& self.refs.wf()
        &&& key.0 == self.debt.loc() && key.1 == self.slot.loc()
        &&& key.2 == self.birth.loc() && key.3 == self.epoch.loc()
    }

    pub(super) closed spec fn writer_id(&self) -> Loc { self.metadata@.constant().4 }

    pub(super) closed spec fn namespace(&self) -> int { self.metadata@.namespace() }

    pub(super) closed spec fn ref_count(&self) -> &ReferenceCount { &self.refs }

    pub(super) closed spec fn key(&self) -> RefKey { (self.refs.loc(), self.refs.id()) }

    pub(super) closed spec fn debt_loc(&self) -> CellId { self.debt.loc() }
    pub(super) closed spec fn slot_loc(&self) -> CellId { self.slot.loc() }
    pub(super) closed spec fn birth_loc(&self) -> CellId { self.birth.loc() }
    pub(super) closed spec fn epoch_loc(&self) -> CellId { self.epoch.loc() }
}

pub(super) closed spec fn directory(records: Seq<Record>, keys: Map<nat, RefKey>, ns: int, refs_ns: int) -> bool {
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < records.len()
    &&& forall|id: nat| #[trigger] keys.dom().contains(id) ==> {
        let record = records[id as int];
        &&& record.wf()
        &&& record.namespace() == ns
        &&& record.refs.namespace() == refs_ns
        &&& keys[id] == record.key()
    }
}

pub(super) closed spec fn writer_directory(records: Seq<Record>, writers: Map<nat, FieldWriter>, view: ThreadView) -> bool {
    &&& forall|id: nat| #[trigger] writers.dom().contains(id) <==> id < records.len()
    &&& forall|id: nat| #[trigger] writers.dom().contains(id)
        ==> writers[id].id() == records[id as int].writer_id() && writers[id]@.seen(view)
}

} // verus!

#[verus_verify]
impl Record {
    #[inline]
    #[verus_spec(record =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> created: Tracked<(ZeroReferenceCount, ViewSeen, FieldWriter)>
        ensures
            record.wf(), record.namespace() == ns, record.refs.namespace() == refs_ns,
            created@.0.ready_at(record.key(), created@.1@),
            created@.1@.contains(initial@),
            created@.2.id() == record.writer_id() && created@.2@.seen(created@.1@),
    )]
    fn new() -> Self {
        proof_decl! { let tracked ready; let tracked created; }
        let refs = {
            proof_with! { Ghost(refs_ns), Tracked(initial) => Tracked(ready) }
            ReferenceCount::new()
        };
        let record = verus_exec_expr! {{
            let tracked (zero, view) = ready;
            let ghost opened = view@;
            let (debt, Tracked(debt_points), Tracked(view), Ghost(debt_at)) = PAtomicWeakU64::new_incl(NO_DEBT as u64, Tracked(view));
            let (slot, Tracked(slot_points), Tracked(view), Ghost(slot_at)) = PAtomicWeakU32::new_incl(END, Tracked(view));
            let (birth, Tracked(birth_points), Tracked(view), Ghost(birth_at)) = PAtomicWeakU32::new_incl(0, Tracked(view));
            let (epoch, Tracked(epoch_points), Tracked(view), Ghost(epoch_at)) = PAtomicWeakU64::new_incl(0, Tracked(view));
            let ghost writes = FieldState {
                debt: FieldStamp { point: debt_points, last: debt_at },
                first_debt: debt_at,
                slot: FieldStamp { point: slot_points, last: slot_at },
                birth: FieldStamp { point: birth_points, last: birth_at },
                epoch: FieldStamp { point: epoch_points, last: epoch_at },
            };
            let tracked (authority, writer) = GhostVarAuth::new(writes);
            let tracked metadata = Inv::new(
                (debt.loc(), slot.loc(), birth.loc(), epoch.loc(), authority.id()),
                ((debt_points, (slot_points, (birth_points, epoch_points))), authority),
                ns,
            );
            proof {
                zero.forward((refs.loc(), refs.id()), opened, view@);
                created = (zero, view, writer);
            }
            Self { refs, debt, slot, birth, epoch, metadata: Tracked(metadata) }
        }};
        proof_with! { |= Tracked(created) }
        record
    }

    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Ghost(refs_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>, Map<nat, FieldWriter>)>
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let (records, ids) = result.unwrap();
                &&& records@.len() == count
                &&& ids.wf() && ids.capacity() == count && ids.namespace() == bitmap_ns
                &&& directory(records@, ids.keys(), ns, refs_ns)
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
                &&& writer_directory(records@, installed@.2, installed@.0@)
            },
    )]
    pub(super) fn allocate(count: usize) -> Result<(Vec<Self>, FreeIds), StorageError> {
        let mut records = Vec::new();
        if records.try_reserve_exact(count).is_err() {
            return {
                proof_decl! { let tracked writers = Map::tracked_empty(); }
                proof_with! { |= Tracked((initial, None, writers)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut zeroes = Map::tracked_empty();
            let tracked mut writers = Map::tracked_empty();
            let ghost mut keys = Map::empty();
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= count, records@.len() == index, directory(records@, keys, ns, refs_ns),
                writer_directory(records@, writers, view@),
                super::free_ids::pending_zeroes(keys, zeroes, 0, count, view@),
                view@.contains(initial@),
            decreases count - index,
        ))]
        while index < count {
            proof_decl! { let ghost old_records = records@; let tracked created; }
            let record = {
                proof_with! { Ghost(ns), Ghost(refs_ns), Tracked(view) => Tracked(created) }
                Self::new()
            };
            proof_decl! { let ghost key = record.key(); }
            records.push(record);
            proof! {
                let ghost previous_keys = keys;
                let ghost previous_zeroes = zeroes;
                let ghost previous_view = view@;
                let ghost previous_writers = writers;
                let tracked (zero, updated, writer) = created;
                writers.tracked_insert(index as nat, writer);
                keys = keys.insert(index as nat, key);
                zeroes.tracked_insert(index as nat, zero);
                view = updated;
                assert forall|id: nat| #[trigger] keys.dom().contains(id) <==> id < records@.len() by {
                    if id != index { assert(previous_keys.dom().contains(id) == (id < old_records.len())); }
                }
                assert forall|id: nat| #[trigger] keys.dom().contains(id) implies {
                    let record = records@[id as int];
                    &&& record.wf()
                    &&& record.namespace() == ns
                    &&& record.refs.namespace() == refs_ns
                    &&& keys[id] == record.key()
                } by {
                    if id != index {
                        assert(previous_keys.dom().contains(id));
                        assert(records@[id as int] == old_records[id as int]);
                    }
                }
                assert forall|id: nat| #[trigger] writers.dom().contains(id) <==> id < records@.len() by {}
                assert forall|id: nat| #[trigger] writers.dom().contains(id) implies
                    writers[id].id() == records@[id as int].writer_id() && writers[id]@.seen(view@) by {
                    if id != index {
                        assert(previous_writers.dom().contains(id));
                        assert(previous_writers[id] == writers[id]);
                        assert(records@[id as int] == old_records[id as int]);
                        writers[id]@.forward(previous_view, view@);
                    }
                }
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
        proof_decl! { let tracked installed; let ghost ready_view = view@; }
        let ids = {
            proof_with! { Ghost(bitmap_ns), Tracked(view), Ghost(keys), Tracked(zeroes) => Tracked(installed) }
            FreeIds::new(count)
        };
        if ids.is_err() {
            return {
                proof_decl! { let tracked finished = (installed.0, installed.1, writers); }
                proof_with! { |= Tracked(finished) }
                Err(StorageError)
            };
        }
        let ids = ids.unwrap();
        proof! {
            assert forall|id: nat| #[trigger] writers.dom().contains(id) implies
                writers[id].id() == records@[id as int].writer_id() && writers[id]@.seen(installed.0@) by {
                writers[id]@.forward(ready_view, installed.0@);
            }
        }
        proof_decl! { let tracked finished = (installed.0, installed.1, writers); }
        proof_with! { |= Tracked(finished) }
        Ok((records, ids))
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(zero): Tracked<ZeroReferenceCount>,
            Tracked(writer): Tracked<&mut FieldWriter>
            -> published: Tracked<(ReferenceUnits, Ghost<FieldWrites>)>
        requires self.wf(), zero.ready(self.ref_count(), old(vs)@),
            old(writer).id() == self.writer_id(), old(writer)@.seen(old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            published@.0.acquired(self.ref_count(), final(vs)@, (available as nat + 1) as u64),
            published@.0.publication_view == final(vs)@,
            final(writer).id() == self.writer_id(), final(writer)@.seen(final(vs)@),
            published@.1@.current(final(writer)@),
            published@.1@.published(self, old(vs)@, published@.0.publication_view, slot, available, epoch, debt),
        opens_invariants [self.namespace(), self.ref_count().namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches publication to the unit return"
    )]
    pub(super) fn write(&self, slot: u32, epoch: usize, available: u32, debt: usize) {
        proof_decl! {
            let ghost initial = vs@;
            let ghost debt_write;
            let ghost slot_write;
            let ghost birth_write;
            let ghost epoch_write;
            let tracked units;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.debt.store(debt as u64, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.0));
                proof {
                    authority.agree(writer);
                    let stamp = newest_store(previous.debt, permissions.0, caller, vs@, debt as u64, event);
                    previous.debt.point.get_timestamp_monotonic(caller, initial);
                    previous.debt.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { debt: stamp, first_debt: stamp.last, ..previous };
                    authority.update(writer, next);
                    previous.forward(caller, vs@);
                    debt_write = (permissions.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.slot.store(slot, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.0));
                proof {
                    authority.agree(writer);
                    let stamp = newest_store(previous.slot, permissions.1.0, caller, vs@, slot, event);
                    previous.slot.point.get_timestamp_monotonic(caller, initial);
                    previous.slot.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { slot: stamp, ..previous };
                    authority.update(writer, next);
                    previous.forward(caller, vs@);
                    slot_write = (permissions.1.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.birth.store(available, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.1.0));
                proof {
                    authority.agree(writer);
                    let stamp = newest_store(previous.birth, permissions.1.1.0, caller, vs@, available, event);
                    previous.birth.point.get_timestamp_monotonic(caller, initial);
                    previous.birth.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { birth: stamp, ..previous };
                    authority.update(writer, next);
                    previous.forward(caller, vs@);
                    birth_write = (permissions.1.1.0, event, vs@);
                    fields = (permissions, authority);
                }
            });
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost caller = vs@;
                let ghost previous = writer@;
                let Ghost(event) = self.epoch.store(epoch as u64, Ordering::Relaxed, Tracked(vs), Tracked(&mut permissions.1.1.1));
                proof {
                    authority.agree(writer);
                    let stamp = newest_store(previous.epoch, permissions.1.1.1, caller, vs@, epoch as u64, event);
                    previous.epoch.point.get_timestamp_monotonic(caller, initial);
                    previous.epoch.point.get_timestamp_loc(stamp.point, initial);
                    let next = FieldState { epoch: stamp, ..previous };
                    authority.update(writer, next);
                    previous.forward(caller, vs@);
                    epoch_write = (permissions.1.1.1, event, vs@);
                    fields = (permissions, authority);
                }
            });
        }};
        proof! { zero.forward(self.key(), initial, vs@); }
        proof_decl! { let ghost written_view = vs@; }
        proof_with! { Tracked(&mut *vs), Tracked(zero) => Tracked(units) }
        self.refs.publish(available as u64 + 1);
        proof_decl! {
            let ghost writes = FieldWrites { debt: (debt_write.0, debt_write.1), slot: (slot_write.0, slot_write.1), birth: (birth_write.0, birth_write.1), epoch: (epoch_write.0, epoch_write.1) };
        }
        proof! {
            writer@.forward(written_view, vs@);
            debt_write.0.get_timestamp_monotonic(vs@, debt_write.2);
            slot_write.0.get_timestamp_monotonic(vs@, slot_write.2);
            birth_write.0.get_timestamp_monotonic(vs@, birth_write.2);
            epoch_write.0.get_timestamp_monotonic(vs@, epoch_write.2);
        }
        proof_with! { |= Tracked((units, Ghost(writes))) }
        ()
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> seen: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.debt_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn debt(&self) -> u64 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked point = &fields.0.0;
                let (word, Ghost(event)) = self.debt.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                value = word;
                proof { seen = (*point, event); }
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> seen: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.slot_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn slot(&self) -> u32 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked point = &fields.0.1.0;
                let (word, Ghost(event)) = self.slot.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                value = word;
                proof { seen = (*point, event); }
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> seen: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.birth_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn birth(&self) -> u32 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked point = &fields.0.1.1.0;
                let (word, Ghost(event)) = self.birth.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                value = word;
                proof { seen = (*point, event); }
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> seen: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@), seen@.0.loc() == self.epoch_loc(),
            load_relaxed(seen@.0, old(vs)@, final(vs)@, value, seen@.1.timestamp, seen@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn epoch(&self) -> u64 {
        proof_decl! { let ghost seen; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked point = &fields.0.1.1.1;
                let (word, Ghost(event)) = self.epoch.load(Ordering::Relaxed, Tracked(vs), Tracked(point));
                value = word;
                proof { seen = (*point, event); }
            });
            value
        }};
        proof_with! { |= Ghost(seen) }
        value
    }

    #[inline]
    #[verus_spec(previous =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(writer): Tracked<&mut FieldWriter>
            -> exchanged: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires
            self.wf(), old(writer).id() == self.writer_id(),
            old(writer)@.debt.point.get_timestamp(old(vs)@).is_some(),
            old(writer)@.debt.point.get_timestamp(old(vs)@).unwrap() >= old(writer)@.first_debt,
        ensures
            final(vs)@.contains(old(vs)@), exchanged@.0.loc() == self.debt_loc(), exchanged@.1.loc() == self.debt_loc(),
            update_success(exchanged@.0, exchanged@.1, old(vs)@, final(vs)@, previous, NO_DEBT as u64, Ordering::AcqRel, exchanged@.2),
            final(writer).id() == old(writer).id(), final(writer)@.debt.point == exchanged@.1,
            final(writer)@.debt.last == exchanged@.2.load_timestamp + 1,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn take_debt(&self) -> u64 {
        proof_decl! { let ghost exchanged; }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(self.metadata.borrow().inner() => fields => {
                let tracked (mut permissions, mut authority) = fields;
                let ghost old = permissions.0;
                let ghost caller = vs@;
                let (word, Ghost(event)) = self.debt.swap(NO_DEBT as u64, Ordering::AcqRel, Tracked(vs), Tracked(&mut permissions.0));
                value = word;
                proof {
                    authority.agree(writer);
                    let previous = writer@;
                    previous.debt.point.get_timestamp_loc(old, caller);
                    assert(previous.first_debt <= event.load_timestamp <= previous.debt.last);
                    if event.load_timestamp < previous.debt.last {
                        assert(old.hist().contains_timestamp(event.load_timestamp + 1));
                        assert(false);
                    }
                    let stamp = FieldStamp { point: permissions.0, last: event.load_timestamp + 1 };
                    assert(permissions.0.hist().contains_timestamp(stamp.last));
                    assert forall|at: nat| #[trigger] permissions.0.hist().contains_timestamp(at)
                        implies at <= stamp.last by {
                        if at != stamp.last { assert(old.hist().contains_timestamp(at)); }
                    }
                    assert forall|at: nat| previous.first_debt <= at <= stamp.last
                        implies #[trigger] permissions.0.hist().contains_timestamp(at) by {
                        if at != stamp.last { assert(old.hist().contains_timestamp(at)); }
                    }
                    authority.update(writer, FieldState { debt: stamp, ..previous });
                    exchanged = (old, permissions.0, event);
                    fields = (permissions, authority);
                }
            });
            value
        }};
        proof_with! { |= Ghost(exchanged) }
        value
    }
}
