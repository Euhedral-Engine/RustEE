// verus: proven
//! Persistent typed slot custody attached to the bounded Core before sharing.

#[cfg(verus_keep_ghost)]
use super::growing_protocol::BoundedSpscMeta;
use super::{Core, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::activation::physical::initial_window;
#[cfg(verus_keep_ghost)]
use super::activation::{
    BoundedActors, BoundedHandleStart, BoundedStart, bounded_slot_namespace, initial_producer_state,
};
#[cfg(verus_keep_ghost)]
use super::arc_adoption::Unpublished;
use crate::queues::chunk::TaggedSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::{
    Sealed, match_slot_start, physical_cells, project_slot_progress,
};
use crate::queues::chunk::tagged_payload::TaggedBoundedState;
use crate::queues::consumer_claim::teardown::FreeRoles;
use crate::queues::consumer_reader::ReaderEnrollment;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryCache;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, writer_matches_key};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
#[cfg(verus_keep_ghost)]
use crate::queues::{WriterLease, WriterState};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

use crate::queues::chunk::compact_payload::CompactBoundedState;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::ParkingReceipt;
use crate::queues::chunk::{CompactPointer, PointerSlot};

verus! {

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn bounded_state(&self) -> S::BoundedProtocol
        recommends !self.without_bounded_protocol(),
    {
        self.bounded_protocol@.unwrap()
    }

    /// The erased protocol of either representation, for the proof steps that hand a front back.
    #[inline(always)]
    pub(in crate::queues) fn borrow_bounded_protocol(&self) -> (protocol: Tracked<&Option<S::BoundedProtocol>>)
        ensures
            protocol@.is_some() == !self.without_bounded_protocol(),
            protocol@ matches Some(state) ==> *state == self.bounded_state(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.bounded_protocol.borrow())
    }

    pub(super) proof fn borrow_bounded_state<'a>(tracked &'a self) -> (tracked state: &'a S::BoundedProtocol)
        requires !self.without_bounded_protocol(),
        ensures *state == self.bounded_state(),
    {
        self.bounded_protocol.borrow().tracked_borrow()
    }

    pub(in crate::queues) open spec fn bounded_writer_activation(&self, actors: BoundedActors<T, S>) -> bool {
        let writer = actors.writer@;
        let tickets = writer.tickets;
        let positions = tickets.positions();
        &&& !self.without_bounded_protocol()
        &&& self.retains_first_chunk(actors.binding@.pointer(), actors.binding@.slot_values())
        &&& self.binding_for_slots(actors.binding@.slot_values()).pointer() == actors.binding@.pointer()
        &&& actors.binding@.slot_values().len() == self.ring_layout().slots()
        &&& actors.key@.matches_core(self)
        &&& 0 < actors.key@.capacity < actors.key@.cells.len()
        &&& S::bounded_slots_match(self.bounded_state(), actors.binding@.slot_values(), actors.key@,
            bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@)
        &&& self.initial_allocation_view() == Some(actors.allocation_seen@)
        &&& !writer.reserved &&& writer.pending_refresh.is_none() &&& 2 * writer.end == positions.tail
        &&& writer.floor == actors.entry.origin()
        &&& actors.entry.current_for(tickets)
        &&& writer.seen.contains(writer.floor.seen)
        &&& tickets.valid() &&& tickets.owns_tail() &&& tickets.visible(writer.seen)
        &&& positions.bounded
    }

    pub(in crate::queues) open spec fn active_bounded_writer(&self, actors: BoundedActors<T, S>) -> bool {
        &&& self.bounded_writer_activation(actors)
        &&& writer_matches_key(actors.writer@, actors.key@)
    }

    pub(in crate::queues) open spec fn starts_with_bounded_actors(&self, capacity: u64, actors: BoundedActors<T, S>) -> bool {
        &&& self.active_bounded_writer(actors)
        &&& actors.key@.capacity == capacity
        &&& actors.reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: actors.slots_seen@, taken: false, republished: false, front_parked: false })
        &&& actors.writer@.end == 0
        &&& actors.writer@.seen == actors.words_seen@
        &&& initial_producer_state(actors.key@, actors.initial_head, actors.writer@.tickets, actors.entry, actors.words_seen@)
        &&& actors.slots_seen@.contains(actors.words_seen@)
        &&& actors.slots_seen@.contains(actors.allocation_seen@)
    }

    pub(in crate::queues) proof fn build_bounded_protocol(
        &self, capacity: u64, namespace: int, tracked start: BoundedStart<T, S>,
    ) -> (tracked result: (S::BoundedProtocol, BoundedActors<T, S>, PhysicalReader))
        requires self.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            ({
                let (protocol, actors, reader) = result;
                &&& actors.reader == reader
                &&& actors.binding@ == start.binding()
                &&& self.retains_first_chunk(actors.binding@.pointer(), actors.binding@.slot_values())
                &&& self.retains_slot_values(actors.binding@.slot_values())
                &&& self.binding_for_slots(actors.binding@.slot_values()).pointer() == actors.binding@.pointer()
                &&& actors.binding@.slot_values().len() == self.ring_layout().slots()
                &&& actors.key@.matches_core(self) &&& actors.key@.capacity == capacity
                &&& 0 < actors.key@.capacity < actors.key@.cells.len()
                &&& S::bounded_slots_match(protocol, actors.binding@.slot_values(), actors.key@,
                    namespace, actors.reader.id(), actors.writer.id(), actors.slots_seen@)
                &&& S::parking_start_available(protocol)
                &&& actors.reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: actors.slots_seen@, taken: false, republished: false, front_parked: false })
                &&& actors.writer@.end == 0 &&& !actors.writer@.reserved &&& actors.writer@.pending_refresh.is_none()
                &&& actors.writer@.initial == actors.slots_seen@ &&& actors.writer@.park_token.is_none()
                &&& actors.writer@.floor == actors.entry.origin()
                &&& actors.writer@.seen == actors.words_seen@
                &&& actors.writer@.tickets.owns_tail()
                &&& initial_producer_state(actors.key@, actors.initial_head, actors.writer@.tickets, actors.entry, actors.words_seen@)
                &&& actors.entry == start.entry_cache()
                &&& self.initial_allocation_view() == Some(actors.allocation_seen@)
                &&& actors.slots_seen@.contains(actors.words_seen@)
                &&& actors.slots_seen@.contains(actors.allocation_seen@)
            }),
    {
        let tracked (binding, initialized, window, entry, words_seen, allocation_seen, Ghost(key)) =
            initial_window::<T, S>(self, capacity, |slot: S| S::physical_cell(slot), start);
        let ghost values = binding@.slot_values();
        let ghost cells = physical_cells(values, |slot: S| S::physical_cell(slot));
        match_slot_start(key, entry.origin(), words_seen@, cells, window);
        let tracked (protocol, reader, slots_seen, writer) = S::start_bounded_slots(
            values, key, namespace, entry.origin(), words_seen, allocation_seen, initialized, window);
        project_slot_progress(reader, slots_seen@, writer, window, entry.origin(), words_seen@);
        self.bind_original_slots(binding@.pointer(), values);
        (protocol, BoundedActors {
            binding, key: Ghost(key), initial_head: window.head, reader, writer, entry, words_seen, allocation_seen, slots_seen,
        }, reader)
    }

    pub(in crate::queues) closed spec fn reader_enrolled(&self, reader: Loc) -> bool {
        self.bounded_reader_enrollment@ matches Some(receipt)
            && receipt.id() == self.role_fields().consumer_flag().enrollment_id()
            && receipt@ == Some(reader)
    }

    pub(in crate::queues) closed spec fn reader_parking_id(&self) -> Option<Loc> {
        if self.bounded_reader_enrollment@.is_some() {
            self.bounded_reader_enrollment@.unwrap().parking_id()
        } else {
            None
        }
    }

    /// Moves the bounded protocol out of the exclusively owned Core; the rest of the Core is unchanged.
    #[inline(always)]
    #[allow(dead_code, reason = "the checked bounded destructor dispatch is composed separately")]
    pub(in crate::queues) fn take_bounded_protocol(&mut self) -> (protocol: Tracked<S::BoundedProtocol>)
        requires !old(self).without_bounded_protocol(),
        ensures
            protocol@ == old(self).bounded_state(),
            forall |pointer: *mut crate::queues::chunk::Chunk<T, S>, slots: Seq<S>| #[trigger] final(self).retains_first_chunk(pointer, slots)
                == old(self).retains_first_chunk(pointer, slots),
            final(self).initial_allocation_view() == old(self).initial_allocation_view(),
            final(self).head_chunk_id() == old(self).head_chunk_id(),
            final(self).tail_chunk_loc() == old(self).tail_chunk_loc(),
        opens_invariants none
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        Tracked(self.bounded_protocol.borrow_mut().tracked_take())
    }

    pub(super) proof fn expose_bounded_state(&self)
        ensures
            self.without_bounded_protocol() == self.bounded_protocol@.is_none(),
            !self.without_bounded_protocol() ==> self.bounded_state() == self.bounded_protocol@.unwrap(),
    {}

    pub(super) proof fn bind_reader_enrollment(&self, reader: Loc, parking: Option<Loc>)
        requires
            self.bounded_reader_enrollment@ matches Some(receipt)
                && receipt.id() == self.role_fields().consumer_flag().enrollment_id()
                && receipt@ == Some(reader) && receipt.parking_id() == parking,
        ensures self.reader_enrolled(reader), self.reader_parking_id() == parking,
    {}

    pub(super) proof fn expose_reader_enrollment_none(&self)
        requires self.bounded_reader_enrollment@.is_none(),
        ensures
            forall |id: Loc| !#[trigger] self.reader_enrolled(id),
            self.reader_parking_id().is_none(),
    {}

    pub(super) proof fn preserve_reader_enrollment_with_batch(self, batch: u64)
        requires batch > 0,
        ensures
            self.with_batch_limit(batch).reader_parking_id() == self.reader_parking_id(),
            forall |id: Loc| #[trigger] self.with_batch_limit(batch).reader_enrolled(id) == self.reader_enrolled(id),
            forall |id: Loc| #[trigger] self.with_batch_limit(batch).writer_enrolled(id) == self.writer_enrolled(id),
    {}

    pub(super) proof fn preserve_reader_enrollment_same(&self, prior: &Self)
        requires
            self.bounded_reader_enrollment@ == prior.bounded_reader_enrollment@,
            self.bounded_writer_enrollment@ == prior.bounded_writer_enrollment@,
            self.role_fields() == prior.role_fields(),
        ensures
            self.reader_parking_id() == prior.reader_parking_id(),
            forall |id: Loc| #[trigger] self.reader_enrolled(id) == prior.reader_enrolled(id),
            forall |id: Loc| #[trigger] self.writer_enrolled(id) == prior.writer_enrolled(id),
    {}

    #[inline(always)]
    pub(in crate::queues) fn reader_enrollment(&self) -> (enrollment: Tracked<Option<&ReaderEnrollment>>)
        ensures
            enrollment@ matches Some(receipt) ==> receipt.id() == self.role_fields().consumer_flag().enrollment_id(),
            forall |id: Loc| #[trigger] self.reader_enrolled(id)
                ==> (enrollment@ matches Some(receipt) && receipt@ == Some(id)),
            enrollment@.is_some() ==> enrollment@.unwrap().parking_id() == self.reader_parking_id(),
        opens_invariants none
        no_unwind
    {
        let tracked enrollment = if self.bounded_reader_enrollment@.is_some()
            && self.bounded_reader_enrollment@.unwrap().id() == self.role_fields().consumer_flag().enrollment_id()
        {
            Some(self.bounded_reader_enrollment.borrow().tracked_borrow())
        } else {
            None
        };
        Tracked(enrollment)
    }

    pub(in crate::queues) closed spec fn writer_enrolled(&self, writer: Loc) -> bool {
        self.bounded_writer_enrollment@ matches Some(receipt)
            && receipt.id() == self.role_fields().producer_flag().enrollment_id()
            && receipt@ == Some(writer)
    }

    /// Only an exclusive core can recover the protocol. Keep the
    /// consumer reference tied to that same borrow and head cell.
    #[inline(always)]
    #[allow(dead_code, clippy::type_complexity, reason = "the protocol permission erases from the destructor borrow")]
    pub(in crate::queues) fn take_growing_protocol(&mut self) -> (out: (
        Tracked<super::GrowingSpscProtocol<T, S>>, &super::ConsumerState<super::Chunk<T, S>>,
    ))
        requires old(self).growing_spsc_attached(),
        ensures
            out.0@ == old(self).growing_protocol_opt().unwrap(),
            out.0@.matches_core(old(self)),
            out.1.head_chunk_id() == old(self).head_chunk_id(),
            final(self).growing_protocol_opt().is_none(),
            final(self).role_fields() == old(self).role_fields(),
            final(self).head_chunk_id() == old(self).head_chunk_id(),
        opens_invariants none
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            self.expose_growing_protocol();
        }
        let tracked proto = self.growing_protocol.borrow_mut().tracked_take();
        proof { self.expose_growing_protocol(); }
        (Tracked(proto), crate::atomics::padding::padded_get(&self.consumer))
    }

    /// The last owner takes both flags apart using the enrollment
    /// receipts stored on this Core. Free flags return the exact writer
    /// and reader of its protocol, including a cursor parked by peek.
    #[inline(always)]
    #[allow(dead_code, reason = "the checked destructor composes the role handoff separately")]
    pub(in crate::queues) fn take_single_roles(&mut self)
        -> (out: (Tracked<FreeRoles>, Tracked<FreeRoles>))
        requires
            old(self).spsc_attached(),
            old(self).reader_enrolled(old(self).spsc_reader_id()),
            old(self).role_fields().producer_flag().ready(),
            old(self).role_fields().consumer_flag().ready(),
        ensures
            final(self).spsc_attached(),
            final(self).spsc_writer_id() == old(self).spsc_writer_id(),
            final(self).spsc_reader_id() == old(self).spsc_reader_id(),
            final(self).spsc_registry_id() == old(self).spsc_registry_id(),
            final(self).configuration() == old(self).configuration(),
            final(self).growing_protocol_opt() == old(self).growing_protocol_opt(),
            final(self).head_chunk_id() == old(self).head_chunk_id(),
            !final(self).role_fields().producer_flag().ready(),
            !final(self).role_fields().consumer_flag().ready(),
            out.0@.holds_writer_role(), out.1@.holds_reader_role(),
            out.0@.flag() == old(self).role_fields().producer_flag().id(),
            out.1@.flag() == old(self).role_fields().consumer_flag().id(),
            !out.0@.locked() ==> out.0@.writer_id() == old(self).spsc_writer_id(),
            !out.1@.locked() ==> {
                &&& out.1@.reader_id() == old(self).spsc_reader_id()
                &&& out.1@.parking() == old(self).reader_parking_id()
                &&& old(self).reader_parking_id().is_none() ==> out.1@.reader_unparked()
            },
        opens_invariants [crate::queues::consumer_claim::claim_namespace()]
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
            self.expose_growing_recycler();
        }
        let tracked p = self.bounded_writer_enrollment.borrow().tracked_borrow();
        let tracked r = self.bounded_reader_enrollment.borrow().tracked_borrow();
        let roles = self.shared.0.roles.withdraw_free_roles(Tracked(Some(p)), Tracked(Some(r)));
        proof {
            self.expose_growing_recycler();
            assert(self.growing_recycler() == old(self).growing_recycler());
            assert(self.reader_enrolled(old(self).spsc_reader_id()));
            assert(self.writer_enrolled(old(self).spsc_writer_id()));
            if old(self).configuration().bounded_mode() {
                assert(self.bounded_spsc_attached());
            } else {
                assert(self.growing_spsc_attached());
            }
            if roles.1@.parking().is_none() {
                roles.1.borrow().without_receipt();
            }
        }
        roles
    }

    pub(super) proof fn bind_writer_enrollment(&self, writer: Loc)
        requires
            self.bounded_writer_enrollment@ matches Some(receipt)
                && receipt.id() == self.role_fields().producer_flag().enrollment_id()
                && receipt@ == Some(writer),
        ensures self.writer_enrolled(writer),
    {}

    pub(in crate::queues) proof fn reader_enrollment_unique(&self, a: Loc, b: Loc)
        requires self.reader_enrolled(a), self.reader_enrolled(b),
        ensures a == b,
    {}

    pub(in crate::queues) proof fn writer_enrollment_unique(&self, a: Loc, b: Loc)
        requires self.writer_enrolled(a), self.writer_enrolled(b),
        ensures a == b,
    {}

    #[inline(always)]
    pub(in crate::queues) fn writer_enrollment(&self) -> (enrollment: Tracked<Option<&ReaderEnrollment>>)
        ensures
            enrollment@ matches Some(receipt) ==> receipt.id() == self.role_fields().producer_flag().enrollment_id(),
            forall |id: Loc| #[trigger] self.writer_enrolled(id)
                ==> (enrollment@ matches Some(receipt) && receipt@ == Some(id)),
        opens_invariants none
        no_unwind
    {
        let tracked enrollment = if self.bounded_writer_enrollment@.is_some()
            && self.bounded_writer_enrollment@.unwrap().id() == self.role_fields().producer_flag().enrollment_id()
        {
            Some(self.bounded_writer_enrollment.borrow().tracked_borrow())
        } else {
            None
        };
        Tracked(enrollment)
    }

    pub(in crate::queues) open spec fn reader_matches_start(
        &self, startup: BoundedHandleStart<T, S>, lease: Option<ReaderLease>,
    ) -> bool {
        if startup.attached.is_some() {
            let actors = startup.attached.unwrap();
            lease matches Some(lease) && {
                &&& lease.head() == self.head_counter().loc()
                &&& lease.physical() == actors.reader
                &&& lease.at_published_head()
                &&& lease.ready_to_return()
                &&& lease.parking_id() == self.reader_parking_id()
                &&& lease.parking_receipt().is_some() == lease.parking_id().is_some()
                &&& lease.parking_receipt() matches Some(idle)
                    ==> idle.mark().is_none() && Some(idle.id()) == lease.parking_id()
                &&& self.reader_parking_id() == S::parking_id(self.bounded_state())
                &&& lease.required_view() == actors.slots_seen@
                &&& self.role_fields().consumer_flag().initial_reader_view().is_none()
                &&& self.reader_enrolled(actors.reader.id())
            }
        } else {
            match startup.detached {
                Some(start) => match start.reader_authority() {
                    Some(auth) => if lease.is_some() {
                        let lease = lease.unwrap();
                        &&& lease.head() == self.head_counter().loc()
                        &&& lease.physical().id() == auth.id()
                        &&& lease.physical()@ == auth@
                        &&& lease.at_published_head()
                        &&& lease.ready_to_return()
                        &&& lease.parking_id().is_none()
                        &&& lease.parking_receipt().is_none()
                        &&& lease.required_view() == startup.checkout_seen@
                        &&& self.role_fields().consumer_flag().initial_reader_view().is_none()
                        &&& self.reader_enrolled(auth.id())
                        &&& self.reader_parking_id().is_none()
                    } else {
                        &&& self.without_reader_enrollment()
                        &&& self.mc_reader_enrolled(auth.id())
                    },
                    None => lease.is_none() && self.without_reader_enrollment(),
                },
                None => lease.is_none() && self.without_reader_enrollment(),
            }
        }
    }

    pub(in crate::queues) open spec fn starts_with_handles(
        &self, capacity: u64, attach: bool, startup: BoundedHandleStart<T, S>,
    ) -> bool {
        if attach {
            &&& startup.attached.is_some() &&& startup.detached.is_none()
            &&& self.starts_with_bounded_actors(capacity, startup.attached.unwrap())
            &&& startup.checkout_seen == startup.attached.unwrap().slots_seen
            &&& startup.words_seen == startup.attached.unwrap().words_seen
            &&& startup.allocation_seen == startup.attached.unwrap().allocation_seen
        } else {
            &&& startup.attached.is_none() &&& startup.detached.is_some()
            &&& self.without_bounded_protocol()
            &&& if startup.detached.unwrap().has_unpacked_slots() {
                self.starts_bounded_unpacked(capacity, startup.detached.unwrap())
            } else {
                self.starts_bounded(capacity, startup.detached.unwrap())
            }
        }
    }
}

impl<T> Core<T, TaggedSlot<T>> {
    pub(in crate::queues) open spec fn tagged_bounded_protocol(&self) -> TaggedBoundedState<T>
        recommends !self.without_bounded_protocol(),
    {
        self.bounded_state()
    }

    #[inline(always)]
    #[allow(dead_code, reason = "bounded proof callers borrow the erased shared invariant")]
    pub(in crate::queues) fn borrow_tagged_bounded_protocol(&self)
        -> (protocol: Tracked<&TaggedBoundedState<T>>)
        requires !self.without_bounded_protocol(),
        ensures *protocol@ == self.tagged_bounded_protocol(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.bounded_protocol.borrow().tracked_borrow())
    }

}

} // verus!

verus! {

broadcast use group_thread_view_axioms;

/// Builds the bounded SPMC protocol, reader, and writer state directly inside `Core::build`
/// before creating `mc_lock` and `RoleFlags`.
#[allow(clippy::type_complexity, reason = "proof-only startup bundle")]
pub(super) proof fn prepare_bounded_spmc_protocol<T, S: SlotStorage<T>>(
    head_loc: CellId,
    tail_loc: CellId,
    epoch_loc: CellId,
    head_chunk_id: CellId,
    tail_chunk_loc: CellId,
    capacity: usize,
    pointer: *mut crate::queues::chunk::Chunk<T, S>,
    slot_values: Seq<S>,
    tracked initialization: <S as Sealed>::Initialization,
    tracked tickets: crate::queues::sp_access::verus::ProducerTickets,
    tracked head: crate::queues::sp_access::verus::HeadRight,
    tracked entry_cache: EntryCache,
    tracked words_seen: ViewSeen,
    tracked allocation_seen: ViewSeen,
    defer_writer: bool,
) -> (tracked out: (
    S::BoundedProtocol,
    Ghost<BoundedSpscMeta<T, S>>,
    PhysicalReader,
    Option<WriterState>,
    Option<ViewAt<WriterState>>,
    ViewSeen,
))
    requires
        0 < capacity < slot_values.len(),
        slot_values.len() <= usize::MAX,
        pointer.addr() != 0,
        S::slots_initialized(slot_values, initialization),
        head.valid(), head.word().loc() == head_loc,
        head.positions()[head.tip()] == 0,
        crate::queues::verus::sp_credit::sees_latest(head.word(), words_seen@, head.tip()),
        tickets.valid(), tickets.owns_tail(), tickets.positions().bounded,
        tickets.positions().head == head_loc,
        tickets.tail_word().loc() == tail_loc,
        tickets.epoch_word().loc() == epoch_loc,
        tickets.positions().window as int == 2 * capacity as int,
        tickets.positions().tail == 0,
        tickets.positions().epoch == tickets.positions().window,
        tickets.positions().pending.is_none(),
        tickets.visible(words_seen@),
        tickets.epoch_word().hist().thread_view(tickets.positions().epoch_stamp).contains(allocation_seen@),
        tickets.epoch_word().hist().thread_view(tickets.positions().epoch_stamp).contains(S::vacancy_view(initialization)),
        words_seen@.contains(allocation_seen@),
        words_seen@.contains(S::vacancy_view(initialization)),
        entry_cache.current_for(tickets),
        entry_cache.entered(head),
        entry_cache.start() == 0,
        entry_cache.floor() == Some(entry_cache.origin()),
        entry_cache.origin().head == head_loc,
        entry_cache.origin().position == 0,
        crate::queues::verus::bounded_reuse_view::covers_head_message(head, entry_cache.origin()),
        words_seen@.contains(entry_cache.origin().seen),
    ensures
        ({
            let (protocol, meta, reader, writer_opt, parked_opt, cover) = out;
            let m = meta@;
            &&& m.binding == (super::FirstChunkBinding::<T, S> { head_cell: head_chunk_id, chunk: pointer, slots: slot_values })
            &&& m.key.head == head_loc
            &&& m.key.epoch == epoch_loc
            &&& m.key.tail == tail_loc
            &&& m.key.head_chunk == head_chunk_id
            &&& m.key.tail_chunk == tail_chunk_loc
            &&& m.key.capacity == capacity
            &&& m.key.cells == physical_cells(slot_values, |slot: S| S::physical_cell(slot))
            &&& m.reader == reader.id()
            &&& m.initial.contains(allocation_seen@)
            &&& m.initial.contains(words_seen@)
            &&& S::bounded_slots_match(
                protocol, slot_values, m.key, bounded_slot_namespace(), m.reader, m.writer, m.initial,
            )
            &&& !reader@.parked && reader@.at_published_head() && reader@.published == 0 && !reader@.front_parked
            &&& reader@.seen == m.initial
            &&& cover@.contains(m.initial)
            &&& cover@.contains(words_seen@)
            &&& cover@.contains(reader@.seen)
            &&& writer_opt.is_some() == !defer_writer
            &&& parked_opt.is_some() == defer_writer
            &&& writer_opt matches Some(ws) ==> {
                &&& ws.valid()
                &&& ws.head() == head_loc
                &&& ws.writer().id() == m.writer
                &&& ws.writer()@.end == 0
                &&& ws.writer()@.floor.position == 0
                &&& cover@.contains(ws.required_view())
            }
            &&& parked_opt matches Some(pw) ==> {
                &&& pw.value().valid()
                &&& pw.value().head() == head_loc
                &&& pw.value().writer().id() == m.writer
                &&& pw.thread_view().contains(pw.value().required_view())
                &&& cover@.contains(pw.thread_view())
            }
        }),
{
    let ghost binding = super::FirstChunkBinding::<T, S> {
        head_cell: head_chunk_id,
        chunk: pointer,
        slots: slot_values,
    };
    let ghost cells = physical_cells(slot_values, |slot: S| S::physical_cell(slot));
    let ghost key = BoundedKey {
        head: head_loc,
        epoch: epoch_loc,
        tail: tail_loc,
        head_chunk: head_chunk_id,
        tail_chunk: tail_chunk_loc,
        capacity,
        cells,
    };
    let tracked window = Window::<()>::empty(key, head, tickets);
    match_slot_start(key, entry_cache.origin(), words_seen@, cells, window);
    let tracked (protocol, reader, slots_seen, writer) = S::start_bounded_slots(
        slot_values, key, bounded_slot_namespace(), entry_cache.origin(), words_seen, allocation_seen, initialization, window,
    );
    project_slot_progress(reader, slots_seen@, writer, window, entry_cache.origin(), words_seen@);
    let ghost meta = BoundedSpscMeta {
        binding,
        key,
        reader: reader.id(),
        writer: writer.id(),
        initial: slots_seen@,
    };
    let tracked state = WriterState::new(writer, entry_cache, slots_seen@);
    let tracked observed = words_seen.join(slots_seen);
    ThreadView::join_contains(words_seen@, slots_seen@);
    if defer_writer {
        let tracked (parked, cover) = ViewAt::new_incl(state, observed);
        ThreadView::contains_trans(cover@, observed@, words_seen@);
        ThreadView::contains_trans(cover@, observed@, slots_seen@);
        (protocol, Ghost(meta), reader, None, Some(parked), cover)
    } else {
        assert(observed@.contains(state.required_view()));
        (protocol, Ghost(meta), reader, Some(state), None, observed)
    }
}

} // verus!

#[verus_verify]
impl<T> Core<T, TaggedSlot<T>> {
    /// Installs the typed permissions before sharing this Core.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the explicit activation is used by verifier clients"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(namespace): Ghost<int>,
            Tracked(start): Tracked<BoundedStart<T, TaggedSlot<T>>>, Tracked(pending): Tracked<&Unpublished>
            -> aux: Tracked<(PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter)>
        requires
            old(self).without_bounded_protocol(), old(self).without_mp_protocols(),
            old(self).accepts_adoption(*pending),
            old(self).starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            !final(self).without_bounded_protocol(),
            final(self).tagged_bounded_protocol().matches_core(final(self)),
            final(self).tagged_bounded_protocol().reader_id() == aux@.0.id(),
            final(self).tagged_bounded_protocol().initial_view() == aux@.4@,
            final(self).tagged_bounded_protocol().writer_id() == aux@.5.id(),
            aux@.5@.end == 0, !aux@.5@.reserved, aux@.5@.seen == aux@.2@, aux@.5@.floor == aux@.1.origin(),
            aux@.5@.tickets.valid(), aux@.5@.tickets.visible(aux@.2@),
            aux@.5@.tickets.positions().tail == 0,
            aux@.5@.tickets.positions().epoch == 2 * capacity,
            aux@.5@.pending_refresh.is_none(), aux@.5@.floor.position == 0,
            aux@.5@.tickets.positions().window == 2 * capacity,
            aux@.1.current_for(aux@.5@.tickets),
            aux@.5@.tickets.epoch_word().loc() == final(self).epoch_counter().loc(),

            aux@.0@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: aux@.4@, taken: false, republished: false, front_parked: false }),
            final(self).initial_allocation_view() == Some(aux@.3@),
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).entry_cache_id() == old(self).entry_cache_id(),
            aux@.1 == start.entry_cache(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn attach_tagged_bounded_protocol(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let tracked (protocol, reader, entry, words, allocation, seen, writer) =
                TaggedBoundedState::activate(&*self, capacity, namespace, start);
            *self.bounded_protocol.borrow_mut() = Some(protocol);
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked((reader, entry, words, allocation, seen, writer)) }
        ()
    }
}

verus! {

impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    pub(in crate::queues) open spec fn compact_bounded_protocol(&self) -> CompactBoundedState<T>
        recommends !self.without_bounded_protocol(),
    {
        self.bounded_state()
    }

    #[inline(always)]
    #[allow(dead_code, reason = "bounded proof callers borrow the erased shared invariant")]
    pub(in crate::queues) fn borrow_compact_bounded_protocol(&self)
        -> (protocol: Tracked<&CompactBoundedState<T>>)
        requires !self.without_bounded_protocol(),
        ensures *protocol@ == self.compact_bounded_protocol(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.bounded_protocol.borrow().tracked_borrow())
    }

}

} // verus!

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Installs the typed permissions before sharing this Core.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the explicit activation is used by verifier clients"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(namespace): Ghost<int>,
            Tracked(start): Tracked<BoundedStart<T, PointerSlot<T>>>, Tracked(pending): Tracked<&Unpublished>
            -> aux: Tracked<(PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter)>
        requires
            old(self).without_bounded_protocol(), old(self).without_mp_protocols(),
            old(self).accepts_adoption(*pending),
            old(self).starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            !final(self).without_bounded_protocol(),
            final(self).compact_bounded_protocol().matches_core(final(self)),
            final(self).compact_bounded_protocol().reader_id() == aux@.0.id(),
            final(self).compact_bounded_protocol().initial_view() == aux@.4@,
            final(self).compact_bounded_protocol().writer_id() == aux@.5.id(),
            aux@.5@.end == 0, !aux@.5@.reserved, aux@.5@.seen == aux@.2@, aux@.5@.floor == aux@.1.origin(),
            aux@.5@.tickets.valid(), aux@.5@.tickets.visible(aux@.2@),
            aux@.5@.tickets.positions().tail == 0,
            aux@.5@.tickets.positions().epoch == 2 * capacity,
            aux@.5@.pending_refresh.is_none(), aux@.5@.floor.position == 0,
            aux@.5@.tickets.positions().window == 2 * capacity,
            aux@.1.current_for(aux@.5@.tickets),
            aux@.5@.tickets.epoch_word().loc() == final(self).epoch_counter().loc(),

            aux@.0@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: aux@.4@, taken: false, republished: false, front_parked: false }),
            final(self).initial_allocation_view() == Some(aux@.3@),
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).entry_cache_id() == old(self).entry_cache_id(),
            aux@.1 == start.entry_cache(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn attach_compact_bounded_protocol(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let tracked (protocol, reader, entry, words, allocation, seen, writer) =
                CompactBoundedState::activate(&*self, capacity, namespace, start);
            *self.bounded_protocol.borrow_mut() = Some(protocol);
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked((reader, entry, words, allocation, seen, writer)) }
        ()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// Attaches the initial SPSC slot permissions while this Core is still owned.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "only the constructor proof carries the attached protocol"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(attach): Ghost<bool>,
            Tracked(start): Tracked<BoundedStart<T, S>>, Tracked(pending): Tracked<&Unpublished>,
            Tracked(consumer): Tracked<Option<RoleRight>>, Tracked(producer): Tracked<Option<RoleRight>>
            -> prepared: Tracked<(BoundedHandleStart<T, S>, Option<RoleRight>, Option<ReaderLease>, Option<RoleRight>, Option<WriterLease>)>
        requires
            old(self).without_bounded_protocol(), old(self).without_mp_protocols(),
            old(self).without_reader_enrollment(), old(self).without_writer_enrollment(),
            old(self).accepts_adoption(*pending), 0 < capacity <= usize::MAX,
            attach ==> old(self).default_sentinel_namespaces(),
            if producer.is_none() {
                old(self).starts_bounded_unpacked(capacity, start)
            } else {
                old(self).starts_bounded(capacity, start)
            },
            old(self).role_fields().consumer_flag().ready(), old(self).role_fields().producer_flag().ready(),
            attach ==> consumer.is_some() && producer.is_some()
                && old(self).role_fields().consumer_flag().initial_reader_view().is_none()
                && old(self).role_fields().producer_flag().writer_head() == Some(old(self).head_counter().loc()),
            consumer matches Some(right) ==> right.matches(&old(self).role_fields().consumer_flag()) && right.reader_id().is_none(),
            producer matches Some(right) ==> right.matches(&old(self).role_fields().producer_flag()) && right.writer_id().is_none(),
            (!attach && consumer.is_some() && producer.is_none()) ==> {
                &&& start.reader_authority().is_none()
                &&& old(self).role_fields().consumer_flag().initial_reader_view().is_none()
            },
            (!attach && consumer.is_none() && producer.is_none()) ==> {
                &&& start.reader_authority().is_some()
                &&& old(self).mc_reader_enrolled(start.reader_authority().unwrap().id())
            },
            (!attach && producer.is_some()) ==> start.reader_authority().is_none(),
        ensures
            final(self).shared_consumption() == old(self).shared_consumption(),
            final(self).mc_lock_spec() == old(self).mc_lock_spec(),
            final(self).starts_with_handles(capacity, attach, prepared@.0),
            !attach ==> prepared@.0.detached.unwrap().has_unpacked_slots() == producer.is_none(),
            attach && S::parking_id(final(self).bounded_state()).is_some()
                ==> !S::parking_start_available(final(self).bounded_state()),
            final(self).reader_matches_start(prepared@.0, prepared@.2),
            (!attach && consumer.is_some() && producer.is_none()) ==> {
                &&& prepared@.0.detached.unwrap().reader_authority().is_some()
                &&& prepared@.2.is_some()
                &&& final(self).reader_enrolled(prepared@.0.detached.unwrap().reader_authority().unwrap().id())
                &&& final(self).reader_parking_id().is_none()
            },
            (!attach && consumer.is_none() && producer.is_none()) ==> {
                &&& prepared@.0.detached.unwrap().reader_authority() == start.reader_authority()
                &&& prepared@.2.is_none()
                &&& final(self).mc_reader_enrolled(start.reader_authority().unwrap().id())
                &&& final(self).reader_parking_id().is_none()
            },
            (!attach && producer.is_some()) ==> prepared@.2.is_none(),
            prepared@.1.is_some() == consumer.is_some(),
            consumer matches Some(prior) ==> prepared@.1 matches Some(right) && {
                &&& right.matches(&final(self).role_fields().consumer_flag())
                &&& right.stamp() == prior.stamp() &&& right.required_view() == prior.required_view()
                &&& right.reader_id() == ReaderLease::reader_id(prepared@.2)
                &&& prepared@.2 matches Some(lease) ==> lease.matches(final(self).role_fields().consumer_flag().id(), right.stamp())
                    && lease.parking_id() == right.parking_id()
            },
            prepared@.3.is_some() == producer.is_some(),
            producer matches Some(prior) ==> prepared@.3 matches Some(right) && {
                &&& right.matches(&final(self).role_fields().producer_flag())
                &&& right.stamp() == prior.stamp() &&& right.required_view() == prior.required_view()
                &&& right.writer_id() == WriterLease::writer_id(prepared@.4)
            },
            prepared@.4.is_some() == attach,
            attach ==> {
                let actors = prepared@.0.attached.unwrap();
                let lease = prepared@.4.unwrap();
                &&& final(self).writer_enrolled(actors.writer.id())
                &&& lease.matches(final(self).role_fields().producer_flag().id(), prepared@.3.unwrap().stamp())
                &&& final(self).role_fields().producer_flag().writer_head() == Some(lease.progress().head())
                &&& lease.progress().writer() == actors.writer &&& lease.progress().entry() == actors.entry
                &&& lease.progress().required_view() == prepared@.0.producer_startup@
                &&& final(self).bounded_spsc_attached()
                &&& final(self).spsc_attached()
                &&& final(self).spsc_writer_id() == actors.writer.id()
            },
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).entry_cache_id() == old(self).entry_cache_id(),
            final(self).claim_flag() == old(self).claim_flag(),
            final(self).claim_cell() == old(self).claim_cell(),
            final(self).without_mp_protocols() == old(self).without_mp_protocols(),
            final(self).without_mc_reader_enrollment() == old(self).without_mc_reader_enrollment(),
            final(self).inactive_spsc_ns() == old(self).inactive_spsc_ns(),
            final(self).inactive_mp_ns() == old(self).inactive_mp_ns(),
            final(self).inactive_bmp_ns() == old(self).inactive_bmp_ns(),
            final(self).inactive_marker_ns() == old(self).inactive_marker_ns(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants [old(self).role_fields().consumer_flag().namespace(), old(self).role_fields().producer_flag().namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn prepare_bounded_handles(&mut self) {
        proof_decl! {
            let ghost prior = *self;
            let ghost old_start = start;
            prior.starts_bounded_slot_mode(capacity, old_start);
            use_type_invariant(&*self);
            let tracked protocol;
            let tracked startup;
            let tracked request;
            let tracked detached;
            let tracked writer_request;
            let tracked detached_producer;
            let ghost mp_single = !attach && consumer.is_some() && producer.is_none();
            if attach {
                let tracked (mut typed, actors, reader) = self.build_bounded_protocol(capacity, bounded_slot_namespace(), start);
                let tracked right = consumer.tracked_unwrap();
                let ghost flag = prior.role_fields().consumer_flag();
                let tracked idle = S::move_held_parking(&mut typed, actors.binding@.slot_values(), actors.key@,
                    bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
                crate::queues::chunk::sealed::idle_parking_parts(idle, S::parking_id(typed));
                let tracked lease = ReaderLease::bind(prior.head_counter().loc(), flag.id(), right.stamp(), S::parking_id(typed), reader);
                let tracked lease = lease.with_idle(idle);
                protocol = Some(typed);
                let ghost initial = actors;
                let tracked writing = producer.tracked_unwrap();
                let ghost producer_flag = prior.role_fields().producer_flag();
                let tracked state = WriterState::new(actors.writer, actors.entry, actors.slots_seen@);
                let tracked writer = WriterLease::bind(producer_flag.id(), writing.stamp(), state);
                let tracked producer_startup = actors.words_seen.join(actors.slots_seen);
                startup = BoundedHandleStart {
                    attached: Some(initial), checkout_seen: actors.slots_seen, words_seen: actors.words_seen,
                    allocation_seen: actors.allocation_seen, producer_startup, detached: None,
                    mp_bundle: None,
                };
                request = Some((right, lease));
                writer_request = Some((writing, writer));
                detached = None;
                detached_producer = None;
            } else if mp_single {
                let tracked mut start = start;
                start.entry_is_original();
                let tracked init_seen = start.words.seen;
                let tracked (reader_auth, reader) = GhostVarAuth::new(ReaderProgress {
                    ticket: 0, published: 0, claim: None, loan_floor: None, parked: false,
                    seen: init_seen@, taken: false, republished: false, front_parked: false,
                });
                start.reader_auth = Some(reader_auth);
                start.entry_is_original();
                let tracked right = consumer.tracked_unwrap();
                let ghost flag = prior.role_fields().consumer_flag();
                let tracked lease = ReaderLease::bind(prior.head_counter().loc(), flag.id(), right.stamp(), None, reader);
                protocol = None;
                startup = BoundedHandleStart {
                    attached: None, checkout_seen: init_seen, words_seen: init_seen,
                    allocation_seen: start.allocation_seen, producer_startup: ViewSeen::new(),
                    detached: Some(start), mp_bundle: None,
                };
                request = Some((right, lease));
                writer_request = None;
                detached = None;
                detached_producer = producer;
            } else {
                protocol = None;
                startup = BoundedHandleStart {
                    attached: None, checkout_seen: ViewSeen::new(), words_seen: ViewSeen::new(), allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(), detached: Some(start), mp_bundle: None,
                };
                request = None;
                writer_request = None;
                detached = consumer;
                detached_producer = producer;
            }
            let tracked enrollment;
            let tracked writer_enrollment;
        }
        {
            let flag = self.role_flags().consumer();
            proof_with! { Tracked(request) => Tracked(enrollment) }
            flag.enroll_initial_held_reader();
        }
        {
            let flag = self.role_flags().producer();
            proof_with! { Tracked(writer_request) => Tracked(writer_enrollment) }
            flag.enroll_initial_held_writer();
        }
        let _ = super::padded_get(&self.config).window();
        proof_decl! {
            let tracked (producer, writer, writer_receipt) = if writer_enrollment.is_some() {
                let tracked (right, lease, receipt) = writer_enrollment.tracked_unwrap();
                (Some(right), Some(lease), Some(receipt))
            } else {
                (detached_producer, None, None)
            };
            let tracked (right, reader, receipt) = if enrollment.is_some() {
                let tracked (right, lease, receipt) = enrollment.tracked_unwrap();
                (Some(right), Some(lease), Some(receipt))
            } else {
                (detached, None, None)
            };
            use_type_invariant(&*self);
            *self.bounded_reader_enrollment.borrow_mut() = receipt;
            use_type_invariant(&*self);
            *self.bounded_writer_enrollment.borrow_mut() = writer_receipt;
            use_type_invariant(&*self);
            *self.bounded_protocol.borrow_mut() = protocol;
            if attach {
                let ghost actors = startup.attached.unwrap();
                self.bounded_meta = Ghost(Some(BoundedSpscMeta {
                    binding: actors.binding@,
                    key: actors.key@,
                    reader: actors.reader.id(),
                    writer: actors.writer.id(),
                    initial: actors.slots_seen@,
                }));
                self.expose_bounded_meta();
                self.bind_reader_enrollment(actors.reader.id(), S::parking_id(self.bounded_state()));
                self.bind_writer_enrollment(actors.writer.id());
            } else {
                self.preserve_starts_bounded(&prior, capacity, old_start, startup.detached.unwrap());
                if mp_single {
                    let ghost auth_id = startup.detached.unwrap().reader_authority().unwrap().id();
                    self.bind_reader_enrollment(auth_id, None);
                } else {
                    self.expose_reader_enrollment_none();
                }
            }
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked((startup, right, reader, producer, writer)) }
        ()
    }
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Moves the sole idle receipt from the typed protocol before sharing the Core.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the pre-adoption projection transfers only erased parking custody"
    )]
    #[verus_spec(
        with Ghost(actors): Ghost<BoundedActors<T, PointerSlot<T>>>,
            Tracked(pending): Tracked<&Unpublished> -> start: Tracked<ParkingReceipt>
        requires
            old(self).accepts_adoption(*pending), !old(self).without_bounded_protocol(),
            old(self).starts_with_bounded_actors(actors.key@.capacity as u64, actors),
            old(self).compact_bounded_protocol().has_parking_start(),
            old(self).reader_parking_id() == Some(old(self).compact_bounded_protocol().parking_identity()),
        ensures
            final(self).accepts_adoption(*pending),
            final(self).starts_with_bounded_actors(actors.key@.capacity as u64, actors),
            final(self).role_fields() == old(self).role_fields(),
            final(self).reader_enrolled(actors.reader.id()) == old(self).reader_enrolled(actors.reader.id()),
            final(self).reader_parking_id() == old(self).reader_parking_id(),
            final(self).writer_enrolled(actors.writer.id()) == old(self).writer_enrolled(actors.writer.id()),
            start@.id() == final(self).compact_bounded_protocol().parking_identity(),
            start@.id() == old(self).compact_bounded_protocol().parking_identity(),
            old(self).reader_parking_id() == Some(start@.id()),
            start@.mark().is_none(), !final(self).compact_bounded_protocol().has_parking_start(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn take_initial_compact_parking(&mut self) {
        proof_decl! {
            let ghost prior = *self;
            crate::queues::chunk::empty_slots::compact_bounded_slots_match(
                self.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
                bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            use_type_invariant(&*self);
            let tracked typed = self.bounded_protocol.borrow_mut().tracked_borrow_mut();
            let tracked start = typed.take_parking_start();
            crate::queues::chunk::empty_slots::bind_compact_bounded_slots(
                self.compact_bounded_protocol(), actors.binding@.slot_values(), actors.key@,
                bounded_slot_namespace(), actors.reader.id(), actors.writer.id(), actors.slots_seen@);
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked(start) }
        ()
    }
}
