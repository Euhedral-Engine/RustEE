// verus: proven
//! Native allocation of empty slots in either representation.

pub(in crate::queues) mod sealed {
    #[cfg(verus_keep_ghost)]
    use super::super::compact_payload::ParkingReceipt;
    use super::super::link_clear::{LinkClearance, LinkPublisher};
    use super::super::retirement::sealed::{SlotDrop, SlotRetirement};
    #[cfg(verus_keep_ghost)]
    use crate::queues::consumer_reader::ReaderLease;
    #[cfg(verus_keep_ghost)]
    use crate::queues::sp_access::verus::HeadFloor;
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
    #[cfg(verus_keep_ghost)]
    use vstd::cell::CellId;
    #[cfg(verus_keep_ghost)]
    use vstd::invariant::OpenInvariantCredit;
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::resource::Loc;
    #[cfg(verus_keep_ghost)]
    use vstd::tokens::InstanceId;

    verus! {

    pub struct AllocationKey {
        _private: (),
    }

    pub(super) fn key() -> AllocationKey {
        AllocationKey { _private: () }
    }

    pub open spec fn physical_cells<S>(slots: Seq<S>, cell: spec_fn(S) -> CellId) -> Seq<CellId> {
        Seq::new(slots.len(), |i: int| cell(slots[i]))
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    pub closed spec fn can_start_slots(
        key: BoundedKey, floor: HeadFloor, seen: ThreadView, cells: Seq<CellId>, window: Window<()>,
    ) -> bool {
        &&& cells == key.cells && cells.len() <= usize::MAX
        &&& window.is_initial(key, floor, seen)
    }

    pub(in crate::queues) proof fn match_slot_start(
        key: BoundedKey, floor: HeadFloor, seen: ThreadView, cells: Seq<CellId>, window: Window<()>,
    )
        requires cells == key.cells, cells.len() <= usize::MAX, window.is_initial(key, floor, seen),
        ensures can_start_slots(key, floor, seen, cells, window),
    {}

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    pub closed spec fn initial_slot_progress(
        reader: PhysicalReader, initial: ThreadView, writer: PhysicalWriter,
        window: Window<()>, floor: HeadFloor, seen: ThreadView,
    ) -> bool {
        &&& reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial, taken: false, republished: false, front_parked: false })
        &&& writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None, initial, park_token: None })
    }

    pub(in crate::queues) proof fn project_slot_progress(
        reader: PhysicalReader, initial: ThreadView, writer: PhysicalWriter,
        window: Window<()>, floor: HeadFloor, seen: ThreadView,
    )
        requires initial_slot_progress(reader, initial, writer, window, floor, seen),
        ensures
            reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial, taken: false, republished: false, front_parked: false }),
            writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None, initial, park_token: None }),
    {}

    pub(in super::super) proof fn slot_start_parts(
        key: BoundedKey, floor: HeadFloor, seen: ThreadView, cells: Seq<CellId>, window: Window<()>,
    )
        requires can_start_slots(key, floor, seen, cells, window),
        ensures cells == key.cells, cells.len() <= usize::MAX, window.is_initial(key, floor, seen),
    {}

    pub(in super::super) proof fn record_slot_progress(
        reader: PhysicalReader, initial: ThreadView, writer: PhysicalWriter,
        window: Window<()>, floor: HeadFloor, seen: ThreadView,
    )
        requires
            reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial, taken: false, republished: false, front_parked: false }),
            writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None, initial, park_token: None }),
        ensures initial_slot_progress(reader, initial, writer, window, floor, seen),
    {}

    #[allow(private_interfaces, reason = "the sealed contract names erased parking custody")]
    pub closed spec fn matches_idle_parking(idle: Option<ParkingReceipt>, id: Option<Loc>) -> bool {
        idle matches Some(receipt) ==> receipt.mark().is_none() && Some(receipt.id()) == id
    }

    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn writer_idle(writer: PhysicalWriter) -> bool {
        !writer@.reserved
    }

    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn reader_unclaimed(reader: Option<PhysicalReader>, reader_id: Loc) -> bool {
        reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.taken && !r@.parked && !r@.front_parked
    }

    /// The parking receipt, when given, takes back the reader of this protocol as it was parked, unclaimed, and the
    /// reader is given exactly when the receipt is not.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn receipt_parked(
        receipt: Option<ParkedReceipt>, reader: Option<PhysicalReader>, parking_id: Loc, reader_id: Loc,
    ) -> bool {
        &&& receipt matches Some(c) ==> {
            &&& reader.is_none()
            &&& c.id() == parking_id
            &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed() && !m.progress.taken && !m.progress.front_parked
        }
        &&& receipt.is_none() ==> reader.is_some()
    }

    /// The producer's view when the state was quiescent.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn writer_view(writer: PhysicalWriter) -> ThreadView {
        writer@.seen
    }

    /// The view the withdrawn reader carries: the recorded one when it was parked, otherwise its own.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn reader_view(reader: Option<PhysicalReader>, receipt: Option<ParkedReceipt>) -> ThreadView {
        match receipt {
            Some(c) => c.mark().unwrap().progress.seen,
            None => reader.unwrap()@.seen,
        }
    }

    /// The producer's end ticket when the state was quiescent.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn writer_end(writer: PhysicalWriter) -> int {
        writer@.end
    }

    /// The ticket the withdrawn reader waits at, which is the first ticket of the window.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub closed spec fn reader_ticket(reader: Option<PhysicalReader>, receipt: Option<ParkedReceipt>) -> int {
        match receipt {
            Some(c) => c.mark().unwrap().progress.ticket,
            None => reader.unwrap()@.ticket,
        }
    }

    /// Unfolds every closed helper above both ways, so a caller can establish and use them from the plain facts.
    #[allow(private_interfaces, reason = "the sealed contract names queue-local permissions")]
    pub(in crate::queues) proof fn quiescent_inputs(
        writer: PhysicalWriter, reader: Option<PhysicalReader>, receipt: Option<ParkedReceipt>,
        parking_id: Loc, reader_id: Loc,
    )
        ensures
            writer_idle(writer) <==> !writer@.reserved,
            reader_unclaimed(reader, reader_id)
                <==> (reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.taken && !r@.parked && !r@.front_parked),
            receipt_parked(receipt, reader, parking_id, reader_id) <==> ({
                &&& receipt matches Some(c) ==> {
                    &&& reader.is_none()
                    &&& c.id() == parking_id
                    &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed() && !m.progress.taken && !m.progress.front_parked
                }
                &&& receipt.is_none() ==> reader.is_some()
            }),
            writer_view(writer) == writer@.seen,
            writer_end(writer) == writer@.end,
            reader_ticket(reader, receipt) == (match receipt {
                Some(c) => c.mark().unwrap().progress.ticket,
                None => reader.unwrap()@.ticket,
            }),
            reader_view(reader, receipt) == (match receipt {
                Some(c) => c.mark().unwrap().progress.seen,
                None => reader.unwrap()@.seen,
            }),
    {}

    pub(in crate::queues) proof fn idle_parking_parts(idle: Option<ParkingReceipt>, id: Option<Loc>)
        ensures matches_idle_parking(idle, id) <==>
            (idle matches Some(receipt) ==> receipt.mark().is_none() && Some(receipt.id()) == id),
    {}

    pub trait FrontStorage<S> {
        type Loan;
    }

    #[allow(private_bounds, reason = "the slot selection adapter is internal to the sealed queue protocol")]
    pub trait Sealed: Sized + SlotRetirement + SlotDrop + LinkClearance + LinkPublisher + super::super::front_selection::FrontSelection {
        type Initialization;
        type BoundedProtocol: FrontStorage<Self>;

        spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool;

        spec fn slots_vacant(slots: Seq<Self>, vacancy: Self::Initialization) -> bool;

        spec fn vacancy_view(vacancy: Self::Initialization) -> ThreadView;

        /// The view the initialization holds, as a permission.
        proof fn vacancy_seen(tracked rest: &Self::Initialization) -> (tracked seen: ViewSeen)
            ensures seen@ == Self::vacancy_view(*rest);

        proof fn initial_vacancies(slots: Seq<Self>, initial: Self::Initialization)
            requires Self::slots_initialized(slots, initial),
            ensures Self::slots_vacant(slots, initial);

        spec fn slots_unpacked(
            slots: Seq<Self>,
            cells: Map<usize, ViewAt<Self::LinkCell>>,
            points: Map<usize, AtomicPointsTo<Self::MarkerWord>>,
            empties: Map<usize, nat>,
            seen: ThreadView,
        ) -> bool;

        proof fn unpack_initial_slots(
            slots: Seq<Self>, tracked initial: Self::Initialization,
        ) -> (tracked out: (
            Map<usize, ViewAt<Self::LinkCell>>,
            Map<usize, AtomicPointsTo<Self::MarkerWord>>,
            Ghost<Map<usize, nat>>,
            ViewSeen,
        ))
            requires
                slots.len() <= usize::MAX,
                Self::slots_initialized(slots, initial),
            ensures
                out.3@.contains(Self::vacancy_view(initial)),
                Self::slots_unpacked(slots, out.0, out.1, out.2@, out.3@),
                forall|i: usize| #[trigger] out.0.contains_key(i) <==> i < slots.len(),
                forall|i: usize| #[trigger] out.1.contains_key(i) <==> i < slots.len(),
                forall|i: usize| #[trigger] out.2@.contains_key(i) <==> i < slots.len(),
                forall|i: usize| #![trigger out.0[i]] #![trigger out.1[i]] i < slots.len() ==> {
                    &&& Self::link_cell_vacant(slots, i, out.0[i].value())
                    &&& out.3@.contains(out.0[i].thread_view())
                    &&& out.1[i].loc() == slots[i as int].link_location()
                    &&& out.1[i].hist().is_singleton(out.2@[i], (Self::link_vacancy(), out.1[i].hist().thread_view(out.2@[i])))
                    &&& out.1[i].get_timestamp(out.3@) matches Some(seen) && out.2@[i] <= seen
                    &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
                    &&& out.1[i].hist().is_max_timestamp(out.2@[i])
                    &&& out.1[i].get_timestamp(out.1[i].hist().thread_view(out.2@[i])) matches Some(ts) && out.2@[i] <= ts
                };

        proof fn repack_initial_slots(
            slots: Seq<Self>,
            tracked cells: Map<usize, ViewAt<Self::LinkCell>>,
            tracked points: Map<usize, AtomicPointsTo<Self::MarkerWord>>,
            empties: Map<usize, nat>,
            tracked seen: ViewSeen,
        ) -> (tracked init: Self::Initialization)
            requires
                slots.len() <= usize::MAX,
                Self::slots_unpacked(slots, cells, points, empties, seen@),
            ensures
                Self::slots_initialized(slots, init),
                Self::vacancy_view(init) == seen@;

        /// The payload permission a slot keeps beside its link word.
        type LinkCell;

        /// Every slot but the one at `index` is vacant; that slot is absent.
        spec fn slots_vacant_but(slots: Seq<Self>, rest: Self::Initialization, index: usize) -> bool;

        /// The payload of the slot at `index` is uninitialized.
        spec fn link_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell) -> bool;

        /// The vacant right of one slot: its payload permission and its latest empty link word.
        type VacantSlot;

        /// `slot` is the vacant right of the slot at `index`, seen under `seen`.
        spec fn slot_vacant(slots: Seq<Self>, index: usize, slot: Self::VacantSlot, seen: ThreadView) -> bool;

        /// `vacant` holds the vacant right of every slot but `index`, each seen under `seen`.
        spec fn vacant_but_all(slots: Seq<Self>, vacant: Map<usize, Self::VacantSlot>, seen: ThreadView, index: usize) -> bool;

        /// The vacant rights of every slot but `index`, all seen under `seen`, form the remainder.
        proof fn assemble_but(
            slots: Seq<Self>, tracked vacant: Map<usize, Self::VacantSlot>, tracked seen: ViewSeen, index: usize,
        ) -> (tracked rest: Self::Initialization)
            requires Self::vacant_but_all(slots, vacant, seen@, index),
            ensures Self::slots_vacant_but(slots, rest, index), Self::vacancy_view(rest) == seen@;

        /// The vacant right of the slot at `index` leaves a vacant chunk; the rest stays vacant.
        proof fn take_slot(slots: Seq<Self>, tracked full: Self::Initialization, index: usize)
            -> (tracked taken: (Self::Initialization, Self::VacantSlot))
            requires Self::slots_vacant(slots, full), index < slots.len(),
            ensures
                Self::slots_vacant_but(slots, taken.0, index),
                Self::vacancy_view(taken.0) == Self::vacancy_view(full),
                Self::slot_vacant(slots, index, taken.1, Self::vacancy_view(full));

        /// The vacant right of the slot at `index` is its payload cell, its link word and the stamp of
        /// the latest empty write to it, all seen under `seen`.
        proof fn slot_parts(slots: Seq<Self>, index: usize, tracked slot: Self::VacantSlot, seen: ThreadView)
            -> (tracked parts: (Self::LinkCell, AtomicPointsTo<Self::MarkerWord>, Ghost<nat>))
            requires index < slots.len(), Self::slot_vacant(slots, index, slot, seen),
            ensures
                Self::link_cell_vacant(slots, index, parts.0),
                parts.1.loc() == slots[index as int].link_location(),
                parts.1.hist().get_value(parts.2@) == Some(Self::link_vacancy()),
                parts.1.hist().is_max_timestamp(parts.2@), parts.1.get_timestamp(seen).is_some(),
                parts.2@ <= parts.1.get_timestamp(seen).unwrap(),
                seen.contains(parts.1.hist().thread_view(parts.2@)),
                parts.1.covers_messages(parts.2@, seen);

        /// Clearing the link word of the one missing slot completes the vacancy of every slot.
        proof fn complete_vacancy(
            slots: Seq<Self>, tracked rest: Self::Initialization, index: usize,
            tracked cell: Self::LinkCell, tracked tag: AtomicPointsTo<Self::MarkerWord>,
            stamp: nat, tracked seen: ViewSeen,
        ) -> (tracked full: Self::Initialization)
            requires
                Self::slots_vacant_but(slots, rest, index), index < slots.len(),
                Self::link_cell_vacant(slots, index, cell),
                tag.loc() == slots[index as int].link_location(),
                tag.hist().get_value(stamp) == Some(Self::link_vacancy()),
                tag.hist().is_max_timestamp(stamp), tag.get_timestamp(seen@).is_some(),
                stamp <= tag.get_timestamp(seen@).unwrap(),
                seen@.contains(Self::vacancy_view(rest)),
                seen@.contains(tag.hist().thread_view(stamp)),
                tag.covers_messages(stamp, seen@),
            ensures
                Self::slots_vacant(slots, full),
                Self::vacancy_view(full) == seen@;

        spec fn physical_cell(slot: Self) -> CellId;

        /// The word the bounded protocol watches is the slot's LINK word.
        proof fn physical_is_link_word(slot: Self)
            ensures Self::physical_cell(slot) == slot.link_location();

        spec fn parking_start_available(protocol: Self::BoundedProtocol) -> bool;

        spec fn parking_id(protocol: Self::BoundedProtocol) -> Option<Loc>;

        /// The identity of the parking custody the protocol's parking receipts agree with.
        spec fn reader_parking(protocol: Self::BoundedProtocol) -> Loc;

        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        spec fn bounded_slots_match(
            protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
            namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
        ) -> bool;

        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        proof fn start_bounded_slots(
            slots: Seq<Self>, key: BoundedKey, namespace: int, floor: HeadFloor, tracked seen: ViewSeen,
            tracked allocation_seen: ViewSeen, tracked initialization: Self::Initialization, tracked window: Window<()>,
        ) -> (tracked out: (Self::BoundedProtocol, PhysicalReader, ViewSeen, PhysicalWriter))
            requires
                Self::slots_initialized(slots, initialization),
                can_start_slots(key, floor, seen@, physical_cells(slots, |slot: Self| Self::physical_cell(slot)), window),
            ensures
                Self::bounded_slots_match(out.0, slots, key, namespace, out.1.id(), out.3.id(), out.2@),
                Self::parking_start_available(out.0),
                initial_slot_progress(out.1, out.2@, out.3, window, floor, seen@),
                out.2@.contains(seen@), out.2@.contains(allocation_seen@);

        /// The slot custody withdrawn from the shared invariant at quiescence.
        type Quiescent;

        spec fn quiescent_valid(quiescent: Self::Quiescent) -> bool;

        spec fn quiescent_slots(quiescent: Self::Quiescent) -> Seq<Self>;

        spec fn quiescent_covered(quiescent: Self::Quiescent, seen: ThreadView) -> bool;

        /// The item of every remaining publication, by ticket.
        spec fn quiescent_items(quiescent: Self::Quiescent) -> Map<int, <Self as SlotRetirement>::Item>;

        spec fn quiescent_writer_seen(quiescent: Self::Quiescent) -> ThreadView;

        spec fn quiescent_reader_seen(quiescent: Self::Quiescent) -> ThreadView;

        spec fn quiescent_first(quiescent: Self::Quiescent) -> int;

        spec fn quiescent_end(quiescent: Self::Quiescent) -> int;

        /// A publication handed to the queue, as the registry records it.
        type Offered;

        spec fn quiescent_registry_id(quiescent: Self::Quiescent) -> InstanceId;

        spec fn protocol_registry(protocol: Self::BoundedProtocol) -> InstanceId;

        spec fn offered_registry(offered: Self::Offered) -> InstanceId;

        spec fn offered_ticket(offered: Self::Offered) -> int;

        spec fn offered_item(offered: Self::Offered) -> <Self as SlotRetirement>::Item;

        /// A publication offered at a ticket still in the queue is the item kept for that ticket.
        proof fn quiescent_offered_is_item(tracked quiescent: &Self::Quiescent, tracked offered: &Self::Offered)
            requires
                Self::quiescent_valid(*quiescent),
                Self::offered_registry(*offered) == Self::quiescent_registry_id(*quiescent),
                Self::quiescent_first(*quiescent) <= Self::offered_ticket(*offered) < Self::quiescent_end(*quiescent),
            ensures
                Self::quiescent_items(*quiescent).contains_key(Self::offered_ticket(*offered)),
                Self::quiescent_items(*quiescent)[Self::offered_ticket(*offered)] == Self::offered_item(*offered);

        /// A final view that covers the producer's last publication and the reader's view is a covering one.
        proof fn quiescent_covered_from_views(quiescent: Self::Quiescent, seen: ThreadView)
            requires
                Self::quiescent_valid(quiescent),
                seen.contains(Self::quiescent_writer_seen(quiescent)),
                seen.contains(Self::quiescent_reader_seen(quiescent)),
            ensures Self::quiescent_covered(quiescent, seen);

        /// The remaining publications are exactly the tickets of the window.
        proof fn quiescent_items_cover_window(quiescent: Self::Quiescent)
            requires Self::quiescent_valid(quiescent),
            ensures forall |t: int| #[trigger] Self::quiescent_items(quiescent).contains_key(t)
                <==> Self::quiescent_first(quiescent) <= t < Self::quiescent_end(quiescent);

        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        proof fn quiesce_slots(
            tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
            namespace: int, reader_id: Loc, writer_id: Loc, initial: ThreadView,
            tracked writer: PhysicalWriter, tracked reader: Option<PhysicalReader>,
            tracked receipt: Option<ParkedReceipt>,
        ) -> (tracked out: Self::Quiescent)
            requires
                Self::bounded_slots_match(protocol, slots, key, namespace, reader_id, writer_id, initial),
                writer.id() == writer_id, writer_idle(writer),
                reader_unclaimed(reader, reader_id),
                receipt_parked(receipt, reader, Self::reader_parking(protocol), reader_id),
            ensures
                Self::quiescent_valid(out), Self::quiescent_slots(out) == slots,
                Self::quiescent_registry_id(out) == Self::protocol_registry(protocol),
                Self::quiescent_writer_seen(out) == writer_view(writer),
                Self::quiescent_reader_seen(out) == reader_view(reader, receipt),
                Self::quiescent_end(out) == writer_end(writer),
                Self::quiescent_first(out) == reader_ticket(reader, receipt),
            opens_invariants any;

        proof fn terminal_of_quiescent(tracked quiescent: Self::Quiescent, seen: ThreadView)
            -> (tracked out: <Self as SlotRetirement>::Terminal)
            requires Self::quiescent_valid(quiescent), Self::quiescent_covered(quiescent, seen),
            ensures
                Self::suffix(Self::quiescent_slots(quiescent), out, 0, seen),
                Self::items(out) == Self::quiescent_items(quiescent);

        #[allow(private_interfaces, reason = "the sealed initializer supplies erased parking custody")]
        proof fn move_held_parking(
            tracked protocol: &mut Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
            namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
        ) -> (tracked idle: Option<ParkingReceipt>)
            requires
                Self::parking_start_available(*old(protocol)),
                Self::bounded_slots_match(*old(protocol), slots, key, namespace, reader, writer, initial),
            ensures
                Self::bounded_slots_match(*final(protocol), slots, key, namespace, reader, writer, initial),
                Self::parking_id(*final(protocol)) == Self::parking_id(*old(protocol)),
                idle.is_some() == Self::parking_id(*old(protocol)).is_some(),
                matches_idle_parking(idle, Self::parking_id(*old(protocol))),
                idle.is_some() ==> !Self::parking_start_available(*final(protocol));

        /// A held front of this reader that the next poll consumes: the exact front the reader has
        /// claimed, at the protocol's slots and visible to the polling thread. No front of a storage
        /// without a peek is ready.
        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        spec fn park_ready(
            protocol: Self::BoundedProtocol, front: <Self::BoundedProtocol as FrontStorage<Self>>::Loan,
            reader: PhysicalReader, view: ThreadView,
        ) -> bool;

        /// A later view of the same thread still sees the held front.
        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        proof fn park_ready_later(
            protocol: Self::BoundedProtocol, front: <Self::BoundedProtocol as FrontStorage<Self>>::Loan,
            reader: PhysicalReader, earlier: ThreadView, later: ThreadView,
        )
            requires Self::park_ready(protocol, front, reader, earlier), later.contains(earlier),
            ensures Self::park_ready(protocol, front, reader, later);

        /// Gives a held front back for good: the reader is parked with the front at the flag and stamp
        /// of its role, so the next holder of the role takes the same front again. It needs one
        /// credit for each invariant it opens.
        #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
        proof fn park_held(
            tracked protocol: &Self::BoundedProtocol,
            tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
            tracked restore_credit: OpenInvariantCredit,
            flag: Loc, stamp: nat, tracked lease: ReaderLease,
            tracked front: <Self::BoundedProtocol as FrontStorage<Self>>::Loan, tracked seen: ViewSeen,
        ) -> (tracked out: (ReaderLease, ViewSeen))
            requires
                Self::park_ready(*protocol, front, lease.physical(), seen@),
                lease.held_parkable(flag, stamp, Self::parking_id(*protocol)),
                seen@.contains(lease.required_view()),
            ensures
                out.0.parked_ready(flag, stamp), out.0.same_lease(&lease),
                out.1@.contains(seen@), out.1@.contains(out.0.required_view()),
            opens_invariants any;

        fn allocate_empty(
            len: usize,
            key: AllocationKey,
            initialization: &mut Tracked<Option<Self::Initialization>>,
        ) -> (slots: Box<[Self]>)
            requires old(initialization)@.is_none(),
            ensures
                slots@.len() == len,
                final(initialization)@.is_some(),
                Self::slots_initialized(slots@, final(initialization)@.unwrap());
    }

    }
}

#[cfg(verus_keep_ghost)]
use super::compact_payload::HeldCompactFront;
#[cfg(verus_keep_ghost)]
use super::compact_payload::parked_front::ParkedCompactFront;
#[cfg(verus_keep_ghost)]
use super::link_clear::LinkWord;
#[cfg(verus_keep_ghost)]
use super::retirement::sealed::SlotRetirement;
use super::{CompactPointer, PointerSlot, TaggedSlot, compact_allocation, tagged_allocation};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadFloor;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use sealed::{AllocationKey, Sealed};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::compact_payload::ParkingReceipt;

verus! {

impl<T> sealed::FrontStorage<TaggedSlot<T>> for super::tagged_payload::TaggedBoundedState<T> {
    type Loan = ();
}

impl<T: CompactPointer> sealed::FrontStorage<PointerSlot<T>> for super::compact_payload::CompactBoundedState<T> {
    type Loan = super::boxed_storage::CompactFrontLoan<T>;
}

impl<T> Sealed for TaggedSlot<T> {
    type Initialization = tagged_allocation::TaggedInitialization<T>;
    type BoundedProtocol = super::tagged_payload::TaggedBoundedState<T>;

    type Quiescent = super::boxed_storage::TaggedQuiescent<T>;

    type Offered = super::boxed_storage::TaggedOffer<T>;

    closed spec fn quiescent_registry_id(quiescent: Self::Quiescent) -> InstanceId { quiescent.registry_id() }

    closed spec fn protocol_registry(protocol: Self::BoundedProtocol) -> InstanceId { protocol.registry_id() }

    closed spec fn offered_registry(offered: Self::Offered) -> InstanceId { offered.registry() }

    closed spec fn offered_ticket(offered: Self::Offered) -> int { offered.ticket() }

    closed spec fn offered_item(offered: Self::Offered) -> <Self as SlotRetirement>::Item {
        offered.item()
    }

    proof fn quiescent_offered_is_item(tracked quiescent: &Self::Quiescent, tracked offered: &Self::Offered) {
        assert(Self::quiescent_valid(*quiescent) == quiescent.valid());
        assert(Self::quiescent_registry_id(*quiescent) == quiescent.registry_id());
        assert(Self::offered_registry(*offered) == offered.registry());
        assert(Self::offered_ticket(*offered) == offered.ticket());
        assert(Self::offered_item(*offered) == offered.item());
        assert(Self::quiescent_first(*quiescent) == quiescent.first());
        assert(Self::quiescent_end(*quiescent) == quiescent.end());
        assert(Self::quiescent_items(*quiescent) == quiescent.items());
        quiescent.offered_is_item(offered)
    }

    closed spec fn quiescent_valid(quiescent: Self::Quiescent) -> bool { quiescent.valid() }

    closed spec fn quiescent_slots(quiescent: Self::Quiescent) -> Seq<Self> { quiescent.slot_values() }

    closed spec fn quiescent_items(quiescent: Self::Quiescent) -> Map<int, <Self as SlotRetirement>::Item> {
        quiescent.items()
    }

    closed spec fn quiescent_writer_seen(quiescent: Self::Quiescent) -> ThreadView { quiescent.writer_seen() }

    closed spec fn quiescent_reader_seen(quiescent: Self::Quiescent) -> ThreadView { quiescent.reader_seen() }

    closed spec fn quiescent_first(quiescent: Self::Quiescent) -> int { quiescent.first() }

    closed spec fn quiescent_end(quiescent: Self::Quiescent) -> int { quiescent.end() }

    proof fn quiescent_covered_from_views(quiescent: Self::Quiescent, seen: ThreadView) {
        assert(Self::quiescent_valid(quiescent) == quiescent.valid());
        assert(Self::quiescent_writer_seen(quiescent) == quiescent.writer_seen());
        assert(Self::quiescent_reader_seen(quiescent) == quiescent.reader_seen());
        quiescent.covered_from_views(seen);
        assert(Self::quiescent_covered(quiescent, seen) == quiescent.covered_by(seen));
    }

    proof fn quiescent_items_cover_window(quiescent: Self::Quiescent) {
        quiescent.items_cover_window()
    }

    closed spec fn quiescent_covered(quiescent: Self::Quiescent, seen: ThreadView) -> bool {
        quiescent.covered_by(seen)
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn quiesce_slots(
        tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader_id: Loc, writer_id: Loc, initial: ThreadView,
        tracked writer: PhysicalWriter, tracked reader: Option<PhysicalReader>,
        tracked receipt: Option<ParkedReceipt>,
    ) -> (tracked out: Self::Quiescent) {
        assert(Self::bounded_slots_match(protocol, slots, key, namespace, reader_id, writer_id, initial));
        assert(protocol.matches_physical_slots());
        assert(protocol.slot_values() == slots);
        assert(Self::reader_parking(protocol) == protocol.reader_parking_id());
        sealed::quiescent_inputs(writer, reader, receipt, protocol.reader_parking_id(), reader_id);
        assert(protocol.writer_id() == writer_id && protocol.reader_id() == reader_id);
        protocol.quiesce(writer, reader, receipt)
    }

    proof fn terminal_of_quiescent(tracked quiescent: Self::Quiescent, seen: ThreadView)
        -> (tracked out: <Self as SlotRetirement>::Terminal)
    {
        quiescent.into_terminal(seen)
    }

    closed spec fn physical_cell(slot: Self) -> CellId { slot.bounded_word() }

    proof fn physical_is_link_word(slot: Self) {
        slot.bounded_word_is_tag();
        super::link_clear::expose_tagged_link_words(&slot, 0u8);
    }

    closed spec fn parking_start_available(protocol: Self::BoundedProtocol) -> bool { true }

    closed spec fn parking_id(_protocol: Self::BoundedProtocol) -> Option<Loc> { None }

    closed spec fn reader_parking(protocol: Self::BoundedProtocol) -> Loc { protocol.reader_parking_id() }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    closed spec fn bounded_slots_match(
        protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> bool {
        &&& protocol.slot_values() == slots
        &&& protocol.window_key() == key
        &&& protocol.namespace() == namespace
        &&& protocol.reader_id() == reader &&& protocol.writer_id() == writer
        &&& protocol.initial_view() == initial
        &&& protocol.matches_physical_slots()
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn start_bounded_slots(
        slots: Seq<Self>, key: BoundedKey, namespace: int, floor: HeadFloor, tracked seen: ViewSeen,
        tracked allocation_seen: ViewSeen, tracked initialization: Self::Initialization, tracked window: Window<()>,
    ) -> (tracked out: (Self::BoundedProtocol, PhysicalReader, ViewSeen, PhysicalWriter)) {
        let ghost cell = |slot: Self| Self::physical_cell(slot);
        let ghost cells = sealed::physical_cells(slots, cell);
        sealed::slot_start_parts(key, floor, seen@, cells, window);
        tagged_initialization_matches(slots, initialization);
        assert forall |i: usize| i < slots.len() implies
            #[trigger] slots[i as int].bounded_word() == key.cells[i as int] by {
            assert(cells[i as int] == cell(slots[i as int]));
            assert(cell(slots[i as int]) == Self::physical_cell(slots[i as int]));
            tagged_physical_cell_matches(slots[i as int]);
        };
        let tracked out = Self::BoundedProtocol::start_slots(slots, key, namespace, floor, seen, allocation_seen, initialization, window);
        sealed::record_slot_progress(out.1, out.2@, out.3, window, floor, seen@);
        out
    }

    #[allow(private_interfaces, reason = "the sealed initializer supplies erased parking custody")]
    proof fn move_held_parking(
        tracked protocol: &mut Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked idle: Option<ParkingReceipt>) {
        sealed::idle_parking_parts(None, Self::parking_id(*old(protocol)));
        None
    }

    closed spec fn park_ready(
        _protocol: Self::BoundedProtocol, _front: (), _reader: PhysicalReader, _view: ThreadView,
    ) -> bool { false }

    proof fn park_ready_later(
        protocol: Self::BoundedProtocol, front: (), reader: PhysicalReader, earlier: ThreadView, later: ThreadView,
    ) {}

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn park_held(
        tracked protocol: &Self::BoundedProtocol,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked restore_credit: OpenInvariantCredit,
        flag: Loc, stamp: nat, tracked lease: ReaderLease, tracked front: (), tracked seen: ViewSeen,
    ) -> (tracked out: (ReaderLease, ViewSeen)) {
        assert(false);
        (lease, seen)
    }

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        tagged_allocation::initialized_tagged(slots, initialization.0, initialization.1@)
    }

    closed spec fn slots_vacant(slots: Seq<Self>, vacancy: Self::Initialization) -> bool {
        tagged_allocation::vacant_tagged(slots, vacancy)
    }

    closed spec fn vacancy_view(vacancy: Self::Initialization) -> ThreadView {
        vacancy.1@
    }

    proof fn vacancy_seen(tracked rest: &Self::Initialization) -> (tracked seen: ViewSeen) {
        rest.1
    }

    proof fn initial_vacancies(slots: Seq<Self>, initial: Self::Initialization) {
        tagged_allocation::initial_tagged_vacancies(slots, initial);
    }

    closed spec fn slots_unpacked(
        slots: Seq<Self>,
        cells: Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        points: Map<usize, AtomicPointsTo<u8>>,
        empties: Map<usize, nat>,
        seen: ThreadView,
    ) -> bool {
        tagged_allocation::unpacked_tagged(slots, cells, points, empties, seen)
    }

    proof fn unpack_initial_slots(
        slots: Seq<Self>, tracked initial: Self::Initialization,
    ) -> (tracked out: (
        Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        Map<usize, AtomicPointsTo<u8>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    )) {
        let tracked out = tagged_allocation::unpack_tagged_initial(slots, initial);
        assert forall|i: usize| #![trigger out.0[i]] #![trigger out.1[i]] i < slots.len() implies {
            &&& Self::link_cell_vacant(slots, i, out.0[i].value())
            &&& out.3@.contains(out.0[i].thread_view())
            &&& out.1[i].loc() == slots[i as int].link_location()
            &&& out.1[i].hist().contains_timestamp(out.2@[i])
            &&& out.1[i].hist().is_singleton(out.2@[i], (Self::link_vacancy(), out.1[i].hist().thread_view(out.2@[i])))
            &&& out.1[i].get_timestamp(out.3@) matches Some(seen) && out.2@[i] <= seen
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
            &&& out.1[i].hist().is_max_timestamp(out.2@[i])
            &&& out.1[i].get_timestamp(out.1[i].hist().thread_view(out.2@[i])) matches Some(ts) && out.2@[i] <= ts
        } by {
            assert(out.0.contains_key(i) && out.1.contains_key(i));
            super::link_clear::expose_tagged_link_words(&slots[i as int], 0u8);
        };
        out
    }

    proof fn repack_initial_slots(
        slots: Seq<Self>,
        tracked cells: Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        tracked points: Map<usize, AtomicPointsTo<u8>>,
        empties: Map<usize, nat>,
        tracked seen: ViewSeen,
    ) -> (tracked init: Self::Initialization) {
        tagged_allocation::repack_tagged_initial(slots, (cells, points, Ghost(empties), seen))
    }

    type VacantSlot = tagged_allocation::TaggedVacantSlot<T>;

    closed spec fn slot_vacant(slots: Seq<Self>, index: usize, slot: Self::VacantSlot, seen: ThreadView) -> bool {
        tagged_allocation::tagged_entry_vacant(slots[index as int], slot, seen)
    }

    closed spec fn vacant_but_all(slots: Seq<Self>, vacant: Map<usize, Self::VacantSlot>, seen: ThreadView, index: usize) -> bool {
        (forall |i: usize| #[trigger] vacant.contains_key(i) <==> (i < slots.len() && i != index))
        && (forall |i: usize| i < slots.len() && i != index ==> tagged_allocation::tagged_entry_vacant(slots[i as int], #[trigger] vacant[i], seen))
    }

    proof fn assemble_but(
        slots: Seq<Self>, tracked vacant: Map<usize, Self::VacantSlot>, tracked seen: ViewSeen, index: usize,
    ) -> (tracked rest: Self::Initialization) {
        let tracked rest = tagged_allocation::assemble_tagged_but(slots, vacant, seen, index);
        assert(Self::slots_vacant_but(slots, rest, index));
        rest
    }

    proof fn take_slot(slots: Seq<Self>, tracked full: Self::Initialization, index: usize)
        -> (tracked taken: (Self::Initialization, Self::VacantSlot)) {
        let tracked (rest, slot) = tagged_allocation::take_tagged_slot(slots, full, index);
        assert(Self::slots_vacant_but(slots, rest, index));
        (rest, slot)
    }

    type LinkCell = tagged_allocation::LinkPayload<T>;

    closed spec fn slots_vacant_but(slots: Seq<Self>, rest: Self::Initialization, index: usize) -> bool {
        tagged_allocation::vacant_tagged_but(slots, rest, index)
    }

    closed spec fn link_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell) -> bool {
        cell.id() == slots[index as int].value.id() && cell.is_uninit()
    }

    proof fn slot_parts(slots: Seq<Self>, index: usize, tracked slot: Self::VacantSlot, seen: ThreadView)
        -> (tracked parts: (Self::LinkCell, AtomicPointsTo<u8>, Ghost<nat>)) {
        super::link_clear::expose_tagged_link_words(&slots[index as int], 0u8);
        tagged_allocation::tagged_slot_parts(slots[index as int], slot, seen)
    }

    proof fn complete_vacancy(
        slots: Seq<Self>, tracked rest: Self::Initialization, index: usize,
        tracked cell: Self::LinkCell, tracked tag: AtomicPointsTo<u8>, stamp: nat, tracked seen: ViewSeen,
    ) -> (tracked full: Self::Initialization) {
        super::link_clear::expose_tagged_link_words(&slots[index as int], 0u8);
        tagged_allocation::complete_tagged_vacancy(slots, rest, index, cell, tag, stamp, seen)
    }

    fn allocate_empty(
        len: usize,
        _key: AllocationKey,
        _initialization: &mut Tracked<Option<Self::Initialization>>,
    ) -> Box<[Self]> {
        let (slots, Tracked(rights)) = tagged_allocation::boxed_tagged(len);
        proof { *_initialization.borrow_mut() = Some(rights); }
        slots
    }
}

impl<T: CompactPointer> Sealed for PointerSlot<T> {
    type Initialization = compact_allocation::CompactInitialization;
    type BoundedProtocol = super::compact_payload::CompactBoundedState<T>;

    type Quiescent = super::boxed_storage::CompactQuiescent<T>;

    type Offered = super::boxed_storage::CompactOffer<T>;

    closed spec fn quiescent_registry_id(quiescent: Self::Quiescent) -> InstanceId { quiescent.registry_id() }

    closed spec fn protocol_registry(protocol: Self::BoundedProtocol) -> InstanceId { protocol.registry_id() }

    closed spec fn offered_registry(offered: Self::Offered) -> InstanceId { offered.registry() }

    closed spec fn offered_ticket(offered: Self::Offered) -> int { offered.ticket() }

    closed spec fn offered_item(offered: Self::Offered) -> <Self as SlotRetirement>::Item {
        offered.item()
    }

    proof fn quiescent_offered_is_item(tracked quiescent: &Self::Quiescent, tracked offered: &Self::Offered) {
        assert(Self::quiescent_valid(*quiescent) == quiescent.valid());
        assert(Self::quiescent_registry_id(*quiescent) == quiescent.registry_id());
        assert(Self::offered_registry(*offered) == offered.registry());
        assert(Self::offered_ticket(*offered) == offered.ticket());
        assert(Self::offered_item(*offered) == offered.item());
        assert(Self::quiescent_first(*quiescent) == quiescent.first());
        assert(Self::quiescent_end(*quiescent) == quiescent.end());
        assert(Self::quiescent_items(*quiescent) == quiescent.items());
        quiescent.offered_is_item(offered)
    }

    closed spec fn quiescent_valid(quiescent: Self::Quiescent) -> bool { quiescent.valid() }

    closed spec fn quiescent_slots(quiescent: Self::Quiescent) -> Seq<Self> { quiescent.slot_values() }

    closed spec fn quiescent_items(quiescent: Self::Quiescent) -> Map<int, <Self as SlotRetirement>::Item> {
        quiescent.items()
    }

    closed spec fn quiescent_writer_seen(quiescent: Self::Quiescent) -> ThreadView { quiescent.writer_seen() }

    closed spec fn quiescent_reader_seen(quiescent: Self::Quiescent) -> ThreadView { quiescent.reader_seen() }

    closed spec fn quiescent_first(quiescent: Self::Quiescent) -> int { quiescent.first() }

    closed spec fn quiescent_end(quiescent: Self::Quiescent) -> int { quiescent.end() }

    proof fn quiescent_covered_from_views(quiescent: Self::Quiescent, seen: ThreadView) {
        assert(Self::quiescent_valid(quiescent) == quiescent.valid());
        assert(Self::quiescent_writer_seen(quiescent) == quiescent.writer_seen());
        assert(Self::quiescent_reader_seen(quiescent) == quiescent.reader_seen());
        quiescent.covered_from_views(seen);
        assert(Self::quiescent_covered(quiescent, seen) == quiescent.covered_by(seen));
    }

    proof fn quiescent_items_cover_window(quiescent: Self::Quiescent) {
        quiescent.items_cover_window()
    }

    closed spec fn quiescent_covered(quiescent: Self::Quiescent, seen: ThreadView) -> bool {
        quiescent.covered_by(seen)
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn quiesce_slots(
        tracked protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader_id: Loc, writer_id: Loc, initial: ThreadView,
        tracked writer: PhysicalWriter, tracked reader: Option<PhysicalReader>,
        tracked receipt: Option<ParkedReceipt>,
    ) -> (tracked out: Self::Quiescent) {
        assert(Self::bounded_slots_match(protocol, slots, key, namespace, reader_id, writer_id, initial));
        assert(protocol.matches_physical_slots());
        assert(protocol.slot_values() == slots);
        assert(Self::reader_parking(protocol) == protocol.reader_parking_id());
        sealed::quiescent_inputs(writer, reader, receipt, protocol.reader_parking_id(), reader_id);
        assert(protocol.writer_id() == writer_id && protocol.reader_id() == reader_id);
        protocol.quiesce(writer, reader, receipt, None)
    }

    proof fn terminal_of_quiescent(tracked quiescent: Self::Quiescent, seen: ThreadView)
        -> (tracked out: <Self as SlotRetirement>::Terminal)
    {
        quiescent.into_terminal(seen)
    }

    closed spec fn physical_cell(slot: Self) -> CellId { slot.bounded_word() }

    proof fn physical_is_link_word(slot: Self) {
        slot.bounded_word_is_tag();
        super::link_clear::expose_compact_link_words(&slot, ptr::null_mut::<u8>());
    }

    closed spec fn parking_start_available(protocol: Self::BoundedProtocol) -> bool {
        protocol.has_parking_start()
    }

    closed spec fn parking_id(protocol: Self::BoundedProtocol) -> Option<Loc> {
        Some(protocol.parking_identity())
    }

    closed spec fn reader_parking(protocol: Self::BoundedProtocol) -> Loc { protocol.reader_parking_id() }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    closed spec fn bounded_slots_match(
        protocol: Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> bool {
        &&& protocol.slot_values() == slots
        &&& protocol.window_key() == key
        &&& protocol.namespace() == namespace
        &&& protocol.reader_id() == reader &&& protocol.writer_id() == writer
        &&& protocol.initial_view() == initial
        &&& protocol.matches_physical_slots()
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn start_bounded_slots(
        slots: Seq<Self>, key: BoundedKey, namespace: int, floor: HeadFloor, tracked seen: ViewSeen,
        tracked allocation_seen: ViewSeen, tracked initialization: Self::Initialization, tracked window: Window<()>,
    ) -> (tracked out: (Self::BoundedProtocol, PhysicalReader, ViewSeen, PhysicalWriter)) {
        let ghost cell = |slot: Self| Self::physical_cell(slot);
        let ghost cells = sealed::physical_cells(slots, cell);
        sealed::slot_start_parts(key, floor, seen@, cells, window);
        compact_initialization_matches(slots, initialization);
        assert forall |i: usize| i < slots.len() implies
            #[trigger] slots[i as int].bounded_word() == key.cells[i as int] by {
            assert(cells[i as int] == cell(slots[i as int]));
            assert(cell(slots[i as int]) == Self::physical_cell(slots[i as int]));
            compact_physical_cell_matches(slots[i as int]);
        };
        let tracked out = Self::BoundedProtocol::start_slots(slots, key, namespace, floor, seen, allocation_seen, initialization, window);
        sealed::record_slot_progress(out.1, out.2@, out.3, window, floor, seen@);
        out
    }

    #[allow(private_interfaces, reason = "the sealed initializer supplies erased parking custody")]
    proof fn move_held_parking(
        tracked protocol: &mut Self::BoundedProtocol, slots: Seq<Self>, key: BoundedKey,
        namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
    ) -> (tracked idle: Option<ParkingReceipt>) {
        compact_bounded_slots_match(*protocol, slots, key, namespace, reader, writer, initial);
        let tracked idle = protocol.take_parking_start();
        bind_compact_bounded_slots(*protocol, slots, key, namespace, reader, writer, initial);
        sealed::idle_parking_parts(Some(idle), Self::parking_id(*protocol));
        Some(idle)
    }

    closed spec fn park_ready(
        protocol: Self::BoundedProtocol, front: HeldCompactFront<T>, reader: PhysicalReader, view: ThreadView,
    ) -> bool {
        front.held_ready_at(&protocol, reader, view)
    }

    proof fn park_ready_later(
        protocol: Self::BoundedProtocol, front: HeldCompactFront<T>, reader: PhysicalReader,
        earlier: ThreadView, later: ThreadView,
    ) {
        front.held_ready_later(&protocol, reader, earlier, later);
    }

    #[allow(private_interfaces, reason = "the sealed proof contract uses only queue-local permissions")]
    proof fn park_held(
        tracked protocol: &Self::BoundedProtocol,
        tracked view_credit: OpenInvariantCredit, tracked store_credit: OpenInvariantCredit,
        tracked restore_credit: OpenInvariantCredit,
        flag: Loc, stamp: nat, tracked lease: ReaderLease, tracked front: HeldCompactFront<T>,
        tracked seen: ViewSeen,
    ) -> (tracked out: (ReaderLease, ViewSeen)) {
        ParkedCompactFront::park_held(
            protocol, view_credit, store_credit, restore_credit, flag, stamp, lease, front, seen,
        )
    }

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        compact_allocation::initialized_compact(slots, initialization.0, initialization.1@)
    }

    closed spec fn slots_vacant(slots: Seq<Self>, vacancy: Self::Initialization) -> bool {
        compact_allocation::vacant_compact(slots, vacancy)
    }

    closed spec fn vacancy_view(vacancy: Self::Initialization) -> ThreadView {
        vacancy.1@
    }

    proof fn vacancy_seen(tracked rest: &Self::Initialization) -> (tracked seen: ViewSeen) {
        rest.1
    }

    proof fn initial_vacancies(slots: Seq<Self>, initial: Self::Initialization) {
        compact_allocation::initial_compact_vacancies(slots, initial);
    }

    closed spec fn slots_unpacked(
        slots: Seq<Self>,
        cells: Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        points: Map<usize, AtomicPointsTo<*mut u8>>,
        empties: Map<usize, nat>,
        seen: ThreadView,
    ) -> bool {
        compact_allocation::unpacked_compact(slots, cells, points, empties, seen)
    }

    proof fn unpack_initial_slots(
        slots: Seq<Self>, tracked initial: Self::Initialization,
    ) -> (tracked out: (
        Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        Map<usize, AtomicPointsTo<*mut u8>>,
        Ghost<Map<usize, nat>>,
        ViewSeen,
    )) {
        let tracked out = compact_allocation::unpack_compact_initial(slots, initial);
        assert forall|i: usize| #![trigger out.0[i]] #![trigger out.1[i]] i < slots.len() implies {
            &&& Self::link_cell_vacant(slots, i, out.0[i].value())
            &&& out.3@.contains(out.0[i].thread_view())
            &&& out.1[i].loc() == slots[i as int].link_location()
            &&& out.1[i].hist().contains_timestamp(out.2@[i])
            &&& out.1[i].hist().is_singleton(out.2@[i], (Self::link_vacancy(), out.1[i].hist().thread_view(out.2@[i])))
            &&& out.1[i].get_timestamp(out.3@) matches Some(seen) && out.2@[i] <= seen
            &&& out.3@.contains(out.1[i].hist().thread_view(out.2@[i]))
            &&& out.1[i].hist().is_max_timestamp(out.2@[i])
            &&& out.1[i].get_timestamp(out.1[i].hist().thread_view(out.2@[i])) matches Some(ts) && out.2@[i] <= ts
        } by {
            assert(out.0.contains_key(i) && out.1.contains_key(i));
            super::link_clear::expose_compact_link_words(&slots[i as int], ptr::null_mut::<u8>());
        };
        out
    }

    proof fn repack_initial_slots(
        slots: Seq<Self>,
        tracked cells: Map<usize, euhedral_weak_memory::thread_view::ViewAt<Self::LinkCell>>,
        tracked points: Map<usize, AtomicPointsTo<*mut u8>>,
        empties: Map<usize, nat>,
        tracked seen: ViewSeen,
    ) -> (tracked init: Self::Initialization) {
        compact_allocation::repack_compact_initial(slots, (cells, points, Ghost(empties), seen))
    }

    type VacantSlot = compact_allocation::CompactVacantSlot;

    closed spec fn slot_vacant(slots: Seq<Self>, index: usize, slot: Self::VacantSlot, seen: ThreadView) -> bool {
        compact_allocation::compact_entry_vacant(slots[index as int], slot, seen)
    }

    closed spec fn vacant_but_all(slots: Seq<Self>, vacant: Map<usize, Self::VacantSlot>, seen: ThreadView, index: usize) -> bool {
        (forall |i: usize| #[trigger] vacant.contains_key(i) <==> (i < slots.len() && i != index))
        && (forall |i: usize| i < slots.len() && i != index ==> compact_allocation::compact_entry_vacant(slots[i as int], #[trigger] vacant[i], seen))
    }

    proof fn assemble_but(
        slots: Seq<Self>, tracked vacant: Map<usize, Self::VacantSlot>, tracked seen: ViewSeen, index: usize,
    ) -> (tracked rest: Self::Initialization) {
        let tracked rest = compact_allocation::assemble_compact_but(slots, vacant, seen, index);
        assert(Self::slots_vacant_but(slots, rest, index));
        rest
    }

    proof fn take_slot(slots: Seq<Self>, tracked full: Self::Initialization, index: usize)
        -> (tracked taken: (Self::Initialization, Self::VacantSlot)) {
        let tracked (rest, slot) = compact_allocation::take_compact_slot(slots, full, index);
        assert(Self::slots_vacant_but(slots, rest, index));
        (rest, slot)
    }

    type LinkCell = ();

    closed spec fn slots_vacant_but(slots: Seq<Self>, rest: Self::Initialization, index: usize) -> bool {
        compact_allocation::vacant_compact_but(slots, rest, index)
    }

    closed spec fn link_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell) -> bool {
        true
    }

    proof fn slot_parts(slots: Seq<Self>, index: usize, tracked slot: Self::VacantSlot, seen: ThreadView)
        -> (tracked parts: (Self::LinkCell, AtomicPointsTo<*mut u8>, Ghost<nat>)) {
        super::link_clear::expose_compact_link_words(&slots[index as int], ptr::null_mut::<u8>());
        let tracked (point, stamp) = compact_allocation::compact_slot_parts(slots[index as int], slot, seen);
        ((), point, stamp)
    }

    proof fn complete_vacancy(
        slots: Seq<Self>, tracked rest: Self::Initialization, index: usize,
        tracked cell: Self::LinkCell, tracked tag: AtomicPointsTo<*mut u8>, stamp: nat, tracked seen: ViewSeen,
    ) -> (tracked full: Self::Initialization) {
        super::link_clear::expose_compact_link_words(&slots[index as int], ptr::null_mut());
        compact_allocation::complete_compact_vacancy(slots, rest, index, tag, stamp, seen)
    }

    fn allocate_empty(
        len: usize,
        _key: AllocationKey,
        _initialization: &mut Tracked<Option<Self::Initialization>>,
    ) -> Box<[Self]> {
        let (slots, Tracked(rights)) = compact_allocation::boxed_compact(len);
        proof { *_initialization.borrow_mut() = Some(rights); }
        slots
    }
}

pub(super) proof fn expose_tagged_cell_vacant<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, cell: <TaggedSlot<T> as sealed::Sealed>::LinkCell,
)
    requires index < slots.len(),
    ensures
        <TaggedSlot<T> as sealed::Sealed>::link_cell_vacant(slots, index, cell)
            == (cell.id() == slots[index as int].value.id() && cell.is_uninit()),
{}

pub(super) proof fn expose_compact_cell_vacant<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, index: usize, cell: <PointerSlot<T> as sealed::Sealed>::LinkCell,
)
    requires index < slots.len(),
    ensures <PointerSlot<T> as sealed::Sealed>::link_cell_vacant(slots, index, cell),
{}

/// The parking identity the quiescent contract names is the one the tagged protocol carries.
pub(in crate::queues) proof fn tagged_reader_parking<T>(protocol: <TaggedSlot<T> as Sealed>::BoundedProtocol)
    ensures TaggedSlot::<T>::reader_parking(protocol) == protocol.reader_parking_id(),
{}

/// Tagged bounded queues never use legacy compact front parking.
pub(in crate::queues::chunk) proof fn tagged_parking_none<T>(protocol: <TaggedSlot<T> as Sealed>::BoundedProtocol)
    ensures TaggedSlot::<T>::parking_id(protocol).is_none(),
{}

/// Compact bounded queues expose their parking identity through `Sealed::parking_id`.
pub(in crate::queues::chunk) proof fn compact_parking_matches<T: CompactPointer>(
    protocol: <PointerSlot<T> as Sealed>::BoundedProtocol,
)
    ensures PointerSlot::<T>::parking_id(protocol) == Some(protocol.parking_identity()),
{}

/// The parking identity the quiescent contract names is the one the compact protocol carries.
pub(in crate::queues) proof fn compact_reader_parking<T: CompactPointer>(protocol: <PointerSlot<T> as Sealed>::BoundedProtocol)
    ensures PointerSlot::<T>::reader_parking(protocol) == protocol.reader_parking_id(),
{}

pub(in crate::queues) proof fn tagged_bounded_slots_match<T>(
    protocol: <TaggedSlot<T> as Sealed>::BoundedProtocol, slots: Seq<TaggedSlot<T>>, key: BoundedKey,
    namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
)
    requires TaggedSlot::<T>::bounded_slots_match(protocol, slots, key, namespace, reader, writer, initial),
    ensures
        protocol.slot_values() == slots, protocol.window_key() == key, protocol.namespace() == namespace,
        protocol.reader_id() == reader, protocol.writer_id() == writer, protocol.initial_view() == initial,
        protocol.matches_physical_slots(),
{}

pub(in crate::queues) proof fn compact_bounded_slots_match<T: CompactPointer>(
    protocol: <PointerSlot<T> as Sealed>::BoundedProtocol, slots: Seq<PointerSlot<T>>, key: BoundedKey,
    namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
)
    requires PointerSlot::<T>::bounded_slots_match(protocol, slots, key, namespace, reader, writer, initial),
    ensures
        protocol.slot_values() == slots, protocol.window_key() == key, protocol.namespace() == namespace,
        protocol.reader_id() == reader, protocol.writer_id() == writer, protocol.initial_view() == initial,
        protocol.matches_physical_slots(),
{}

pub(in crate::queues) proof fn bind_compact_bounded_slots<T: CompactPointer>(
    protocol: <PointerSlot<T> as Sealed>::BoundedProtocol, slots: Seq<PointerSlot<T>>, key: BoundedKey,
    namespace: int, reader: Loc, writer: Loc, initial: ThreadView,
)
    requires
        protocol.slot_values() == slots, protocol.window_key() == key, protocol.namespace() == namespace,
        protocol.reader_id() == reader, protocol.writer_id() == writer, protocol.initial_view() == initial,
        protocol.matches_physical_slots(),
    ensures PointerSlot::<T>::bounded_slots_match(protocol, slots, key, namespace, reader, writer, initial),
{}

pub(in crate::queues) proof fn tagged_parking_id<T>(protocol: <TaggedSlot<T> as Sealed>::BoundedProtocol)
    ensures TaggedSlot::<T>::parking_id(protocol).is_none(),
{}

pub(in crate::queues) proof fn compact_parking_id<T: CompactPointer>(
    protocol: <PointerSlot<T> as Sealed>::BoundedProtocol,
)
    ensures
        PointerSlot::<T>::parking_id(protocol) == Some(protocol.parking_identity()),
        PointerSlot::<T>::parking_start_available(protocol) == protocol.has_parking_start(),
{}

pub(in crate::queues::chunk) proof fn tagged_physical_cell_matches<T>(slot: TaggedSlot<T>)
    ensures TaggedSlot::<T>::physical_cell(slot) == slot.bounded_word(),
{}

pub(in crate::queues) proof fn tagged_initialization_matches<T>(
    slots: Seq<TaggedSlot<T>>, initialization: tagged_allocation::TaggedInitialization<T>,
)
    ensures
        TaggedSlot::<T>::slots_initialized(slots, initialization)
            == tagged_allocation::initialized_tagged(slots, initialization.0, initialization.1@),
{}

pub(in crate::queues::chunk) proof fn tagged_vacancy_but_matches<T>(
    slots: Seq<TaggedSlot<T>>, rest: tagged_allocation::TaggedInitialization<T>, index: usize,
    cell: tagged_allocation::LinkPayload<T>,
)
    requires index < slots.len(),
    ensures
        <TaggedSlot<T> as super::link_clear::LinkWord>::link_vacancy() == super::EMPTY,
        <TaggedSlot<T> as super::link_clear::LinkWord>::link_location(&slots[index as int]) == slots[index as int].state.loc(),
        TaggedSlot::<T>::vacancy_view(rest) == rest.1@,
        TaggedSlot::<T>::slots_vacant_but(slots, rest, index)
            == tagged_allocation::vacant_tagged_but(slots, rest, index),
        TaggedSlot::<T>::link_cell_vacant(slots, index, cell)
            == (cell.id() == slots[index as int].value.id() && cell.is_uninit()),
{
    super::link_clear::expose_tagged_link_words(&slots[index as int], 0u8);
}

pub(in crate::queues::chunk) proof fn tagged_vacant_matches<T>(
    slots: Seq<TaggedSlot<T>>, vacancy: tagged_allocation::TaggedInitialization<T>,
)
    ensures
        TaggedSlot::<T>::slots_vacant(slots, vacancy) == tagged_allocation::vacant_tagged(slots, vacancy),
        TaggedSlot::<T>::vacancy_view(vacancy) == vacancy.1@,
{}

pub(in crate::queues::chunk) proof fn compact_vacant_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, vacancy: compact_allocation::CompactInitialization, index: usize,
)
    requires index < slots.len(),
    ensures
        PointerSlot::<T>::slots_vacant(slots, vacancy) == compact_allocation::vacant_compact(slots, vacancy),
        PointerSlot::<T>::vacancy_view(vacancy) == vacancy.1@,
        PointerSlot::<T>::link_cell_vacant(slots, index, ()),
        <PointerSlot<T> as super::link_clear::LinkWord>::link_vacancy() == core::ptr::null_mut::<u8>(),
{
    super::link_clear::expose_compact_link_words(&slots[index as int], core::ptr::null_mut::<u8>());
}

pub(in crate::queues::chunk) proof fn compact_vacancy_but_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, rest: compact_allocation::CompactInitialization, index: usize,
)
    requires index < slots.len(),
    ensures
        <PointerSlot<T> as super::link_clear::LinkWord>::link_vacancy() == ptr::null_mut::<u8>(),
        <PointerSlot<T> as super::link_clear::LinkWord>::link_location(&slots[index as int]) == slots[index as int].ptr.loc(),
        PointerSlot::<T>::vacancy_view(rest) == rest.1@,
        PointerSlot::<T>::slots_vacant_but(slots, rest, index)
            == compact_allocation::vacant_compact_but(slots, rest, index),
        PointerSlot::<T>::link_cell_vacant(slots, index, ()),
{
    super::link_clear::expose_compact_link_words(&slots[index as int], ptr::null_mut::<u8>());
}

pub(in crate::queues::chunk) proof fn compact_physical_cell_matches<T: CompactPointer>(slot: PointerSlot<T>)
    ensures PointerSlot::<T>::physical_cell(slot) == slot.bounded_word(),
{}

/// A front that is held ready at the core's protocol is held ready in the sealed sense.
pub(in crate::queues) proof fn compact_held_ready<T: CompactPointer>(
    core: &crate::queues::core::Core<T, PointerSlot<T>>, front: HeldCompactFront<T>,
    reader: PhysicalReader, view: ThreadView,
)
    requires
        front.at_core(core, reader), front.repeats(&core.compact_bounded_protocol(), reader),
        front.visible(view),
    ensures PointerSlot::<T>::park_ready(core.compact_bounded_protocol(), front, reader, view),
{
    front.held_ready_from_core(core, reader, view);
}

pub(in crate::queues) proof fn tagged_initialized_is_vacant<T>(
    slots: Seq<TaggedSlot<T>>, init: tagged_allocation::TaggedInitialization<T>,
)
    requires TaggedSlot::<T>::slots_initialized(slots, init),
    ensures
        TaggedSlot::<T>::slots_vacant(slots, init),
        TaggedSlot::<T>::vacancy_view(init) == init.1@,
{
    tagged_initialization_matches(slots, init);
    tagged_allocation::initialized_tagged_is_vacant(slots, init);
    tagged_vacant_matches(slots, init);
}

pub(in crate::queues) proof fn compact_initialized_is_vacant<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, init: compact_allocation::CompactInitialization,
)
    requires PointerSlot::<T>::slots_initialized(slots, init), slots.len() > 0,
    ensures
        PointerSlot::<T>::slots_vacant(slots, init),
        PointerSlot::<T>::vacancy_view(init) == init.1@,
{
    compact_initialization_matches(slots, init);
    compact_allocation::initialized_compact_is_vacant(slots, init);
    compact_vacant_matches(slots, init, 0);
}

pub(in crate::queues) proof fn compact_initialization_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, initialization: compact_allocation::CompactInitialization,
)
    ensures
        PointerSlot::<T>::slots_initialized(slots, initialization)
            == compact_allocation::initialized_compact(slots, initialization.0, initialization.1@),
{}

pub(in crate::queues::chunk) proof fn expose_tagged_vacancy_spec<T>(
    slots: Seq<TaggedSlot<T>>, vacancy: tagged_allocation::TaggedInitialization<T>,
)
    ensures
        TaggedSlot::<T>::slots_vacant(slots, vacancy) == tagged_allocation::vacant_tagged(slots, vacancy),
        TaggedSlot::<T>::vacancy_view(vacancy) == vacancy.1@,
{}

pub(in crate::queues::chunk) proof fn expose_compact_vacancy_spec<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, vacancy: compact_allocation::CompactInitialization,
)
    ensures
        PointerSlot::<T>::slots_vacant(slots, vacancy) == compact_allocation::vacant_compact(slots, vacancy),
        PointerSlot::<T>::vacancy_view(vacancy) == vacancy.1@,
{}

pub(in crate::queues::chunk) proof fn expose_tagged_protocol_registry<T>(
    protocol: super::tagged_payload::TaggedBoundedState<T>,
)
    ensures TaggedSlot::<T>::protocol_registry(protocol) == protocol.registry_id(),
{}

pub(in crate::queues::chunk) proof fn expose_compact_protocol_registry<T: CompactPointer>(
    protocol: super::compact_payload::CompactBoundedState<T>,
)
    ensures PointerSlot::<T>::protocol_registry(protocol) == protocol.registry_id(),
{}

} // verus!

#[verus_verify]
#[verus_spec(slots =>
    with -> initialization: Tracked<S::Initialization>
    ensures slots@.len() == len, S::slots_initialized(slots@, initialization@),
)]
pub(super) fn boxed_empty<S: Sealed>(len: usize) -> Box<[S]> {
    let mut initialization = verus_exec_expr! { Tracked(None) };
    let slots = S::allocate_empty(len, sealed::key(), &mut initialization);
    proof_decl! { let tracked initialized = initialization.get().tracked_unwrap(); }
    proof_with! { |= Tracked(initialized) }
    slots
}
