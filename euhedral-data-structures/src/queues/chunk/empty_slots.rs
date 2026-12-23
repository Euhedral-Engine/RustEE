// verus: proven
//! Native allocation of empty slots in either representation.

pub(in crate::queues) mod sealed {
    #[cfg(verus_keep_ghost)]
    use super::super::compact_payload::ParkingReceipt;
    use super::super::link_clear::LinkClearance;
    use super::super::retirement::sealed::SlotRetirement;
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
    use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
    #[cfg(verus_keep_ghost)]
    use vstd::cell::CellId;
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
        &&& reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial })
        &&& writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None })
    }

    pub(in crate::queues) proof fn project_slot_progress(
        reader: PhysicalReader, initial: ThreadView, writer: PhysicalWriter,
        window: Window<()>, floor: HeadFloor, seen: ThreadView,
    )
        requires initial_slot_progress(reader, initial, writer, window, floor, seen),
        ensures
            reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial }),
            writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None }),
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
            reader@ == (ReaderProgress { ticket: 0, published: 0, claim: None, loan_floor: None, parked: false, seen: initial }),
            writer@ == (WriterProgress { tickets: window.tickets, end: 0, reserved: false, seen, floor, pending_refresh: None }),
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
        reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.parked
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
            &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed()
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
                <==> (reader matches Some(r) ==> r.id() == reader_id && !r@.claimed() && !r@.parked),
            receipt_parked(receipt, reader, parking_id, reader_id) <==> ({
                &&& receipt matches Some(c) ==> {
                    &&& reader.is_none()
                    &&& c.id() == parking_id
                    &&& c.mark() matches Some(m) && m.reader == reader_id && !m.progress.claimed()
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
    pub trait Sealed: Sized + SlotRetirement + LinkClearance + super::super::front_selection::FrontSelection {
        type Initialization;
        type BoundedProtocol: FrontStorage<Self>;

        spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool;

        spec fn physical_cell(slot: Self) -> CellId;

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
use super::retirement::sealed::SlotRetirement;
use super::{CompactPointer, PointerSlot, TaggedSlot, compact_allocation, tagged_allocation};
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
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use sealed::{AllocationKey, Sealed};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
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

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        tagged_allocation::initialized_tagged(slots, initialization.0, initialization.1@)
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

    closed spec fn slots_initialized(slots: Seq<Self>, initialization: Self::Initialization) -> bool {
        compact_allocation::initialized_compact(slots, initialization.0, initialization.1@)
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

/// The parking identity the quiescent contract names is the one the tagged protocol carries.
pub(in crate::queues) proof fn tagged_reader_parking<T>(protocol: <TaggedSlot<T> as Sealed>::BoundedProtocol)
    ensures TaggedSlot::<T>::reader_parking(protocol) == protocol.reader_parking_id(),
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

proof fn compact_physical_cell_matches<T: CompactPointer>(slot: PointerSlot<T>)
    ensures PointerSlot::<T>::physical_cell(slot) == slot.bounded_word(),
{}

pub(in crate::queues) proof fn compact_initialization_matches<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, initialization: compact_allocation::CompactInitialization,
)
    ensures
        PointerSlot::<T>::slots_initialized(slots, initialization)
            == compact_allocation::initialized_compact(slots, initialization.0, initialization.1@),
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
