// verus: proven
//! Native allocation of empty slots in either representation.

pub(in crate::queues) mod sealed {
    #[cfg(verus_keep_ghost)]
    use super::super::compact_payload::ParkingReceipt;
    use super::super::link_clear::LinkClearance;
    use super::super::retirement::sealed::SlotRetirement;
    #[cfg(verus_keep_ghost)]
    use crate::queues::consumer_reader::ReaderLease;
    #[cfg(verus_keep_ghost)]
    use crate::queues::sp_access::verus::HeadFloor;
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
    #[cfg(verus_keep_ghost)]
    use vstd::cell::CellId;
    #[cfg(verus_keep_ghost)]
    use vstd::invariant::OpenInvariantCredit;
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::resource::Loc;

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
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use sealed::{AllocationKey, Sealed};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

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

    closed spec fn physical_cell(slot: Self) -> CellId { slot.bounded_word() }

    closed spec fn parking_start_available(protocol: Self::BoundedProtocol) -> bool { true }

    closed spec fn parking_id(_protocol: Self::BoundedProtocol) -> Option<Loc> { None }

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

    closed spec fn physical_cell(slot: Self) -> CellId { slot.bounded_word() }

    closed spec fn parking_start_available(protocol: Self::BoundedProtocol) -> bool {
        protocol.has_parking_start()
    }

    closed spec fn parking_id(protocol: Self::BoundedProtocol) -> Option<Loc> {
        Some(protocol.parking_identity())
    }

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
