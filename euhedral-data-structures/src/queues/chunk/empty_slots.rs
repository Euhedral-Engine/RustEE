// verus: proven
//! Native allocation of empty slots in either representation.

pub(in crate::queues) mod sealed {
    #[cfg(verus_keep_ghost)]
    use super::super::compact_payload::ParkingReceipt;
    use super::super::link_clear::{LinkClearance, LinkPublisher};
    use super::super::retirement::sealed::SlotRetirement;
    #[cfg(verus_keep_ghost)]
    use crate::queues::sp_access::verus::HeadFloor;
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
    #[cfg(verus_keep_ghost)]
    use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
    #[cfg(verus_keep_ghost)]
    use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
    #[cfg(verus_keep_ghost)]
    use vstd::cell::CellId;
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
    pub trait Sealed: Sized + SlotRetirement + LinkClearance + LinkPublisher + super::super::front_selection::FrontSelection {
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
                seen.contains(parts.1.hist().thread_view(parts.2@));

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
            ensures
                Self::slots_vacant(slots, full),
                Self::vacancy_view(full) == seen@;

        spec fn physical_cell(slot: Self) -> CellId;

        /// The word the bounded protocol watches is the slot's LINK word.
        proof fn physical_is_link_word(slot: Self)
            ensures Self::physical_cell(slot) == slot.link_location();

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

use super::{CompactPointer, PointerSlot, TaggedSlot, compact_allocation, tagged_allocation};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::HeadFloor;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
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

    proof fn physical_is_link_word(slot: Self) {
        slot.bounded_word_is_tag();
        super::link_clear::expose_tagged_link_words(&slot, 0u8);
    }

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
