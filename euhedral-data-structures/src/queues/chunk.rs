// verus: proven
//! Ring-buffer chunks, their slots, and the pool that recycles them.

mod assembly;
mod boxed_storage;
pub(super) mod compact_allocation;
pub(super) mod compact_payload;
pub(super) mod empty_slots;
pub(super) mod front_selection;
mod link_clear;
pub(super) mod raw_owner;
mod retirement;
mod reuse;
mod ring;
mod slot_link;
pub(super) mod successor;
pub(super) mod tagged_allocation;
pub(super) mod tagged_payload;
mod trusted_drop;

pub(super) mod spsc_consumer;
pub(super) mod spsc_ops;
pub(in crate::queues) mod unified_consumer;

use std::ptr;
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

use super::sp_access::ChunkEntry;

#[allow(
    unused_imports,
    reason = "the proof builds reach the vacancy specs through this path"
)]
pub(in crate::queues) use assembly::vacancy;
pub(crate) use assembly::{Chunk, ChunkPool};
pub(super) use boxed_storage::ReceiverFront;
pub(crate) use boxed_storage::bounded_mp_types;
use boxed_storage::link_types::{LinkPublication, ReleasedSuccessor, StagedLink};
pub(in crate::queues) use boxed_storage::live_window_types;
pub(in crate::queues) use boxed_storage::spsc_ops_types;
pub use compact_payload::PointerSlot;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{store_relaxed, store_release};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
#[cfg(verus_keep_ghost)]
use front_selection::{
    PriorFront, RetainedPoint, SelectionInvariant, SlotObservation, selection_completed,
    selection_ready,
};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use link_clear::LinkWord;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use retirement::verus::{
    bounded as retirement_bounded, chain as retirement_chain, generation as retirement_generation,
    single as retirement_single, single_chain as retirement_single_chain,
};
use reuse::ring_length;
use ring::Ring;
pub(in crate::queues) use slot_link::mp_consume;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use slot_link::mp_consumer_window;
pub(in crate::queues) use slot_link::returned;
use slot_link::{ByteTag, PointerTag};
use successor::ChunkNext;
pub use tagged_payload::TaggedSlot;
#[cfg(verus_keep_ghost)]
pub(super) use trusted_drop::linked_handoff;
use trusted_drop::{
    Cell, CompactPublished, CompactReadable, Cursor, SlotDropped, TaggedPublished, TaggedReadable,
};

#[cfg(verus_keep_ghost)]
use super::consumer_reader::PhysicalReader;
use super::queue_utils::LINK_ADDRESS;
pub(crate) use super::queue_utils::{EMPTY, FULL, LINK};
#[cfg(verus_keep_ghost)]
use super::verus::bounded_physical::ReaderProgress;
#[cfg(verus_keep_ghost)]
use super::verus::chunk_history::CountSamples;
#[cfg(verus_keep_ghost)]
use super::verus::chunk_window::{IdleRights, RingInvariant};
#[cfg(verus_keep_ghost)]
use super::verus::front_history::{FrontMessage, front_history};
#[cfg(verus_keep_ghost)]
use super::verus::sp_credit::sees_latest;

pub(super) mod bounded_consume;
pub(in crate::queues) mod bounded_mp_ops;
pub(in crate::queues) mod bounded_mp_slot;
pub(super) mod bounded_offer;
mod bounded_read;

/// A pointer-sized owned type that can be stored directly inside a single-word (8-byte on 64-bit)
/// [`PointerSlot`].
///
/// # Safety
///
/// Implementors must guarantee all of the following:
/// - `Self` has the exact same in-memory representation (size, alignment, and bit pattern) as the
///   `*mut u8` returned by [`into_raw`](Self::into_raw) (for example, a `#[repr(transparent)]`
///   wrapper around `NonNull<U>`).
/// - [`into_raw`](Self::into_raw) returns a non-null pointer whose address is at least 2-byte
///   aligned (`raw.addr() & 1 == 0`), so it never collides with `null` (`EMPTY`) or `1` (`LINK`),
///   and preserves full provenance for the owned allocation.
/// - [`from_raw`](Self::from_raw) reconstructs `Self` from a pointer previously returned by
///   [`into_raw`](Self::into_raw) without losing provenance.
/// - Both conversions return normally on valid inputs.
/// - Each conversion preserves the logical item, including its observable pointee state. An
///   in-place shared view of the word returned by `into_raw` must already expose the same item
///   before `from_raw` runs. Recovery preserves the item as it exists at that time, including
///   any changes made through permitted shared access.
/// - Forming an in-place `&Self` over the stored pointer word is valid for the lifetime of
///   the slot borrow.
/// - Shared access must never write to that word, even to store the same bits. It must preserve
///   the pointer's provenance and ownership so [`from_raw`](Self::from_raw) can recover the
///   value after the borrow ends. Shared access may mutate the pointee when Rust's aliasing
///   and synchronization rules permit it.
pub unsafe trait CompactPointer: Sized {
    /// Consumes `self` and returns its non-null, at-least-2-byte-aligned raw pointer.
    /// The in-place shared view of the returned word preserves the logical item.
    fn into_raw(self) -> *mut u8;

    /// Reconstructs `Self` from a raw pointer previously produced by [`into_raw`](Self::into_raw),
    /// preserving the item and any permitted changes made since conversion.
    ///
    /// # Safety
    ///
    /// `ptr` must be the still-owned pointer from the matching [`into_raw`](Self::into_raw)
    /// with its original provenance. All in-place borrows must have ended.
    unsafe fn from_raw(ptr: *mut u8) -> Self;
}

pub(super) use empty_slots::sealed;

verus! {

broadcast use euhedral_weak_memory::atomic_weak::group_view_history;

/// Per-slot publication and access specification shared by [`TaggedSlot`] and [`PointerSlot`].
#[allow(
    private_bounds,
    reason = "the sealed slot trait stays inside the private chunk module"
)]
pub trait SlotSpec<T>: sealed::Sealed + returned::Publisher<T> + Sized {
    type Published;
    type Readable;

    spec fn slot_cell_vacant(slot: Self, cell: Self::LinkCell) -> bool;

    spec fn is_payload_word(word: Self::MarkerWord) -> bool;

    spec fn published_matches(
        published: Self::Published, slot: &Self, tag: AtomicPointsTo<Self::MarkerWord>,
    ) -> bool;

    spec fn published_item(published: Self::Published) -> T;

    spec fn published_staged_view(published: Self::Published) -> ThreadView;

    spec fn published_receipt(published: Self::Published) -> StoreData;

    spec fn published_word(published: Self::Published) -> Self::MarkerWord;

    spec fn readable_matches(
        readable: Self::Readable, slot: &Self, tag: AtomicPointsTo<Self::MarkerWord>,
    ) -> bool;

    spec fn readable_item(readable: Self::Readable) -> T;

    spec fn readable_stamp(readable: Self::Readable) -> nat;

    spec fn readable_view(readable: Self::Readable) -> ThreadView;

    proof fn access_published(
        tracked published: Self::Published, slot: &Self,
        tag: AtomicPointsTo<Self::MarkerWord>, tracked view: ViewSeen,
    ) -> (tracked readable: Self::Readable)
        requires
            Self::published_matches(published, slot, tag),
            view@.contains(Self::published_receipt(published).message_view),
        ensures
            Self::readable_matches(readable, slot, tag),
            Self::readable_item(readable) == Self::published_item(published),
            Self::readable_stamp(readable) == Self::published_receipt(published).timestamp,
            Self::readable_view(readable) == Self::published_receipt(published).message_view;

    proof fn classify_marker_word(&self, word: Self::MarkerWord)
        ensures
            !Self::is_payload_word(Self::link_vacancy()),
            !Self::is_link(Self::link_vacancy()),
            Self::is_link(word) ==> !Self::is_payload_word(word),
            Self::is_payload_word(word) ==> word != Self::link_vacancy() && !Self::is_link(word);

    proof fn match_chunk_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell)
        requires index < slots.len(),
        ensures
            Self::slot_cell_vacant(slots[index as int], cell)
                == Self::link_cell_vacant(slots, index, cell);
}

/// Sealed per-slot operations backing [`SlotStorage<T>`].
#[allow(
    private_bounds,
    private_interfaces,
    reason = "the sealed slot adapter stays inside the private chunk module"
)]
pub trait SlotOps<T>:
    SlotSpec<T>
    + spsc_ops::SpscSlotOps<T>
    + spsc_consumer::SpscConsumerOps<T>
    + unified_consumer::UnifiedConsumerOps<T>
    + bounded_mp_slot::BoundedMpSlotSpec<T>
    + bounded_mp_slot::BoundedMpSlotExec<T>
{
    #[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
    fn initialize_slot() -> (result: (
        Self, Tracked<Self::LinkCell>, Tracked<AtomicPointsTo<Self::MarkerWord>>,
        Tracked<ViewSeen>, Ghost<nat>,
    ))
        ensures
            Self::slot_cell_vacant(result.0, result.1@),
            result.0.link_location() == result.2@.loc(),
            result.2@.hist().is_singleton(result.4@, (Self::link_vacancy(), result.3@@)),
            slot_sees_latest(result.2@, result.3@@, result.4@);

    /// # Safety
    ///
    /// The caller must own this vacant slot.
    unsafe fn publish_slot(
        &self, value: T, Tracked(cell): Tracked<Self::LinkCell>,
        Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(empty_stamp): Ghost<nat>,
    ) -> (published: Tracked<Self::Published>)
        requires
            Self::slot_cell_vacant(*self, cell),
            self.link_location() == old(tag).loc(),
            slot_sees_latest(*old(tag), old(view)@, empty_stamp),
            old(tag).hist().value(empty_stamp) == Self::link_vacancy(),
        ensures
            self.link_location() == final(tag).loc(),
            Self::published_matches(published@, self, *final(tag)),
            Self::published_item(published@) == value,
            Self::published_staged_view(published@).contains(old(view)@),
            final(view)@.contains(old(view)@),
            slot_sees_latest(*final(tag), final(view)@, Self::published_receipt(published@).timestamp),
            Self::is_payload_word(Self::published_word(published@)),
            Self::published_receipt(published@).order == Ordering::Release,
            store_release(
                *old(tag), *final(tag), Self::published_staged_view(published@), final(view)@,
                Self::published_word(published@), Self::published_receipt(published@).timestamp,
                Self::published_receipt(published@).message_view,
            ),
        opens_invariants any
        no_unwind;

    /// # Safety
    ///
    /// The caller must own this vacant slot and have already stored the successor chunk.
    #[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
    unsafe fn link_slot<C>(
        &self, Tracked(point): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>, Tracked(staged): Tracked<StagedLink<C>>,
        Tracked(successor): Tracked<&AtomicPointsTo<*mut C>>, Ghost(vacant): Ghost<nat>,
    ) -> (published: (
        Tracked<LinkPublication<C, Self::MarkerWord>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ))
        requires
            slot_link_ready::<Self, C>(self, *old(point), old(view)@, staged, *successor, vacant),
        ensures
            slot_link_published::<Self, C>(
                *old(point), *final(point), old(view)@, final(view)@, staged, vacant,
                published.0@, published.1@,
            ),
        opens_invariants none
        no_unwind;

    /// # Safety
    ///
    /// The caller must acquire the publication and remain the sole consumer.
    /// For a compact slot every earlier write, including a previous consumer's
    /// clear, must happen before this borrow. Reuse must follow its last use.
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the readable permission and view to the shared borrow"
    )]
    unsafe fn peek_slot<'a>(
        &'a self, Tracked(readable): Tracked<&'a Self::Readable>,
        Tracked(tag): Tracked<&'a AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&'a ViewSeen>,
    ) -> (result: &'a T)
        requires
            Self::readable_matches(*readable, self, *tag),
            slot_sees_latest(*tag, view@, Self::readable_stamp(*readable)),
            view@.contains(Self::readable_view(*readable)),
            tag.covers_messages(Self::readable_stamp(*readable), view@),
        ensures *result == Self::readable_item(*readable),
        opens_invariants none
        no_unwind;

    /// # Safety
    ///
    /// The slot must be `FULL` and the caller the sole consumer.
    #[allow(clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
    unsafe fn take_slot(
        &self, Tracked(readable): Tracked<Self::Readable>,
        Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (result: (
        T, Tracked<ViewAt<Self::LinkCell>>, Ghost<StoreData>, Ghost<ThreadView>, Ghost<ThreadView>,
    ))
        requires
            Self::readable_matches(readable, self, *old(tag)),
            slot_sees_latest(*old(tag), old(view)@, Self::readable_stamp(readable)),
            old(view)@.contains(Self::readable_view(readable)),
        ensures
            result.0 == Self::readable_item(readable),
            self.link_location() == final(tag).loc(),
            Self::slot_cell_vacant(*self, result.1@.value()),
            final(view)@.contains(result.1@.thread_view()),
            result.2@.order == Ordering::Relaxed,
            result.3@.contains(old(view)@),
            final(view)@.contains(result.4@),
            final(view)@.contains(old(view)@),
            slot_sees_latest(*final(tag), final(view)@, result.2@.timestamp),
            Self::readable_stamp(readable) < result.2@.timestamp,
            final(tag).hist().value(result.2@.timestamp) == Self::link_vacancy(),
            slot_front_history(*final(tag), result.2@.timestamp, Self::link_vacancy(), None),
            store_relaxed(
                *old(tag), *final(tag), result.3@, result.4@, Self::link_vacancy(),
                result.2@.timestamp, result.2@.message_view,
            ),
        opens_invariants any
        no_unwind;

    /// # Safety
    ///
    /// The caller must be the sole consumer and the slot must be `LINK`.
    unsafe fn clear_link_slot(
        &self, Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (cleared: Ghost<StoreData>)
        requires self.link_location() == old(tag).loc(),
        ensures
            cleared@.order == Ordering::Relaxed,
            store_relaxed(
                *old(tag), *final(tag), old(view)@, final(view)@, Self::link_vacancy(),
                cleared@.timestamp, cleared@.message_view,
            ),
        opens_invariants none
        no_unwind;

    /// # Safety
    ///
    /// The caller must have exclusive ownership of the slot.
    unsafe fn drop_slot_if_full(
        &mut self, Tracked(tag): Tracked<AtomicPointsTo<Self::MarkerWord>>,
        Tracked(readable): Tracked<Option<Self::Readable>>, Tracked(view): Tracked<ViewSeen>,
        Ghost(tip): Ghost<nat>,
    ) -> (dropped: Tracked<Option<SlotDropped<T>>>)
        requires
            old(self).link_location() == tag.loc(),
            tag.hist().is_max_timestamp(tip),
            readable.is_some() == Self::is_payload_word(tag.hist().value(tip)),
            readable matches Some(full) ==> Self::readable_matches(full, old(self), tag)
                && Self::readable_stamp(full) == tip
                && view@.contains(Self::readable_view(full)),
        ensures
            dropped@.is_some() == readable.is_some(),
            readable matches Some(full)
                ==> dropped@ matches Some(item) && slot_dropped_value(item) == Self::readable_item(full),
        opens_invariants any
        no_unwind;
}

impl<T> SlotSpec<T> for TaggedSlot<T> {
    type Published = TaggedPublished<T>;
    type Readable = TaggedReadable<T>;

    closed spec fn slot_cell_vacant(slot: Self, cell: Self::LinkCell) -> bool {
        cell.id() == slot.value.id() && cell.is_uninit()
    }

    closed spec fn is_payload_word(word: u8) -> bool {
        word == FULL
    }

    closed spec fn published_matches(
        published: Self::Published, slot: &Self, tag: AtomicPointsTo<u8>,
    ) -> bool {
        published.matches(slot, tag)
    }

    closed spec fn published_item(published: Self::Published) -> T {
        published.item()
    }

    closed spec fn published_staged_view(published: Self::Published) -> ThreadView {
        published.staged_view()
    }

    closed spec fn published_receipt(published: Self::Published) -> StoreData {
        published.receipt()
    }

    closed spec fn published_word(_published: Self::Published) -> u8 {
        FULL
    }

    closed spec fn readable_matches(
        readable: Self::Readable, slot: &Self, tag: AtomicPointsTo<u8>,
    ) -> bool {
        readable.matches(slot, tag)
    }

    closed spec fn readable_item(readable: Self::Readable) -> T {
        readable.item()
    }

    closed spec fn readable_stamp(readable: Self::Readable) -> nat {
        readable.receipt().timestamp
    }

    closed spec fn readable_view(readable: Self::Readable) -> ThreadView {
        readable.receipt().message_view
    }

    proof fn access_published(
        tracked published: Self::Published, slot: &Self, tag: AtomicPointsTo<u8>,
        tracked view: ViewSeen,
    ) -> (tracked readable: Self::Readable) {
        published.access(slot, tag, view)
    }

    proof fn classify_marker_word(&self, word: u8) {
        link_clear::expose_tagged_link_words(self, word);
        link_clear::expose_tagged_link_words(self, EMPTY);
    }

    proof fn match_chunk_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell) {
        empty_slots::expose_tagged_cell_vacant(slots, index, cell);
    }
}

impl<T: CompactPointer> SlotSpec<T> for PointerSlot<T> {
    type Published = CompactPublished<T>;
    type Readable = CompactReadable<T>;

    closed spec fn slot_cell_vacant(_slot: Self, _cell: Self::LinkCell) -> bool {
        true
    }

    closed spec fn is_payload_word(word: *mut u8) -> bool {
        word.addr() != 0 && word.addr() != LINK_ADDRESS
    }

    closed spec fn published_matches(
        published: Self::Published, slot: &Self, tag: AtomicPointsTo<*mut u8>,
    ) -> bool {
        published.matches(slot, tag)
    }

    closed spec fn published_item(published: Self::Published) -> T {
        published.item()
    }

    closed spec fn published_staged_view(published: Self::Published) -> ThreadView {
        published.staged_view()
    }

    closed spec fn published_receipt(published: Self::Published) -> StoreData {
        published.receipt()
    }

    closed spec fn published_word(published: Self::Published) -> *mut u8 {
        published.raw()
    }

    closed spec fn readable_matches(
        readable: Self::Readable, slot: &Self, tag: AtomicPointsTo<*mut u8>,
    ) -> bool {
        readable.matches(slot, tag)
    }

    closed spec fn readable_item(readable: Self::Readable) -> T {
        readable.item()
    }

    closed spec fn readable_stamp(readable: Self::Readable) -> nat {
        readable.stamp()
    }

    closed spec fn readable_view(readable: Self::Readable) -> ThreadView {
        readable.required_view()
    }

    proof fn access_published(
        tracked published: Self::Published, slot: &Self, tag: AtomicPointsTo<*mut u8>,
        tracked view: ViewSeen,
    ) -> (tracked readable: Self::Readable) {
        published.access(slot, tag, view)
    }

    proof fn classify_marker_word(&self, word: *mut u8) {
        link_clear::expose_compact_link_words(self, word);
        link_clear::expose_compact_link_words(self, ptr::null_mut::<u8>());
    }

    proof fn match_chunk_cell_vacant(slots: Seq<Self>, index: usize, cell: Self::LinkCell) {
        empty_slots::expose_compact_cell_vacant(slots, index, cell);
    }
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_sees_latest<W>(
    point: AtomicPointsTo<W>, view: ThreadView, stamp: nat,
) -> bool {
    sees_latest(point, view, stamp)
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_front_history<W>(
    point: AtomicPointsTo<W>, stamp: nat, value: W, next: Option<FrontMessage<W>>,
) -> bool {
    front_history(point, stamp, value, next)
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_selection_ready<S: sealed::Sealed>(
    slot: &S,
    shared: &SelectionInvariant<S>,
    reader: PhysicalReader,
    view: ThreadView,
    retained: RetainedPoint<'_, S>,
    previous: PriorFront<S>,
) -> bool {
    selection_ready(slot, shared, reader, view, retained, previous)
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_selection_completed<S: sealed::Sealed>(
    slot: CellId,
    shared: &SelectionInvariant<S>,
    previous: PriorFront<S>,
    before: ReaderProgress,
    after: PhysicalReader,
    before_view: ThreadView,
    after_view: ThreadView,
    state: u8,
    observed: SlotObservation<S>,
) -> bool {
    selection_completed::<S>(
        slot, shared, previous, before, after, before_view, after_view, state, observed,
    )
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_dropped_value<T>(item: SlotDropped<T>) -> T {
    item.value()
}

pub(in crate::queues) proof fn reveal_slot_sees_latest<W>(
    point: AtomicPointsTo<W>, view: ThreadView, stamp: nat,
)
    ensures slot_sees_latest(point, view, stamp) == sees_latest(point, view, stamp),
{}

pub(in crate::queues) proof fn reveal_slot_front_history<W>(
    point: AtomicPointsTo<W>, stamp: nat, value: W, next: Option<FrontMessage<W>>,
)
    ensures
        slot_front_history(point, stamp, value, next)
            == front_history(point, stamp, value, next),
{}

pub(in crate::queues) proof fn reveal_slot_selection_ready<S: sealed::Sealed>(
    slot: &S,
    shared: &SelectionInvariant<S>,
    reader: PhysicalReader,
    view: ThreadView,
    retained: RetainedPoint<'_, S>,
    previous: PriorFront<S>,
)
    ensures
        slot_selection_ready(slot, shared, reader, view, retained, previous)
            == selection_ready(slot, shared, reader, view, retained, previous),
{}

pub(in crate::queues) proof fn reveal_slot_selection_completed<S: sealed::Sealed>(
    slot: CellId,
    shared: &SelectionInvariant<S>,
    previous: PriorFront<S>,
    before: ReaderProgress,
    after: PhysicalReader,
    before_view: ThreadView,
    after_view: ThreadView,
    state: u8,
    observed: SlotObservation<S>,
)
    ensures
        slot_selection_completed::<S>(
            slot, shared, previous, before, after, before_view, after_view, state, observed,
        )
            == selection_completed::<S>(
                slot, shared, previous, before, after, before_view, after_view, state, observed,
            ),
{}

pub(in crate::queues) proof fn reveal_slot_dropped_value<T>(item: SlotDropped<T>)
    ensures slot_dropped_value(item) == item.value(),
{}

} // verus!

#[allow(
    private_interfaces,
    reason = "the sealed slot adapter stays inside the private chunk module"
)]
#[verus_verify]
impl<T> SlotOps<T> for TaggedSlot<T> {
    #[inline(always)]
    fn initialize_slot() -> (
        Self,
        Tracked<Self::LinkCell>,
        Tracked<AtomicPointsTo<u8>>,
        Tracked<ViewSeen>,
        Ghost<nat>,
    ) {
        proof_decl! {
            let tracked value;
            let tracked tag;
            let tracked view;
            let ghost stamp;
        }
        let slot = {
            proof_with! { => (Tracked(value), Tracked(tag), Tracked(view), Ghost(stamp)) }
            Self::initialize_payload()
        };
        proof_decl! { link_clear::expose_tagged_link_words(&slot, EMPTY); }
        verus_exec_expr! { (slot, Tracked(value), Tracked(tag), Tracked(view), Ghost(stamp)) }
    }

    #[inline(always)]
    unsafe fn publish_slot(
        &self,
        value: T,
        _cell: Tracked<Self::LinkCell>,
        _tag: Tracked<&mut AtomicPointsTo<u8>>,
        _view: Tracked<&mut ViewSeen>,
        _empty_stamp: Ghost<nat>,
    ) -> Tracked<Self::Published> {
        proof_decl! {
            let tracked permission = _cell.get();
            let tracked tag = _tag.get();
            let tracked view = _view.get();
            let ghost empty_stamp = _empty_stamp@;
            let tracked published;
            link_clear::expose_tagged_link_words(self, EMPTY);
        }
        {
            proof_with! { Tracked(permission), Tracked(tag), Tracked(view), Ghost(empty_stamp) => Tracked(published) }
            self.publish_payload(value);
        }
        verus_exec_expr! { Tracked(published) }
    }

    #[inline(always)]
    unsafe fn link_slot<C>(
        &self,
        _point: Tracked<&mut AtomicPointsTo<u8>>,
        _view: Tracked<&mut ViewSeen>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _vacant: Ghost<nat>,
    ) -> (
        Tracked<LinkPublication<C, u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked point = _point.get();
            let tracked view = _view.get();
            let tracked staged = _staged.get();
            let tracked successor = _successor.get();
            let ghost vacant = _vacant@;
            let tracked published;
            let tracked released;
            link_clear::expose_tagged_link_words(self, LINK);
        }
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant) => (Tracked(published), Tracked(released)) }
            self.state.publish_link::<C>();
        }
        verus_exec_expr! { (Tracked(published), Tracked(released)) }
    }

    #[inline(always)]
    unsafe fn peek_slot<'a>(
        &'a self,
        _readable: Tracked<&'a Self::Readable>,
        _tag: Tracked<&'a AtomicPointsTo<u8>>,
        _view: Tracked<&'a ViewSeen>,
    ) -> &'a T {
        proof_decl! {
            let tracked readable = _readable.get();
            let tracked tag = _tag.get();
            let tracked view = _view.get();
        }
        proof_with! { Tracked(readable), Tracked(tag), Tracked(view) }
        self.peek_payload()
    }

    #[inline(always)]
    unsafe fn take_slot(
        &self,
        _readable: Tracked<Self::Readable>,
        _tag: Tracked<&mut AtomicPointsTo<u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (
        T,
        Tracked<ViewAt<Self::LinkCell>>,
        Ghost<StoreData>,
        Ghost<ThreadView>,
        Ghost<ThreadView>,
    ) {
        proof_decl! {
            let tracked readable = _readable.get();
            let tracked tag = _tag.get();
            let tracked view = _view.get();
            let ghost before_store = view@;
            let tracked retired_cell;
            let ghost store;
            let ghost after_store;
            link_clear::expose_tagged_link_words(self, EMPTY);
            euhedral_weak_memory::thread_view::ThreadView::contains_refl(before_store);
        }
        let value = {
            proof_with! { Tracked(readable), Tracked(tag), Tracked(view) => (Tracked(retired_cell), Ghost(store), Ghost(after_store)) }
            self.take_payload()
        };
        verus_exec_expr! { (value, Tracked(retired_cell), Ghost(store), Ghost(before_store), Ghost(after_store)) }
    }

    #[inline(always)]
    unsafe fn clear_link_slot(
        &self,
        _tag: Tracked<&mut AtomicPointsTo<u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> Ghost<StoreData> {
        proof_decl! {
            let tracked tag = _tag.get();
            let tracked view = _view.get();
            let ghost cleared;
            link_clear::expose_tagged_link_words(self, EMPTY);
        }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(cleared) }
            self.state.clear_link();
        }
        verus_exec_expr! { Ghost(cleared) }
    }

    #[inline(always)]
    unsafe fn drop_slot_if_full(
        &mut self,
        _tag: Tracked<AtomicPointsTo<u8>>,
        _readable: Tracked<Option<Self::Readable>>,
        _view: Tracked<ViewSeen>,
        _tip: Ghost<nat>,
    ) -> Tracked<Option<SlotDropped<T>>> {
        proof_decl! {
            let tracked tag = _tag.get();
            let tracked readable = _readable.get();
            let tracked view = _view.get();
            let ghost tip = _tip@;
            let tracked dropped;
            link_clear::expose_tagged_link_words(self, EMPTY);
        }
        {
            proof_with! { Tracked(tag), Tracked(readable), Tracked(view), Ghost(tip) => Tracked(dropped) }
            self.drop_payload_if_full();
        }
        verus_exec_expr! { Tracked(dropped) }
    }
}

#[allow(
    private_interfaces,
    reason = "the sealed slot adapter stays inside the private chunk module"
)]
#[verus_verify]
impl<T: CompactPointer> SlotOps<T> for PointerSlot<T> {
    #[inline(always)]
    fn initialize_slot() -> (
        Self,
        Tracked<Self::LinkCell>,
        Tracked<AtomicPointsTo<*mut u8>>,
        Tracked<ViewSeen>,
        Ghost<nat>,
    ) {
        proof_decl! {
            let tracked point;
            let tracked view;
            let ghost stamp;
        }
        let slot = {
            proof_with! { => (Tracked(point), Tracked(view), Ghost(stamp)) }
            Self::initialize_payload()
        };
        proof_decl! { link_clear::expose_compact_link_words(&slot, ptr::null_mut()); }
        verus_exec_expr! { (slot, Tracked(()), Tracked(point), Tracked(view), Ghost(stamp)) }
    }

    #[inline(always)]
    unsafe fn publish_slot(
        &self,
        value: T,
        _cell: Tracked<Self::LinkCell>,
        _tag: Tracked<&mut AtomicPointsTo<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
        _empty_stamp: Ghost<nat>,
    ) -> Tracked<Self::Published> {
        proof_decl! {
            let tracked point = _tag.get();
            let tracked view = _view.get();
            let ghost empty = _empty_stamp@;
            let tracked published;
            link_clear::expose_compact_link_words(self, ptr::null_mut());
        }
        {
            proof_with! { Tracked(point), Tracked(view), Ghost(empty) => Tracked(published) }
            self.publish_payload(value);
        }
        verus_exec_expr! { Tracked(published) }
    }

    #[inline(always)]
    unsafe fn link_slot<C>(
        &self,
        _point: Tracked<&mut AtomicPointsTo<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
        _staged: Tracked<StagedLink<C>>,
        _successor: Tracked<&AtomicPointsTo<*mut C>>,
        _vacant: Ghost<nat>,
    ) -> (
        Tracked<LinkPublication<C, *mut u8>>,
        Tracked<Option<ReleasedSuccessor<C>>>,
    ) {
        proof_decl! {
            let tracked point = _point.get();
            let tracked view = _view.get();
            let tracked staged = _staged.get();
            let tracked successor = _successor.get();
            let ghost vacant = _vacant@;
            let tracked published;
            let tracked released;
        }
        // Strict provenance: the sentinel is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        proof_decl! { link_clear::expose_compact_link_words(self, marker); }
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant) => (Tracked(published), Tracked(released)) }
            self.ptr.publish_link::<C>(marker);
        }
        verus_exec_expr! { (Tracked(published), Tracked(released)) }
    }

    #[inline(always)]
    unsafe fn peek_slot<'a>(
        &'a self,
        _readable: Tracked<&'a Self::Readable>,
        _tag: Tracked<&'a AtomicPointsTo<*mut u8>>,
        _view: Tracked<&'a ViewSeen>,
    ) -> &'a T {
        proof_decl! {
            let tracked readable = _readable.get();
            let tracked point = _tag.get();
            let tracked view = _view.get();
        }
        // SAFETY: The caller acquired this publication and inherited all
        // earlier clears. The sole reader holds the word until the borrow ends.
        unsafe {
            proof_with! { Tracked(readable), Tracked(point), Tracked(view) }
            self.peek_payload()
        }
    }

    #[inline(always)]
    unsafe fn take_slot(
        &self,
        _readable: Tracked<Self::Readable>,
        _tag: Tracked<&mut AtomicPointsTo<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (
        T,
        Tracked<ViewAt<Self::LinkCell>>,
        Ghost<StoreData>,
        Ghost<ThreadView>,
        Ghost<ThreadView>,
    ) {
        proof_decl! {
            let tracked readable = _readable.get();
            let tracked point = _tag.get();
            let tracked view = _view.get();
            let ghost before_view = view@;
            let ghost store;
            let ghost _load;
            let ghost loaded;
            link_clear::expose_compact_link_words(self, ptr::null_mut());
        }
        let value = {
            proof_with! { Tracked(readable), Tracked(point), Tracked(view) => (Ghost(store), Ghost(_load), Ghost(loaded)) }
            self.take_payload()
        };
        proof_decl! {
            let ghost after_store = view@;
            let tracked (retired_cell, updated) = ViewAt::new_incl((), *view);
            *view = updated;
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(view@, after_store, before_view);
            point.get_timestamp_monotonic(view@, after_store);
        }
        verus_exec_expr! { (value, Tracked(retired_cell), Ghost(store), Ghost(loaded), Ghost(after_store)) }
    }

    #[inline(always)]
    unsafe fn clear_link_slot(
        &self,
        _tag: Tracked<&mut AtomicPointsTo<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> Ghost<StoreData> {
        proof_decl! {
            let tracked point = _tag.get();
            let tracked view = _view.get();
            let ghost cleared;
            link_clear::expose_compact_link_words(self, ptr::null_mut());
        }
        {
            proof_with! { Tracked(point), Tracked(view) => Ghost(cleared) }
            self.ptr.clear_link();
        }
        verus_exec_expr! { Ghost(cleared) }
    }

    #[inline(always)]
    unsafe fn drop_slot_if_full(
        &mut self,
        _tag: Tracked<AtomicPointsTo<*mut u8>>,
        _readable: Tracked<Option<Self::Readable>>,
        _view: Tracked<ViewSeen>,
        _tip: Ghost<nat>,
    ) -> Tracked<Option<SlotDropped<T>>> {
        proof_decl! {
            let tracked point = _tag.get();
            let tracked readable = _readable.get();
            let tracked view = _view.get();
            let ghost tip = _tip@;
            let tracked dropped;
            link_clear::expose_compact_link_words(self, ptr::null_mut());
        }
        {
            proof_with! { Tracked(point), Tracked(readable), Tracked(view), Ghost(tip) => Tracked(dropped) }
            self.drop_payload_if_full();
        }
        verus_exec_expr! { Tracked(dropped) }
    }
}

/// Slot representation used by ring-buffer chunks.
///
/// [`TaggedSlot<T>`] works for any `T` using a separate state byte and value cell.
/// [`PointerSlot<T>`] packs state and value into a single pointer-sized atomic for
/// [`CompactPointer`] types.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "the publication and slot adapters are internal to the sealed slot types"
)]
#[verus_verify]
pub trait SlotStorage<T>: sealed::Sealed + returned::Publisher<T> + SlotOps<T> + Sized {
    #[doc(hidden)]
    #[inline]
    #[verus_spec]
    fn new_empty() -> Self {
        let (slot, _cell, _tag, _view, _stamp) = Self::initialize_slot();
        slot
    }

    /// Observes the slot through the same single Acquire a consumer uses. Only the slot protocol
    /// tests call it; consumers select through `Core::sc_slot`.
    #[doc(hidden)]
    #[inline]
    #[verus_spec(state =>
        with Tracked(shared): Tracked<&SelectionInvariant<Self>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(retained): Tracked<RetainedPoint<'_, Self>>, Ghost(previous): Ghost<PriorFront<Self>>
            -> observed: Tracked<SlotObservation<Self>>
        requires slot_selection_ready(self, shared, *old(reader), old(view)@, retained, previous),
        ensures slot_selection_completed::<Self>(
            self.link_location(), shared, previous, old(reader)@, *final(reader),
            old(view)@, final(view)@, state, observed@,
        ),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    fn state(&self) -> u8 {
        proof_decl! { let tracked observed; }
        let state = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Tracked(retained), Ghost(previous) => Tracked(observed) }
            front_selection::observe(self)
        };
        proof_with! { |= Tracked(observed) }
        state
    }

    /// # Safety
    ///
    /// The caller must own this slot: it reserved the position and the slot is `EMPTY`.
    #[doc(hidden)]
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the publication receipt"
    )]
    #[verus_spec(
        with Tracked(cell): Tracked<Self::LinkCell>,
            Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(empty_stamp): Ghost<nat>
            -> published: Tracked<Self::Published>
        requires
            Self::slot_cell_vacant(*self, cell),
            self.link_location() == old(tag).loc(),
            slot_sees_latest(*old(tag), old(view)@, empty_stamp),
            old(tag).hist().value(empty_stamp) == Self::link_vacancy(),
        ensures
            self.link_location() == final(tag).loc(),
            Self::published_matches(published@, self, *final(tag)),
            Self::published_item(published@) == value,
            Self::published_staged_view(published@).contains(old(view)@),
            final(view)@.contains(old(view)@),
            slot_sees_latest(*final(tag), final(view)@, Self::published_receipt(published@).timestamp),
            Self::is_payload_word(Self::published_word(published@)),
            Self::published_receipt(published@).order == Ordering::Release,
            store_release(
                *old(tag), *final(tag), Self::published_staged_view(published@), final(view)@,
                Self::published_word(published@), Self::published_receipt(published@).timestamp,
                Self::published_receipt(published@).message_view,
            ),
        opens_invariants any
        no_unwind
    )]
    unsafe fn publish(&self, value: T) {
        // SAFETY: The caller owns this vacant slot.
        let _published = verus_exec_expr! {
            unsafe { self.publish_slot(value, Tracked(cell), Tracked(tag), Tracked(view), Ghost(empty_stamp)) }
        };
        proof_with! { |= _published }
        ()
    }

    /// # Safety
    ///
    /// The caller must own this slot, as for `publish`, and has already stored `Chunk::next`.
    #[doc(hidden)]
    #[inline]
    #[allow(clippy::unused_unit, reason = "the proof returns the link receipts")]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(staged): Tracked<StagedLink<Chunk<T, Self>>>,
            Tracked(successor): Tracked<&AtomicPointsTo<*mut Chunk<T, Self>>>,
            Ghost(vacant): Ghost<nat>
            -> published: (
                Tracked<LinkPublication<Chunk<T, Self>, Self::MarkerWord>>,
                Tracked<Option<ReleasedSuccessor<Chunk<T, Self>>>>,
            )
        requires
            slot_link_ready::<Self, Chunk<T, Self>>(
                self, *old(point), old(view)@, staged, *successor, vacant,
            ),
        ensures
            slot_link_published::<Self, Chunk<T, Self>>(
                *old(point), *final(point), old(view)@, final(view)@, staged, vacant,
                published.0@, published.1@,
            ),
        opens_invariants none
        no_unwind
    )]
    unsafe fn link(&self) {
        // SAFETY: The caller owns this vacant slot and has already stored `Chunk::next`.
        let _published = verus_exec_expr! {
            unsafe { self.link_slot::<Chunk<T, Self>>(Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant)) }
        };
        proof_with! { |= _published }
        ()
    }

    /// # Safety
    ///
    /// The caller must have acquired the `FULL` publication and must remain the sole
    /// consumer for the lifetime of the returned reference. For compact slots
    /// the consumer handoff must also order every prior clear before the
    /// borrow, and the next write must follow the last use of the reference.
    #[doc(hidden)]
    #[inline]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the readable permission and view to the shared borrow"
    )]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<&'a Self::Readable>,
            Tracked(tag): Tracked<&'a AtomicPointsTo<Self::MarkerWord>>,
            Tracked(view): Tracked<&'a ViewSeen>
        requires
            Self::readable_matches(*readable, self, *tag),
            slot_sees_latest(*tag, view@, Self::readable_stamp(*readable)),
            view@.contains(Self::readable_view(*readable)),
            tag.covers_messages(Self::readable_stamp(*readable), view@),
        ensures *result == Self::readable_item(*readable),
        opens_invariants none
        no_unwind
    )]
    unsafe fn peek<'a>(&'a self) -> &'a T {
        // SAFETY: The caller supplies the publication and the ordered consumer handoff.
        verus_exec_expr! { unsafe { self.peek_slot(Tracked(readable), Tracked(tag), Tracked(view)) } }
    }

    /// # Safety
    ///
    /// The slot must be `FULL` and the caller the sole consumer.
    #[doc(hidden)]
    #[inline]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<Self::Readable>,
            Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> retired: (
                Tracked<ViewAt<Self::LinkCell>>, Ghost<StoreData>,
                Ghost<ThreadView>, Ghost<ThreadView>,
            )
        requires
            Self::readable_matches(readable, self, *old(tag)),
            slot_sees_latest(*old(tag), old(view)@, Self::readable_stamp(readable)),
            old(view)@.contains(Self::readable_view(readable)),
        ensures
            result == Self::readable_item(readable),
            self.link_location() == final(tag).loc(),
            Self::slot_cell_vacant(*self, retired.0@.value()),
            final(view)@.contains(retired.0@.thread_view()),
            retired.1@.order == Ordering::Relaxed,
            retired.2@.contains(old(view)@),
            final(view)@.contains(retired.3@),
            final(view)@.contains(old(view)@),
            slot_sees_latest(*final(tag), final(view)@, retired.1@.timestamp),
            Self::readable_stamp(readable) < retired.1@.timestamp,
            final(tag).hist().value(retired.1@.timestamp) == Self::link_vacancy(),
            slot_front_history(*final(tag), retired.1@.timestamp, Self::link_vacancy(), None),
            store_relaxed(
                *old(tag), *final(tag), retired.2@, retired.3@, Self::link_vacancy(),
                retired.1@.timestamp, retired.1@.message_view,
            ),
        opens_invariants any
        no_unwind
    )]
    unsafe fn take(&self) -> T {
        // SAFETY: The slot is `FULL` and the caller is the sole consumer.
        let (value, _cell, _store, _before, _after) = verus_exec_expr! {
            unsafe { self.take_slot(Tracked(readable), Tracked(tag), Tracked(view)) }
        };
        proof_with! { |= (_cell, _store, _before, _after) }
        value
    }

    /// # Safety
    ///
    /// The caller must be the sole consumer and the slot must be `LINK`.
    #[doc(hidden)]
    #[inline]
    #[allow(clippy::unused_unit, reason = "the proof returns the clear receipt")]
    #[verus_spec(
        with Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
            Tracked(view): Tracked<&mut ViewSeen> -> cleared: Ghost<StoreData>
        requires self.link_location() == old(tag).loc(),
        ensures
            cleared@.order == Ordering::Relaxed,
            store_relaxed(
                *old(tag), *final(tag), old(view)@, final(view)@, Self::link_vacancy(),
                cleared@.timestamp, cleared@.message_view,
            ),
        opens_invariants none
        no_unwind
    )]
    unsafe fn clear_link(&self) {
        // SAFETY: The caller is the sole consumer and the slot is `LINK`.
        let _cleared = verus_exec_expr! {
            unsafe { self.clear_link_slot(Tracked(tag), Tracked(view)) }
        };
        proof_with! { |= _cleared }
        ()
    }

    /// Drops the stored value if the slot is `FULL`, leaving it `EMPTY` and containing a destructor
    /// panic.
    ///
    /// # Safety
    ///
    /// The caller must have exclusive ownership of the slot (such as in `Chunk::drop`).
    #[doc(hidden)]
    #[inline]
    #[allow(clippy::unused_unit, reason = "the proof returns the drop receipt")]
    #[verus_spec(
        with Tracked(tag): Tracked<AtomicPointsTo<Self::MarkerWord>>,
            Tracked(readable): Tracked<Option<Self::Readable>>, Tracked(view): Tracked<ViewSeen>,
            Ghost(tip): Ghost<nat> -> dropped: Tracked<Option<SlotDropped<T>>>
        requires
            old(self).link_location() == tag.loc(),
            tag.hist().is_max_timestamp(tip),
            readable.is_some() == Self::is_payload_word(tag.hist().value(tip)),
            readable matches Some(full) ==> Self::readable_matches(full, old(self), tag)
                && Self::readable_stamp(full) == tip
                && view@.contains(Self::readable_view(full)),
        ensures
            dropped@.is_some() == readable.is_some(),
            readable matches Some(full)
                ==> dropped@ matches Some(item) && slot_dropped_value(item) == Self::readable_item(full),
        opens_invariants any
        no_unwind
    )]
    unsafe fn drop_if_full(&mut self) {
        // SAFETY: The caller has exclusive ownership of the slot.
        let _dropped = verus_exec_expr! {
            unsafe { self.drop_slot_if_full(Tracked(tag), Tracked(readable), Tracked(view), Ghost(tip)) }
        };
        proof_with! { |= _dropped }
        ()
    }
}

verus! {

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_link_ready<S: sealed::Sealed, C>(
    slot: &S,
    point: AtomicPointsTo<S::MarkerWord>,
    view: ThreadView,
    staged: StagedLink<C>,
    successor: AtomicPointsTo<*mut C>,
    vacant: nat,
) -> bool {
    &&& slot.link_location() == point.loc()
    &&& slot.link_location() == staged.write().slot
    &&& staged.write().cell.matches(successor)
    &&& staged.source().is_some()
        ==> staged.write().activation == staged.source().unwrap().2.positions().pending
    &&& view.contains(staged.write().cell.stored_at())
    &&& sees_latest(point, view, vacant)
    &&& view.contains(point.hist().thread_view(vacant))
    &&& point.hist().get_value(vacant) == Some(S::link_vacancy())
}

#[allow(
    private_bounds,
    private_interfaces,
    reason = "these closed predicates stay inside the private chunk module"
)]
pub closed spec fn slot_link_published<S: sealed::Sealed, C>(
    before_point: AtomicPointsTo<S::MarkerWord>,
    after_point: AtomicPointsTo<S::MarkerWord>,
    before_view: ThreadView,
    after_view: ThreadView,
    staged: StagedLink<C>,
    vacant: nat,
    publication: LinkPublication<C, S::MarkerWord>,
    released: Option<ReleasedSuccessor<C>>,
) -> bool {
    &&& sees_latest(after_point, after_view, publication.receipt().timestamp)
    &&& vacant < publication.receipt().timestamp
    &&& publication.receipt().order == Ordering::Release
    &&& publication.receipt().message_view.contains(before_point.hist().thread_view(vacant))
    &&& publication.successor() == staged.write()
    &&& S::is_link(publication.marker())
    &&& publication.recorded_by(after_point)
    &&& after_view.contains(before_view)
    &&& store_release(
        before_point, after_point, before_view, after_view, publication.marker(),
        publication.receipt().timestamp, publication.receipt().message_view,
    )
    &&& ReleasedSuccessor::issued(staged, publication.receipt(), released)
}

pub(in crate::queues) proof fn reveal_slot_link_ready<S: sealed::Sealed, C>(
    slot: &S,
    point: AtomicPointsTo<S::MarkerWord>,
    view: ThreadView,
    staged: StagedLink<C>,
    successor: AtomicPointsTo<*mut C>,
    vacant: nat,
)
    ensures
        slot_link_ready(slot, point, view, staged, successor, vacant) == (
            slot.link_location() == point.loc()
            && slot.link_location() == staged.write().slot
            && staged.write().cell.matches(successor)
            && (staged.source().is_some()
                ==> staged.write().activation == staged.source().unwrap().2.positions().pending)
            && view.contains(staged.write().cell.stored_at())
            && sees_latest(point, view, vacant)
            && view.contains(point.hist().thread_view(vacant))
            && point.hist().get_value(vacant) == Some(S::link_vacancy())
        ),
{}

pub(in crate::queues) proof fn reveal_slot_link_published<S: sealed::Sealed, C>(
    before_point: AtomicPointsTo<S::MarkerWord>,
    after_point: AtomicPointsTo<S::MarkerWord>,
    before_view: ThreadView,
    after_view: ThreadView,
    staged: StagedLink<C>,
    vacant: nat,
    publication: LinkPublication<C, S::MarkerWord>,
    released: Option<ReleasedSuccessor<C>>,
)
    ensures
        slot_link_published::<S, C>(
            before_point, after_point, before_view, after_view, staged, vacant,
            publication, released,
        ) == (
            sees_latest(after_point, after_view, publication.receipt().timestamp)
            && vacant < publication.receipt().timestamp
            && publication.receipt().order == Ordering::Release
            && publication.receipt().message_view.contains(before_point.hist().thread_view(vacant))
            && publication.successor() == staged.write()
            && S::is_link(publication.marker())
            && publication.recorded_by(after_point)
            && after_view.contains(before_view)
            && store_release(
                before_point, after_point, before_view, after_view, publication.marker(),
                publication.receipt().timestamp, publication.receipt().message_view,
            )
            && ReleasedSuccessor::issued(staged, publication.receipt(), released)
        ),
{}

impl<T> SlotStorage<T> for TaggedSlot<T> {}

impl<T: CompactPointer> SlotStorage<T> for PointerSlot<T> {}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> ChunkPool<T, S> {
    /// Idle chunks at rest, or a bounded estimate during concurrent reuse.
    #[verus_spec(result =>
        with Tracked(ring_invariant): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<IdleRights>
            -> sampled: Ghost<CountSamples>
        requires
            self.ring_matches(*ring_invariant),
            ring_invariant.constant().observes_idle(idle, old(view)@),
        ensures
            result <= self.max_spec(),
            result == sampled@.count(self.max_spec()),
            idle matches Some((head, tail)) ==> result == tail@.position - head@.position,
            sampled@.valid(self.max_spec(), ring_invariant.constant().head, ring_invariant.constant().tail),
            final(view)@.contains(old(view)@),
        opens_invariants [ring_invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn len(&self) -> usize {
        proof_decl! {
            self.ring_matches_parts(*ring_invariant);
            let ghost sampled;
        }
        let count = {
            proof_with! { Tracked(ring_invariant), Tracked(view), Tracked(idle), Ghost(self.ring_mask) => Ghost(sampled) }
            self.ring.len(self.max)
        };
        proof_with! { |= Ghost(sampled) }
        count
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/chunk.rs"]
mod tests;
