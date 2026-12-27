// verus: proven
//! Split slot staging, retirement, and initial-vacancy unpacking for bounded multi-producer queues.

#[cfg(verus_keep_ghost)]
use core::ptr;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::{Objective, ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::prelude::*;

use super::tagged_allocation::LinkPayload as PointsTo;

use super::boxed_storage::bounded_mp_types::FrontMessage;
use super::compact_payload::CompactLease;
#[cfg(verus_keep_ghost)]
use super::compact_payload::{
    expose_staged_release, lease_initialized_at, lease_pointer, staged_release,
};
pub(in crate::queues) use super::link_clear::LinkWord;
use super::{CompactPointer, FULL, LINK_ADDRESS, PointerSlot, SlotSpec, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{EMPTY, LINK, link_clear};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::store_release;

verus! {

broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;

/// Per-slot proof facts shared by [`TaggedSlot`] and [`PointerSlot`] for the bounded
/// multi-producer protocol.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "bounded multi-producer slot specs stay inside crate::queues"
)]
pub(in crate::queues) trait BoundedMpSlotSpec<T>: SlotSpec<T> {
    type PublishedParts: Objective;
    type Staged;
    type TakenPayload;

    spec fn canonical_link() -> Self::MarkerWord;

    spec fn packed_item(parts: Self::PublishedParts) -> T;

    spec fn parts_thread_view(parts: Self::PublishedParts) -> ThreadView;

    spec fn packed_records(
        slots: Seq<Self>,
        index: usize,
        parts: Self::PublishedParts,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
    ) -> bool;

    spec fn repacked_matches(
        slots: Seq<Self>,
        index: usize,
        new_parts: Self::PublishedParts,
        item: T,
    ) -> bool;

    proof fn rebind_packed_meta(
        slots: Seq<Self>,
        index: usize,
        old_parts: Self::PublishedParts,
        tracked new_parts: Self::PublishedParts,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
    ) -> (tracked bound: Self::PublishedParts)
        requires
            Self::packed_records(slots, index, old_parts, point, msg),
            Self::repacked_matches(slots, index, new_parts, Self::packed_item(old_parts)),
        ensures
            Self::packed_records(slots, index, bound, point, msg),
            Self::packed_item(bound) == Self::packed_item(old_parts),
            Self::parts_thread_view(bound) == Self::parts_thread_view(new_parts);

    spec fn staged_matches(slot: Self, staged: Self::Staged, value: T, view: ThreadView) -> bool;

    spec fn taken_matches(taken: Self::TakenPayload, value: T, view: ThreadView) -> bool;

    proof fn canonical_link_valid()
        ensures
            Self::is_link(Self::canonical_link()),
            Self::canonical_link() != Self::link_vacancy(),
            !Self::is_payload_word(Self::canonical_link());

    proof fn word_classified(word: Self::MarkerWord)
        ensures
            !Self::is_payload_word(Self::link_vacancy()),
            !Self::is_link(Self::link_vacancy()),
            Self::is_link(word) ==> !Self::is_payload_word(word),
            Self::is_payload_word(word) ==> word != Self::link_vacancy() && !Self::is_link(word);

    proof fn taken_matches_later(
        taken: Self::TakenPayload, value: T, earlier: ThreadView, later: ThreadView,
    )
        requires Self::taken_matches(taken, value, earlier), later.contains(earlier),
        ensures Self::taken_matches(taken, value, later);
}

/// Non-atomic staging and recovery operations for bounded multi-producer slots.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "bounded multi-producer slot operations stay inside crate::queues"
)]
pub(in crate::queues) trait BoundedMpSlotExec<T>: BoundedMpSlotSpec<T> {
    fn is_payload_exec(word: Self::MarkerWord) -> (is_full: bool)
        ensures is_full == Self::is_payload_word(word),
        opens_invariants none
        no_unwind;

    /// Stages a payload value before the atomic Release store of the slot marker.
    ///
    /// # Safety
    /// The caller must own the vacant slot represented by `vac`.
    unsafe fn stage_publish_mp(
        &self,
        value: T,
        Tracked(vac): Tracked<ViewAt<Self::LinkCell>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (staged: Self::Staged)
        requires
            Self::slot_cell_vacant(*self, vac.value()),
            old(view)@.contains(vac.thread_view()),
        ensures
            final(view)@.contains(old(view)@),
            Self::staged_matches(*self, staged, value, final(view)@),
        opens_invariants any
        no_unwind;

    /// Extracts the slot payload (or compact pointer word) before the Relaxed clear store.
    ///
    /// # Safety
    /// The caller must have acquired the published slot and hold exclusive consumer access.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost receipts erase from native Rust"
    )]
    unsafe fn take_before_clear_mp(
        &self,
        word: Self::MarkerWord,
        Tracked(parts): Tracked<Self::PublishedParts>,
        Ghost(slots): Ghost<Seq<Self>>,
        Ghost(index): Ghost<usize>,
        Ghost(tag): Ghost<AtomicPointsTo<Self::MarkerWord>>,
        Ghost(msg): Ghost<FrontMessage<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (Self::TakenPayload, Tracked<ViewAt<Self::LinkCell>>))
        requires
            index < slots.len(),
            *self == slots[index as int],
            Self::packed_records(slots, index, parts, tag, msg),
            word == msg.word,
            old(view)@.contains(msg.message),
            old(view)@.contains(Self::parts_thread_view(parts)),
        ensures
            final(view)@.contains(old(view)@),
            Self::slot_cell_vacant(*self, out.1@.value()),
            final(view)@.contains(out.1@.thread_view()),
            Self::taken_matches(out.0, Self::packed_item(parts), final(view)@),
        opens_invariants none
        no_unwind;

    /// Completes payload recovery after the Relaxed clear store has committed.
    ///
    /// # Safety
    /// `taken` must come from the matching `take_before_clear_mp` call.
    unsafe fn finish_take_mp(
        taken: Self::TakenPayload,
        Tracked(view): Tracked<&ViewSeen>,
        Ghost(expected): Ghost<T>,
    ) -> (value: T)
        requires Self::taken_matches(taken, expected, view@),
        ensures value == expected,
        opens_invariants any
        no_unwind;
}

impl<T> BoundedMpSlotSpec<T> for TaggedSlot<T> {
    type PublishedParts = (ViewAt<PointsTo<T>>, Ghost<(StoreData, CellId)>);
    type Staged = Tracked<ViewAt<Self::LinkCell>>;
    type TakenPayload = T;

    closed spec fn canonical_link() -> u8 { LINK }

    closed spec fn packed_item(parts: Self::PublishedParts) -> T {
        parts.0.value().value()
    }

    closed spec fn parts_thread_view(parts: Self::PublishedParts) -> ThreadView {
        parts.0.thread_view()
    }

    closed spec fn packed_records(
        slots: Seq<Self>,
        index: usize,
        parts: Self::PublishedParts,
        point: AtomicPointsTo<u8>,
        msg: FrontMessage<u8>,
    ) -> bool {
        let (receipt, tag) = parts.1@;
        &&& index < slots.len()
        &&& slots[index as int].state.loc() == point.loc()
        &&& slots[index as int].value.id() == parts.0.value().id()
        &&& parts.0.value().is_init()
        &&& tag == point.loc()
        &&& receipt.order == Ordering::Release
        &&& msg.word == FULL
        &&& point.hist().get(msg.stamp) == Some((FULL, msg.message))
        &&& receipt.timestamp == msg.stamp
        &&& receipt.message_view == msg.message
    }

    closed spec fn repacked_matches(
        slots: Seq<Self>,
        index: usize,
        new_parts: Self::PublishedParts,
        item: T,
    ) -> bool {
        &&& index < slots.len()
        &&& slots[index as int].value.id() == new_parts.0.value().id()
        &&& new_parts.0.value().is_init()
        &&& new_parts.0.value().value() == item
    }

    proof fn rebind_packed_meta(
        _slots: Seq<Self>,
        _index: usize,
        old_parts: Self::PublishedParts,
        tracked new_parts: Self::PublishedParts,
        _point: AtomicPointsTo<u8>,
        _msg: FrontMessage<u8>,
    ) -> (tracked bound: Self::PublishedParts) {
        (new_parts.0, Ghost(old_parts.1@))
    }

    closed spec fn staged_matches(
        slot: Self, staged: Self::Staged, value: T, view: ThreadView,
    ) -> bool {
        &&& staged@.value().id() == slot.value.id()
        &&& staged@.value().is_init()
        &&& staged@.value().value() == value
        &&& view.contains(staged@.thread_view())
    }

    closed spec fn taken_matches(taken: T, value: T, _view: ThreadView) -> bool {
        taken == value
    }

    proof fn canonical_link_valid() {
        assert(LINK == 2u8 && EMPTY == 0u8 && FULL == 1u8) by (compute);
        link_clear::expose_tagged_link_spec::<T>(LINK);
    }

    proof fn word_classified(word: u8) {
        assert(LINK == 2u8 && EMPTY == 0u8 && FULL == 1u8) by (compute);
        link_clear::expose_tagged_link_spec::<T>(word);
        link_clear::expose_tagged_link_spec::<T>(EMPTY);
    }

    proof fn taken_matches_later(
        _taken: T, _value: T, _earlier: ThreadView, _later: ThreadView,
    ) {}
}

impl<T: CompactPointer> BoundedMpSlotSpec<T> for PointerSlot<T> {
    type PublishedParts = (ViewAt<CompactLease<T>>, Ghost<(StoreData, CellId)>);
    type Staged = (*mut u8, Tracked<ViewAt<CompactLease<T>>>);
    type TakenPayload = (*mut u8, Tracked<CompactLease<T>>);

    closed spec fn canonical_link() -> *mut u8 {
        ptr::null_mut::<u8>().with_addr(LINK_ADDRESS)
    }

    closed spec fn packed_item(parts: Self::PublishedParts) -> T {
        parts.0.value().value()
    }

    closed spec fn parts_thread_view(parts: Self::PublishedParts) -> ThreadView {
        parts.0.thread_view()
    }

    closed spec fn packed_records(
        slots: Seq<Self>,
        index: usize,
        parts: Self::PublishedParts,
        point: AtomicPointsTo<*mut u8>,
        msg: FrontMessage<*mut u8>,
    ) -> bool {
        let (receipt, tag) = parts.1@;
        &&& index < slots.len()
        &&& slots[index as int].ptr.loc() == point.loc()
        &&& tag == point.loc()
        &&& receipt.order == Ordering::Release
        &&& msg.word == lease_pointer(parts.0.value())
        &&& msg.word.addr() != 0
        &&& msg.word.addr() != LINK_ADDRESS
        &&& point.hist().get(msg.stamp) == Some((msg.word, msg.message))
        &&& receipt.timestamp == msg.stamp
        &&& receipt.message_view == msg.message
        &&& parts.0.thread_view().contains(lease_initialized_at(parts.0.value()))
    }

    closed spec fn repacked_matches(
        _slots: Seq<Self>,
        _index: usize,
        _new_parts: Self::PublishedParts,
        _item: T,
    ) -> bool {
        false
    }

    proof fn rebind_packed_meta(
        _slots: Seq<Self>,
        _index: usize,
        _old_parts: Self::PublishedParts,
        tracked new_parts: Self::PublishedParts,
        _point: AtomicPointsTo<*mut u8>,
        _msg: FrontMessage<*mut u8>,
    ) -> (tracked bound: Self::PublishedParts) {
        new_parts
    }

    closed spec fn staged_matches(
        _slot: Self, staged: Self::Staged, value: T, view: ThreadView,
    ) -> bool {
        &&& staged_release(staged.1@, staged.0, value)
        &&& view.contains(staged.1@.thread_view())
        &&& staged.0.addr() != 0
        &&& staged.0.addr() != LINK_ADDRESS
    }

    closed spec fn taken_matches(
        taken: Self::TakenPayload, value: T, view: ThreadView,
    ) -> bool {
        &&& taken.0 == lease_pointer(taken.1@)
        &&& taken.1@.value() == value
        &&& view.contains(lease_initialized_at(taken.1@))
    }

    proof fn canonical_link_valid() {
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        assert(marker.addr() == LINK_ADDRESS);
        assert(LINK_ADDRESS == 1usize) by (compute);
        assert(ptr::null_mut::<u8>().addr() == 0usize);
        link_clear::expose_compact_link_spec::<T>(marker);
    }

    proof fn word_classified(word: *mut u8) {
        assert(LINK_ADDRESS == 1usize) by (compute);
        assert(ptr::null_mut::<u8>().addr() == 0usize);
        link_clear::expose_compact_link_spec::<T>(word);
        link_clear::expose_compact_link_spec::<T>(ptr::null_mut::<u8>());
    }

    proof fn taken_matches_later(
        taken: Self::TakenPayload, _value: T, earlier: ThreadView, later: ThreadView,
    ) {
        ThreadView::contains_trans(later, earlier, lease_initialized_at(taken.1@));
    }
}

pub(super) proof fn expose_tagged_taken<T>(taken: T, value: T, view: ThreadView)
    requires TaggedSlot::<T>::taken_matches(taken, value, view),
    ensures taken == value,
{}

pub(super) proof fn pack_tagged_publish<T>(
    slots: Seq<TaggedSlot<T>>,
    index: usize,
    tracked staged: ViewAt<PointsTo<T>>,
    value: T,
    before_pt: AtomicPointsTo<u8>,
    after_pt: AtomicPointsTo<u8>,
    start: ThreadView,
    after: ThreadView,
    store: StoreData,
) -> (tracked parts: <TaggedSlot<T> as BoundedMpSlotSpec<T>>::PublishedParts)
    requires
        index < slots.len(),
        TaggedSlot::<T>::staged_matches(slots[index as int], Tracked(staged), value, start),
        slots[index as int].link_location() == before_pt.loc(),
        store.order == Ordering::Release,
        store_release(before_pt, after_pt, start, after, FULL, store.timestamp, store.message_view),
    ensures
        TaggedSlot::<T>::packed_item(parts) == value,
        TaggedSlot::<T>::is_payload_word(FULL),
        store.message_view.contains(TaggedSlot::<T>::parts_thread_view(parts)),
        TaggedSlot::<T>::packed_records(
            slots, index, parts, after_pt,
            FrontMessage { stamp: store.timestamp, word: FULL, message: store.message_view },
        ),
{
    link_clear::expose_tagged_link_words(&slots[index as int], FULL);
    assert(FULL == 1u8 && EMPTY == 0u8 && LINK == 2u8) by (compute);
    ThreadView::contains_trans(store.message_view, start, staged.thread_view());
    (staged, Ghost((store, after_pt.loc())))
}

pub(super) proof fn pack_compact_publish<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>,
    index: usize,
    raw: *mut u8,
    tracked staged: ViewAt<CompactLease<T>>,
    value: T,
    before_pt: AtomicPointsTo<*mut u8>,
    after_pt: AtomicPointsTo<*mut u8>,
    start: ThreadView,
    after: ThreadView,
    store: StoreData,
) -> (tracked parts: <PointerSlot<T> as BoundedMpSlotSpec<T>>::PublishedParts)
    requires
        index < slots.len(),
        PointerSlot::<T>::staged_matches(slots[index as int], (raw, Tracked(staged)), value, start),
        slots[index as int].link_location() == before_pt.loc(),
        store.order == Ordering::Release,
        store_release(before_pt, after_pt, start, after, raw, store.timestamp, store.message_view),
    ensures
        PointerSlot::<T>::packed_item(parts) == value,
        PointerSlot::<T>::is_payload_word(raw),
        store.message_view.contains(PointerSlot::<T>::parts_thread_view(parts)),
        PointerSlot::<T>::packed_records(
            slots, index, parts, after_pt,
            FrontMessage { stamp: store.timestamp, word: raw, message: store.message_view },
        ),
{
    link_clear::expose_compact_link_words(&slots[index as int], raw);
    expose_staged_release(staged, raw, value);
    ThreadView::contains_trans(store.message_view, start, staged.thread_view());
    (staged, Ghost((store, after_pt.loc())))
}

pub(super) proof fn tagged_parts_to_readable<T>(
    slots: Seq<TaggedSlot<T>>,
    index: usize,
    tracked parts: <TaggedSlot<T> as BoundedMpSlotSpec<T>>::PublishedParts,
    point: AtomicPointsTo<u8>,
    msg: FrontMessage<u8>,
    tracked view: ViewSeen,
) -> (tracked readable: super::tagged_payload::ReadableValue<T>)
    requires
        TaggedSlot::<T>::packed_records(slots, index, parts, point, msg),
        view@.contains(TaggedSlot::<T>::parts_thread_view(parts)),
    ensures
        readable.matches(&slots[index as int], point),
        readable.matches_slot(&slots[index as int]),
        readable.item() == TaggedSlot::<T>::packed_item(parts),
        readable.receipt().timestamp == msg.stamp,
        readable.receipt().message_view == msg.message,
{
    let tracked perm = parts.0.into_inner(view);
    super::tagged_payload::ReadableValue::from_value(&slots[index as int], point, parts.1@.0, perm)
}

pub(super) proof fn readable_to_tagged_parts<T>(
    slots: Seq<TaggedSlot<T>>,
    index: usize,
    tracked readable: super::tagged_payload::ReadableValue<T>,
    tracked view: &mut ViewSeen,
) -> (tracked parts: <TaggedSlot<T> as BoundedMpSlotSpec<T>>::PublishedParts)
    requires
        index < slots.len(),
        readable.matches_slot(&slots[index as int]),
    ensures
        final(view)@.contains(old(view)@),
        final(view)@.contains(TaggedSlot::<T>::parts_thread_view(parts)),
        TaggedSlot::<T>::repacked_matches(slots, index, parts, readable.item()),
        TaggedSlot::<T>::packed_item(parts) == readable.item(),
{
    let tracked perm = readable.into_value(&slots[index as int]);
    let tracked (va, next) = ViewAt::new_incl(perm, *view);
    *view = next;
    (va, Ghost((readable.receipt(), slots[index as int].state.loc())))
}

pub(super) trait TaggedStageExec<T>: BoundedMpSlotSpec<T> {
    /// Stages a payload value into this vacant tagged slot without opening any invariants.
    ///
    /// # Safety
    /// The caller must own the vacant slot represented by `vac`.
    unsafe fn stage_publish_tagged(
        &self,
        value: T,
        Tracked(vac): Tracked<ViewAt<Self::LinkCell>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (staged: Self::Staged)
        requires
            Self::slot_cell_vacant(*self, vac.value()),
            old(view)@.contains(vac.thread_view()),
        ensures
            final(view)@.contains(old(view)@),
            Self::staged_matches(*self, staged, value, final(view)@),
        opens_invariants none
        no_unwind;
}

} // verus!

#[verus_verify]
impl<T> TaggedStageExec<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn stage_publish_tagged(
        &self,
        value: T,
        _vac: Tracked<ViewAt<<TaggedSlot<T> as super::empty_slots::sealed::Sealed>::LinkCell>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> <Self as BoundedMpSlotSpec<T>>::Staged {
        proof_decl! {
            let tracked vac = _vac.get();
            let tracked view = _view.get();
            let tracked mut perm = vac.into_inner(*view);
        }
        {
            proof_with! { Tracked(&mut perm) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (live, next) = ViewAt::new_incl(perm, *view);
            *view = next;
        }
        verus_exec_expr! { Tracked(live) }
    }
}

#[verus_verify]
impl<T> BoundedMpSlotExec<T> for TaggedSlot<T> {
    #[inline(always)]
    fn is_payload_exec(word: u8) -> bool {
        word == FULL
    }

    #[inline(always)]
    unsafe fn stage_publish_mp(
        &self,
        value: T,
        _vac: Tracked<ViewAt<Self::LinkCell>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> Self::Staged {
        // SAFETY: `vac` owns this vacant tagged slot's payload cell.
        unsafe { self.stage_publish_tagged(value, _vac, _view) }
    }

    #[inline(always)]
    unsafe fn take_before_clear_mp(
        &self,
        _word: u8,
        _parts: Tracked<Self::PublishedParts>,
        _slots: Ghost<Seq<Self>>,
        _index: Ghost<usize>,
        _tag: Ghost<AtomicPointsTo<u8>>,
        _msg: Ghost<FrontMessage<u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (T, Tracked<ViewAt<Self::LinkCell>>) {
        proof_decl! {
            let tracked parts = _parts.get();
            let tracked view = _view.get();
            let tracked mut perm = parts.0.into_inner(*view);
        }
        let value = {
            proof_with! { Tracked(&mut perm) }
            self.value.take()
        };
        proof_decl! {
            let tracked (vac, next) = ViewAt::new_incl(perm, *view);
            *view = next;
        }
        verus_exec_expr! { (value, Tracked(vac)) }
    }

    #[inline(always)]
    unsafe fn finish_take_mp(taken: T, _view: Tracked<&ViewSeen>, _expected: Ghost<T>) -> T {
        taken
    }
}

#[verus_verify]
impl<T: CompactPointer> BoundedMpSlotExec<T> for PointerSlot<T> {
    #[inline(always)]
    fn is_payload_exec(word: *mut u8) -> bool {
        let addr = word.addr();
        addr != 0 && addr != LINK_ADDRESS
    }

    #[inline(always)]
    unsafe fn stage_publish_mp(
        &self,
        value: T,
        _vac: Tracked<ViewAt<()>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> Self::Staged {
        proof_decl! {
            let tracked view = _view.get();
            let tracked staged;
        }
        let raw = {
            proof_with! { Tracked(view) => Tracked(staged) }
            Self::stage_payload(value)
        };
        verus_exec_expr! { (raw, Tracked(staged)) }
    }

    #[inline(always)]
    unsafe fn take_before_clear_mp(
        &self,
        word: *mut u8,
        _parts: Tracked<Self::PublishedParts>,
        _slots: Ghost<Seq<Self>>,
        _index: Ghost<usize>,
        _tag: Ghost<AtomicPointsTo<*mut u8>>,
        _msg: Ghost<FrontMessage<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (Self::TakenPayload, Tracked<ViewAt<()>>) {
        proof_decl! {
            let tracked parts = _parts.get();
            let tracked view = _view.get();
            let tracked lease = parts.0.into_inner(*view);
            let tracked (vac, next) = ViewAt::new_incl((), *view);
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                next@, view@, parts.0.thread_view(),
            );
            euhedral_weak_memory::thread_view::ThreadView::contains_trans(
                next@, parts.0.thread_view(), lease_initialized_at(lease),
            );
            *view = next;
        }
        verus_exec_expr! { ((word, Tracked(lease)), Tracked(vac)) }
    }

    #[inline(always)]
    unsafe fn finish_take_mp(
        taken: Self::TakenPayload,
        _view: Tracked<&ViewSeen>,
        _expected: Ghost<T>,
    ) -> T {
        let (raw, _lease) = taken;
        proof_decl! {
            let tracked lease = _lease.get();
            let tracked view = _view.get();
        }
        // SAFETY: `raw` and `lease` come from the acquired pointer word and its exclusive lease.
        unsafe {
            proof_with! { Tracked(lease), Tracked(view) }
            PointerSlot::<T>::recover_payload(raw)
        }
    }
}
