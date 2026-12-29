// verus: proven
//! The initialized value in an ordinary tagged slot.

#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use core::marker::PhantomData;
use vstd::cell::pcell_maybe_uninit::PCell;
use vstd::prelude::*;

mod drop;

verus! {

/// Default ring-buffer slot for arbitrary `T`: a separate state byte plus an uninitialized value
/// cell.
///
/// A producer writes `value` and then release-stores `FULL`; a consumer acquire-loads the state
/// before reading `value`.
pub struct TaggedSlot<T> {
    pub(super) state: ByteTag,
    pub(super) value: TaggedPayload<T>,
}

pub(super) struct TaggedPayload<T> {
    cell: PCell<T>,
    auto_traits: PhantomData<*const ()>,
}

impl<T> TaggedPayload<T> {
    pub(super) closed spec fn id(&self) -> vstd::cell::CellId { self.cell.id() }
}

} // verus!

// SAFETY: Moving the payload moves its sole `PCell<T>` storage for `T`, and `auto_traits` is
// zero-sized. The raw-unit marker cancels `PCell<T>`'s unconditional `Sync` while leaving
// `Unpin`, `UnwindSafe`, `!RefUnwindSafe`, and invariance in `T` to `PCell<T>`.
unsafe impl<T: Send> Send for TaggedPayload<T> {}

#[verus_verify]
impl<T> TaggedPayload<T> {
    #[inline(always)]
    #[verus_spec(result =>
        with -> permission: Tracked<vstd::cell::pcell_maybe_uninit::PointsTo<T>>
        ensures result.id() == permission@.id(), permission@.is_uninit(),
    )]
    pub(super) fn empty() -> Self {
        let (cell, _permission) = PCell::empty();
        proof_with! { |= _permission }
        Self {
            cell,
            auto_traits: PhantomData,
        }
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(permission): Tracked<&mut vstd::cell::pcell_maybe_uninit::PointsTo<T>>
        requires self.id() == old(permission).id(), old(permission).is_uninit(),
        ensures self.id() == final(permission).id(), final(permission).is_init(),
            final(permission).value() == value,
        opens_invariants none
        no_unwind
    )]
    pub(super) fn put(&self, value: T) {
        verus_exec_expr! { self.cell.put(Tracked(permission), value) }
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(permission): Tracked<&mut vstd::cell::pcell_maybe_uninit::PointsTo<T>>
        requires self.id() == old(permission).id(), old(permission).is_init(),
        ensures self.id() == final(permission).id(), final(permission).is_uninit(),
            result == old(permission).value(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn take(&self) -> T {
        verus_exec_expr! { self.cell.take(Tracked(permission)) }
    }

    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the cell permission to the shared borrow"
    )]
    #[verus_spec(result =>
        with Tracked(permission): Tracked<&'a vstd::cell::pcell_maybe_uninit::PointsTo<T>>
        requires self.id() == permission.id(), permission.is_init(),
        ensures *result == permission.value(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn borrow<'a>(&'a self) -> &'a T {
        verus_exec_expr! { self.cell.borrow(Tracked(permission)) }
    }
}

use super::{ByteTag, EMPTY, FULL, Ordering};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{front_history, record_retirement};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{store_relaxed, store_release};
use euhedral_weak_memory::thread_view::ViewAt;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::pcell_maybe_uninit::PointsTo;

mod bounded_poll;
mod bounded_release;
mod bounded_teardown;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod physical;

pub(in crate::queues) use super::boxed_storage::TaggedBoundedState;

verus! {

#[allow(dead_code, reason = "the publication is erased from native Rust")]
pub tracked struct PublishedValue<T> {
    tracked value: ViewAt<PointsTo<T>>,
    ghost release: StoreData,
    ghost tag: vstd::cell::CellId,
}


impl<T> PublishedValue<T> {

    pub(super) proof fn from_tag_release(
        slot: &TaggedSlot<T>, point: AtomicPointsTo<u8>, tracked value: ViewAt<PointsTo<T>>,
        tracked written: super::slot_link::TaggedRelease,
    ) -> (tracked published: Self)
        requires
            written.records(point), written.word() == FULL,
            point.loc() == slot.state.loc(),
            value.value().id() == slot.value.id(), value.value().is_init(),
            written.receipt().message_view.contains(value.thread_view()),
        ensures
            published.matches(slot, point), published.item() == value.value().value(),
            published.receipt() == written.receipt(),
            published.staged_view() == value.thread_view(),
    {
        written.recorded_message(point);
        PublishedValue { value, release: written.receipt(), tag: point.loc() }
    }

    pub(super) closed spec fn matches(&self, slot: &TaggedSlot<T>, tag: AtomicPointsTo<u8>) -> bool {
        &&& slot.value.id() == self.value.value().id()
        &&& slot.state.loc() == self.tag
        &&& self.tag == tag.loc()
        &&& self.value.value().is_init()
        &&& self.release.order == Ordering::Release
        &&& tag.hist().get(self.release.timestamp) == Some((FULL, self.release.message_view))
        &&& self.release.message_view.contains(self.value.thread_view())
    }

    pub(super) proof fn recorded_tag(&self, slot: &TaggedSlot<T>, tag: AtomicPointsTo<u8>)
        requires self.matches(slot, tag),
        ensures tag.hist().get(self.receipt().timestamp) == Some((FULL, self.receipt().message_view)),
    {}

    pub(super) closed spec fn item(&self) -> T { self.value.value().value() }
    pub(super) closed spec fn staged_view(&self) -> ThreadView { self.value.thread_view() }
    pub(super) closed spec fn receipt(&self) -> StoreData { self.release }
    pub(super) open spec fn required_view(&self) -> ThreadView { self.receipt().message_view }

    pub(super) proof fn access(tracked self, slot: &TaggedSlot<T>, tag: AtomicPointsTo<u8>, tracked view: ViewSeen)
        -> (tracked readable: ReadableValue<T>)
        requires self.matches(slot, tag), view@.contains(self.required_view()),
        ensures readable.matches(slot, tag), readable.item() == self.item(),
            readable.receipt() == self.receipt(),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        ReadableValue { value: self.value.into_inner(view), release: self.release, tag: self.tag }
    }
}

#[allow(dead_code, reason = "the acquired payload right is erased from native Rust")]
pub tracked struct ReadableValue<T> {
    tracked value: PointsTo<T>,
    ghost release: StoreData,
    ghost tag: vstd::cell::CellId,
}

impl<T> ReadableValue<T> {
    pub(super) closed spec fn matches(&self, slot: &TaggedSlot<T>, tag: AtomicPointsTo<u8>) -> bool {
        &&& slot.value.id() == self.value.id()
        &&& slot.state.loc() == self.tag
        &&& self.tag == tag.loc()
        &&& self.value.is_init()
        &&& self.release.order == Ordering::Release
        &&& tag.hist().get(self.release.timestamp) == Some((FULL, self.release.message_view))
    }

    pub(super) closed spec fn item(&self) -> T { self.value.value() }
    pub(super) closed spec fn receipt(&self) -> StoreData { self.release }

    pub(super) closed spec fn matches_slot(&self, slot: &TaggedSlot<T>) -> bool {
        slot.value.id() == self.value.id() && self.value.is_init()
    }

    pub(super) proof fn expose_matches_slot(&self, slot: &TaggedSlot<T>, tag: AtomicPointsTo<u8>)
        requires self.matches(slot, tag),
        ensures self.matches_slot(slot),
    {}

    pub(super) proof fn into_value(tracked self, slot: &TaggedSlot<T>) -> (tracked perm: PointsTo<T>)
        requires self.matches_slot(slot),
        ensures perm.id() == slot.value.id(), perm.is_init(), perm.value() == self.item(),
    {
        self.value
    }

    pub(super) proof fn from_value(
        slot: &TaggedSlot<T>,
        tag: AtomicPointsTo<u8>,
        release: StoreData,
        tracked perm: PointsTo<T>,
    ) -> (tracked readable: Self)
        requires
            slot.value.id() == perm.id(),
            perm.is_init(),
            slot.state.loc() == tag.loc(),
            release.order == Ordering::Release,
            tag.hist().get(release.timestamp) == Some((FULL, release.message_view)),
        ensures
            readable.matches(slot, tag),
            readable.matches_slot(slot),
            readable.item() == perm.value(),
            readable.receipt() == release,
    {
        ReadableValue { value: perm, release, tag: tag.loc() }
    }
}

} // verus!

#[verus_verify]
impl<T> TaggedSlot<T> {
    #[inline(always)]
    #[verus_spec(result =>
        with -> init: (Tracked<PointsTo<T>>, Tracked<AtomicPointsTo<u8>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.value.id() == init.0@.id(), init.0@.is_uninit(),
            result.state.loc() == init.1@.loc(),
            init.1@.hist().is_singleton(init.3@, (EMPTY, init.2@@)),
            sees_latest(init.1@, init.2@@, init.3@),
    )]
    pub(super) fn initialize_payload() -> Self {
        proof_decl! { let tracked value; let tracked tag; let tracked view; let ghost stamp; }
        let state = {
            proof_with! { => (Tracked(tag), Tracked(view), Ghost(stamp)) }
            ByteTag::new(EMPTY)
        };
        let payload = {
            proof_with! { => Tracked(value) }
            TaggedPayload::empty()
        };
        proof_with! { |= (Tracked(value), Tracked(tag), Tracked(view), Ghost(stamp)) }
        Self {
            state,
            value: payload,
        }
    }

    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the tagged publication"
    )]
    #[verus_spec(
        with Tracked(permission): Tracked<PointsTo<T>>, Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
            Tracked(view): Tracked<&mut ViewSeen>, Ghost(empty_stamp): Ghost<nat> -> published: Tracked<PublishedValue<T>>
        requires self.value.id() == permission.id(), permission.is_uninit(),
            self.state.loc() == old(tag).loc(),
            sees_latest(*old(tag), old(view)@, empty_stamp),
            old(tag).hist().value(empty_stamp) == EMPTY,
        ensures published@.matches(self, *final(tag)), published@.item() == value,
            published@.staged_view().contains(old(view)@),
            final(view)@.contains(old(view)@),
            published@.receipt().order == Ordering::Release,
            sees_latest(*final(tag), final(view)@, published@.receipt().timestamp),
            store_release(*old(tag), *final(tag), published@.staged_view(), final(view)@,
                FULL, published@.receipt().timestamp, published@.receipt().message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn publish_payload(&self, value: T) {
        proof_decl! {
            let tracked mut permission = permission;
            let ghost starting_view = view@;
            let ghost before = *tag;
        }
        {
            proof_with! { Tracked(&mut permission) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (live, written) = ViewAt::new_incl(permission, *view);
            *view = written;
        }
        let _seal = verus_exec_expr! { self.state.publish_tag(Tracked(tag), Tracked(view)) };
        proof_decl! {
            let tracked seal = _seal.get();
            let ghost release = seal.receipt();
            seal.recorded_message(*tag);
        }
        proof! {
            broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
            before.get_timestamp_monotonic(live.thread_view(), starting_view);
            published_latest(before, *tag, live.thread_view(), view@, FULL, empty_stamp, release);
            assert(tag.hist().get(release.timestamp) == Some((FULL, release.message_view)));
        }
        proof_decl! {
            let tracked published = PublishedValue::from_tag_release(self, *tag, live, seal);
        }
        proof_with! { |= Tracked(published) }
        ()
    }

    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the readable permission to the shared borrow"
    )]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<&'a ReadableValue<T>>
        requires readable.matches_slot(self),
        ensures *result == readable.item(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn borrow_readable<'a>(&'a self) -> &'a T {
        proof_with! { Tracked(&readable.value) }
        self.value.borrow()
    }

    #[inline(always)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof ties the readable permission and view to the shared borrow"
    )]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<&'a ReadableValue<T>>, Tracked(tag): Tracked<&AtomicPointsTo<u8>>,
            Tracked(view): Tracked<&'a ViewSeen>
        requires readable.matches(self, *tag), tag.hist().is_max_timestamp(readable.receipt().timestamp),
            view@.contains(readable.receipt().message_view),
        ensures *result == readable.item(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn peek_payload<'a>(&'a self) -> &'a T {
        proof_with! { Tracked(&readable.value) }
        self.value.borrow()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<ReadableValue<T>>, Ghost(tag): Ghost<AtomicPointsTo<u8>>
            -> cell: Tracked<PointsTo<T>>
        requires readable.matches(self, tag),
        ensures
            result == readable.item(),
            cell@.id() == self.value.id(),
            cell@.is_uninit(),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn take_readable(&self) -> T {
        proof_decl! { let tracked mut permission = readable.value; }
        let value = {
            proof_with! { Tracked(&mut permission) }
            self.value.take()
        };
        proof_with! { |= Tracked(permission) }
        value
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(readable): Tracked<ReadableValue<T>>, Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> retired: (Tracked<ViewAt<PointsTo<T>>>, Ghost<StoreData>, Ghost<ThreadView>)
        requires readable.matches(self, *old(tag)),
            sees_latest(*old(tag), old(view)@, readable.receipt().timestamp),
            old(view)@.contains(readable.receipt().message_view),
        ensures result == readable.item(), final(tag).loc() == self.state.loc(),
            retired.0@.value().id() == self.value.id(),
            retired.0@.value().is_uninit(), final(view)@.contains(retired.0@.thread_view()),
            retired.1@.order == Ordering::Relaxed,
            final(view)@.contains(retired.2@), final(view)@.contains(old(view)@),
            sees_latest(*final(tag), final(view)@, retired.1@.timestamp),
            readable.receipt().timestamp < retired.1@.timestamp,
            final(tag).hist().value(retired.1@.timestamp) == EMPTY,
            front_history(*final(tag), retired.1@.timestamp, EMPTY, None),
            store_relaxed(*old(tag), *final(tag), old(view)@, retired.2@,
                EMPTY, retired.1@.timestamp, retired.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn take_payload(&self) -> T {
        proof_decl! {
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            let tracked mut permission = readable.value;
            let ghost before_tag = *tag;
            let ghost before_view = view@;
            let ghost full = readable.receipt().timestamp;
            let ghost clear;
        }
        let value = {
            proof_with! { Tracked(&mut permission) }
            self.value.take()
        };
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(clear) }
            self.state.store(EMPTY, Ordering::Relaxed);
        }
        proof! {
            broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
            published_latest(before_tag, *tag, before_view, view@, EMPTY, full, clear);
            record_retirement(before_tag, *tag, full, EMPTY, clear);
        }
        proof_decl! {
            let ghost cleared = view@;
            let tracked (retired, read) = ViewAt::new_incl(permission, *view);
            *view = read;
        }
        proof! {
            broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
            tag.get_timestamp_monotonic(view@, cleared);
            assert(sees_latest(*tag, view@, clear.timestamp));
        }
        proof_with! { |= (Tracked(retired), Ghost(clear), Ghost(cleared)) }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(tag): Tracked<AtomicPointsTo<u8>>, Tracked(readable): Tracked<Option<ReadableValue<T>>>,
            Tracked(view): Tracked<ViewSeen>, Ghost(tip): Ghost<nat>
            -> dropped: Tracked<Option<Dropped<T>>>
        requires
            old(self).state.loc() == tag.loc(),
            tag.hist().is_max_timestamp(tip),
            readable.is_some() == (tag.hist().value(tip) == FULL),
            readable matches Some(full) ==> full.matches(old(self), tag)
                && full.receipt().timestamp == tip && view@.contains(full.receipt().message_view),
        ensures
            dropped@.is_some() == readable.is_some(),
            readable matches Some(full) ==> dropped@ matches Some(item) && item.value() == full.item(),
        opens_invariants any
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    pub(super) fn drop_payload_if_full(&mut self) {
        proof_decl! { let tracked mut dropped = None; }
        let state = {
            proof_with! { Tracked(tag), Ghost(tip) }
            self.state.word_for_drop()
        };
        if *state == FULL {
            *state = EMPTY;
            proof_decl! {
                let tracked full = readable.tracked_unwrap();
                let tracked permission = full.value;
            }
            proof_decl! { let tracked item; }
            // SAFETY: The tag matched the exact initialized permission and has been retired.
            unsafe {
                proof_with! { Tracked(permission) => Tracked(item) }
                self.value.drop_in_place()
            };
            proof_decl! { dropped = Some(item); }
        }
        proof_with! { |= Tracked(dropped) }
        ()
    }
}
