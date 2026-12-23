// verus: proven
//! The followed LINK authorizes one clear at its original slot.

#[cfg(verus_keep_ghost)]
use super::LINK;
use super::LINK_ADDRESS;
use super::boxed_storage::link_types::{LinkPublication, ReleasedSuccessor, StagedLink};
use super::{ByteTag, CompactPointer, EMPTY, PointerSlot, PointerTag, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::published_latest;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, StoreData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, store_relaxed, store_release};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use std::{ptr, sync::atomic::Ordering};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, group_view_history};

pub trait LinkWord: Sized {
    type MarkerWord;

    spec fn link_location(&self) -> CellId;
    spec fn is_link(word: Self::MarkerWord) -> bool;
    spec fn link_vacancy() -> Self::MarkerWord;

}

pub trait LinkClearance: LinkWord {
    unsafe fn clear_followed_link(
        &self, Tracked(tag): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(acquired): Ghost<LoadData>,
    ) -> (cleared: Ghost<StoreData>)
        requires
            old(tag).loc() == self.link_location(),
            acquired.order == Ordering::Acquire,
            old(tag).hist().is_max_timestamp(acquired.timestamp),
            old(tag).get_timestamp(old(view)@) matches Some(seen) && acquired.timestamp <= seen,
            old(tag).hist().get(acquired.timestamp)
                matches Some((word, seen)) && Self::is_link(word) && seen == acquired.message_view,
            old(view)@.contains(acquired.message_view),
        ensures
            store_relaxed(*old(tag), *final(tag), old(view)@, final(view)@, Self::link_vacancy(),
                cleared@.timestamp, cleared@.message_view),
            cleared@.order == Ordering::Relaxed,
            acquired.timestamp < cleared@.timestamp,
            final(tag).loc() == self.link_location(),
            final(tag).hist().get_value(cleared@.timestamp) == Some(Self::link_vacancy()),
            final(tag).hist().is_max_timestamp(cleared@.timestamp),
            final(tag).get_timestamp(final(view)@) matches Some(seen) && cleared@.timestamp <= seen,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind;
}

impl<T> LinkWord for TaggedSlot<T> {
    type MarkerWord = u8;

    closed spec fn link_location(&self) -> CellId { self.state.loc() }
    closed spec fn is_link(word: u8) -> bool { word == LINK }
    closed spec fn link_vacancy() -> u8 { EMPTY }
}

impl<T: CompactPointer> LinkWord for PointerSlot<T> {
    type MarkerWord = *mut u8;

    closed spec fn link_location(&self) -> CellId { self.ptr.loc() }
    closed spec fn is_link(word: *mut u8) -> bool { word.addr() == LINK_ADDRESS }
    closed spec fn link_vacancy() -> *mut u8 { ptr::null_mut() }
}

pub(in crate::queues::chunk) proof fn expose_tagged_link_words<T>(slot: &TaggedSlot<T>, word: u8)
    ensures
        slot.link_location() == slot.state.loc(),
        TaggedSlot::<T>::is_link(word) <==> word == LINK,
        TaggedSlot::<T>::link_vacancy() == EMPTY,
{}

pub(in crate::queues::chunk) proof fn expose_compact_link_words<T: CompactPointer>(
    slot: &PointerSlot<T>, word: *mut u8,
)
    ensures
        slot.link_location() == slot.ptr.loc(),
        PointerSlot::<T>::is_link(word) <==> word.addr() == LINK_ADDRESS,
        PointerSlot::<T>::link_vacancy() == ptr::null_mut::<u8>(),
{}

/// Publishes the LINK marker of one vacant slot.
pub(in crate::queues) trait LinkPublisher: LinkWord {
    #[allow(clippy::type_complexity, reason = "the ghost receipts erase from the plain build")]
    unsafe fn publish_linked<C>(
        &self,
        Tracked(point): Tracked<&mut AtomicPointsTo<Self::MarkerWord>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(staged): Tracked<StagedLink<C>>,
        Tracked(successor): Tracked<&AtomicPointsTo<*mut C>>,
        Ghost(vacant): Ghost<nat>,
    ) -> (published: (Tracked<LinkPublication<C, Self::MarkerWord>>, Tracked<Option<ReleasedSuccessor<C>>>))
        requires
            old(point).loc() == self.link_location(),
            self.link_location() == staged.write().slot,
            staged.write().cell.matches(*successor),
            staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending,
            old(view)@.contains(staged.write().cell.stored_at()),
            sees_latest(*old(point), old(view)@, vacant),
            old(view)@.contains(old(point).hist().thread_view(vacant)),
            old(point).hist().get_value(vacant) == Some(Self::link_vacancy()),
        ensures
            final(point).loc() == old(point).loc(),
            sees_latest(*final(point), final(view)@, published.0@.receipt().timestamp),
            vacant < published.0@.receipt().timestamp,
            published.0@.receipt().order == Ordering::Release,
            published.0@.receipt().message_view.contains(old(point).hist().thread_view(vacant)),
            published.0@.successor() == staged.write(),
            Self::is_link(published.0@.marker()),
            published.0@.recorded_by(*final(point)),
            store_release(*old(point), *final(point), old(view)@, final(view)@, published.0@.marker(),
                published.0@.receipt().timestamp, published.0@.receipt().message_view),
            ReleasedSuccessor::issued(staged, published.0@.receipt(), published.1@),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind;
}

} // verus!

#[verus_verify]
impl<T> LinkClearance for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn clear_followed_link(
        &self,
        _tag: Tracked<&mut AtomicPointsTo<u8>>,
        _view: Tracked<&mut ViewSeen>,
        _acquired: Ghost<LoadData>,
    ) -> Ghost<StoreData> {
        proof_decl! {
            let tracked tag = _tag.get();
            let tracked view = _view.get();
            let ghost before = (*tag, view@);
            let ghost write;
        }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(write) }
            self.state.clear_link();
        }
        proof_decl! {
            published_latest(before.0, *tag, before.1, view@, EMPTY, _acquired@.timestamp, write);
        }
        verus_exec_expr! { Ghost(write) }
    }
}

#[verus_verify]
impl<T: CompactPointer> LinkClearance for PointerSlot<T> {
    #[inline(always)]
    unsafe fn clear_followed_link(
        &self,
        _tag: Tracked<&mut AtomicPointsTo<*mut u8>>,
        _view: Tracked<&mut ViewSeen>,
        _acquired: Ghost<LoadData>,
    ) -> Ghost<StoreData> {
        proof_decl! {
            let tracked tag = _tag.get();
            let tracked view = _view.get();
            let ghost before = (*tag, view@);
            let ghost write;
        }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(write) }
            self.ptr.clear_link();
        }
        proof_decl! {
            published_latest(before.0, *tag, before.1, view@, ptr::null_mut(), _acquired@.timestamp, write);
        }
        verus_exec_expr! { Ghost(write) }
    }
}

#[verus_verify]
impl<T> LinkPublisher for TaggedSlot<T> {
    #[allow(
        clippy::type_complexity,
        reason = "the ghost receipts erase from the plain build"
    )]
    #[inline(always)]
    unsafe fn publish_linked<C>(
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
            let tracked made;
            let tracked freed;
            expose_tagged_link_words(self, 0u8);
        }
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant) => (Tracked(made), Tracked(freed)) }
            self.state.publish_link::<C>();
        }
        verus_exec_expr! { (Tracked(made), Tracked(freed)) }
    }
}

#[verus_verify]
impl<T: CompactPointer> LinkPublisher for PointerSlot<T> {
    #[allow(
        clippy::type_complexity,
        reason = "the ghost receipts erase from the plain build"
    )]
    #[inline(always)]
    unsafe fn publish_linked<C>(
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
            let tracked made;
            let tracked freed;
            expose_compact_link_words(self, ptr::null_mut::<u8>());
        }
        // Strict provenance: the marker is the null pointer moved to the LINK address.
        let marker = ptr::null_mut::<u8>().with_addr(LINK_ADDRESS);
        {
            proof_with! { Tracked(point), Tracked(view), Tracked(staged), Tracked(successor), Ghost(vacant) => (Tracked(made), Tracked(freed)) }
            self.ptr.publish_link::<C>(marker);
        }
        verus_exec_expr! { (Tracked(made), Tracked(freed)) }
    }
}

#[verus_verify]
impl ByteTag {
    #[inline(always)]
    #[verus_spec(
        with Tracked(tag): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> cleared: Ghost<StoreData>
        requires self.loc() == old(tag).loc(),
        ensures
            cleared@.order == Ordering::Relaxed,
            store_relaxed(*old(tag), *final(tag), old(view)@, final(view)@, EMPTY,
                cleared@.timestamp, cleared@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn clear_link(&self) {
        proof_decl! { let ghost write; }
        proof_with! { |= Ghost(write) }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(write) }
            self.store(EMPTY, Ordering::Relaxed);
        }
    }
}

#[verus_verify]
impl PointerTag {
    #[inline(always)]
    #[verus_spec(
        with Tracked(tag): Tracked<&mut AtomicPointsTo<*mut u8>>, Tracked(view): Tracked<&mut ViewSeen>
            -> cleared: Ghost<StoreData>
        requires self.loc() == old(tag).loc(),
        ensures
            cleared@.order == Ordering::Relaxed,
            store_relaxed(*old(tag), *final(tag), old(view)@, final(view)@, ptr::null_mut::<u8>(),
                cleared@.timestamp, cleared@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn clear_link(&self) {
        proof_decl! { let ghost write; }
        proof_with! { |= Ghost(write) }
        {
            proof_with! { Tracked(tag), Tracked(view) => Ghost(write) }
            self.store(ptr::null_mut(), Ordering::Relaxed);
        }
    }
}
