// verus: proven
//! The followed LINK authorizes one clear at its original slot.

use super::boxed_storage::link_types::{
    Exchange, LinkOffer, LinkPublication, Progress, ReleasedSuccessor, StagedLink,
};
#[cfg(verus_keep_ghost)]
use super::successor::verus::exchange::offered;
use super::{ByteTag, CompactPointer, EMPTY, PointerSlot, PointerTag, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{LINK, LINK_ADDRESS};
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
    type MarkerWord: Copy;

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
            old(tag).covers_messages(acquired.timestamp, old(view)@),
        ensures
            store_relaxed(*old(tag), *final(tag), old(view)@, final(view)@, Self::link_vacancy(),
                cleared@.timestamp, cleared@.message_view),
            cleared@.order == Ordering::Relaxed,
            final(tag).covers_messages(cleared@.timestamp, final(view)@),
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

pub(in crate::queues::chunk) proof fn expose_tagged_link_spec<T>(word: u8)
    ensures
        TaggedSlot::<T>::is_link(word) <==> word == LINK,
        TaggedSlot::<T>::link_vacancy() == EMPTY,
{}

pub(in crate::queues::chunk) proof fn expose_compact_link_spec<T: CompactPointer>(word: *mut u8)
    ensures
        PointerSlot::<T>::is_link(word) <==> word.addr() == LINK_ADDRESS,
        PointerSlot::<T>::link_vacancy() == ptr::null_mut::<u8>(),
{}

pub(in crate::queues::chunk) proof fn expose_tagged_link_words<T>(slot: &TaggedSlot<T>, word: u8)
    ensures
        slot.link_location() == slot.state.loc(),
        TaggedSlot::<T>::is_link(word) <==> word == LINK,
        TaggedSlot::<T>::link_vacancy() == EMPTY,
{}

pub(in crate::queues::chunk) proof fn expose_tagged_link_constants<T>(word: u8)
    ensures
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

pub(in crate::queues::chunk) proof fn expose_compact_link_constants<T: CompactPointer>(word: *mut u8)
    ensures
        PointerSlot::<T>::is_link(word) <==> word.addr() == LINK_ADDRESS,
        PointerSlot::<T>::link_vacancy() == ptr::null_mut::<u8>(),
{}

/// Publishes the LINK marker of one vacant slot.
pub(in crate::queues) trait LinkPublisher: LinkWord {
    #[allow(dead_code, clippy::too_many_arguments, clippy::type_complexity, reason = "the ghost receipts erase from the plain build; exercised by linked_handoff proof")]
    unsafe fn publish_linked<C>(
        &self,
        Tracked(shared): Tracked<&Exchange<C, Self::MarkerWord>>,
        Tracked(writer): Tracked<&mut Progress<C, Self::MarkerWord>>,
        Tracked(claim): Tracked<LinkOffer>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(staged): Tracked<StagedLink<C>>,
        Tracked(successor): Tracked<&AtomicPointsTo<*mut C>>,
        Ghost(vacant): Ghost<nat>,
    ) -> (published: (Ghost<LinkPublication<C, Self::MarkerWord>>, Ghost<AtomicPointsTo<Self::MarkerWord>>,
        Tracked<Option<ReleasedSuccessor<C>>>))
        requires
            old(writer).id() == shared.constant().sender, old(writer)@.is_none(),
            offered(shared.constant().marker, claim, old(view)@),
            shared.constant().link == (|marker| Self::is_link(marker)),
            shared.constant().prior.loc() == self.link_location(),
            self.link_location() == staged.write().slot,
            staged.write().cell.matches(*successor),
            staged.source().is_some() ==> staged.write().activation == staged.source().unwrap().2.positions().pending,
            old(view)@.contains(staged.write().cell.stored_at()),
            sees_latest(shared.constant().prior, old(view)@, vacant),
            old(view)@.contains(shared.constant().prior.hist().thread_view(vacant)),
            shared.constant().prior.hist().get_value(vacant) == Some(Self::link_vacancy()),
        ensures
            final(writer).id() == shared.constant().sender,
            final(writer)@ == Some((published.0@, published.1@)),
            published.1@.loc() == shared.constant().prior.loc(),
            sees_latest(published.1@, final(view)@, published.0@.receipt().timestamp),
            vacant < published.0@.receipt().timestamp,
            published.0@.receipt().order == Ordering::Release,
            published.0@.receipt().message_view.contains(shared.constant().prior.hist().thread_view(vacant)),
            published.0@.successor() == staged.write(),
            Self::is_link(published.0@.marker()),
            published.0@.recorded_by(published.1@),
            store_release(shared.constant().prior, published.1@, old(view)@, final(view)@, published.0@.marker(),
                published.0@.receipt().timestamp, published.0@.receipt().message_view),
            ReleasedSuccessor::issued(staged, published.0@.receipt(), published.2@),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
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
            before.0.covers_retirement(*tag, _acquired@.timestamp, before.1, view@,
                EMPTY, write.timestamp, write.message_view);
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
            before.0.covers_retirement(*tag, _acquired@.timestamp, before.1, view@,
                ptr::null_mut(), write.timestamp, write.message_view);
        }
        verus_exec_expr! { Ghost(write) }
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
