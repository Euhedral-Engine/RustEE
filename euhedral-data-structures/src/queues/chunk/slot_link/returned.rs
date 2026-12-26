// verus: proven
//! A successful reservation owns its allocation through the Release of the corresponding item.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod proof;
pub(in crate::queues) use crate::queues::chunk::boxed_storage::{
    BatchProgress, ClaimWindow, Pending, Published,
};
use crate::queues::chunk::{Chunk, CompactPointer, PointerSlot, SlotStorage, TaggedSlot};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::FULL;
use crate::queues::chunk::boxed_storage::Protocol;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_allocation::compact_payload_word;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::physical::{packed_item, records as compact_records};
use crate::queues::chunk::front_selection::FrontWord;
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::retirement::verus::tagged_key;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::TailReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{Life, PosState};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::{self, Loan};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, store_release};
use euhedral_weak_memory::thread_view::Objective;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{Key, Slots};
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

/// A typed chunk borrow independent of the sealed slot dispatch.
pub(in crate::queues) trait Allocation<S: FrontWord>: Sized {
    type Queue;
    type Lease;
    type Protocol: Objective;

    spec fn size(core: &Self::Queue) -> int;
    spec fn index(core: &Self::Queue, position: i64) -> int;
    spec fn binds(lease: Self::Lease, pointer: *mut Self) -> bool;
    spec fn slots(lease: Self::Lease) -> Seq<S>;
    spec fn initialized(lease: Self::Lease) -> ThreadView;

    /// # Safety
    /// The caller holds this allocation's lease and the index is in range.
    unsafe fn borrow_slot<'a>(
        core: &Self::Queue, pointer: *mut Self, position: i64, Tracked(lease): Tracked<&'a Self::Lease>,
        Tracked(seen): Tracked<&ViewSeen>,
    ) -> (slot: &'a S)
        requires Self::binds(*lease, pointer), seen@.contains(Self::initialized(*lease)),
            Self::size(core) == Self::slots(*lease).len(),
        ensures *slot == Self::slots(*lease)[Self::index(core, position)],
        opens_invariants any;
}

pub(in crate::queues) trait Payload<T>: FrontWord {
    spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool;
    spec fn item(record: Self::Record) -> T;
}

pub(in crate::queues::chunk) proof fn tagged_accepts<T>(key: Key<TaggedSlot<T>>, slots: Seq<TaggedSlot<T>>)
    requires key == tagged_key(slots, key.first, key.initial, key.registry, key.reader),
    ensures TaggedSlot::<T>::accepts(key, slots),
{}

pub(in crate::queues) trait Publisher<T>: Payload<T> {

    /// # Safety
    /// The caller holds the claim on this vacant index in the original allocation.
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue, pointer: *mut C, position: i64, value: T,
        Tracked(shared): Tracked<&ClaimWindow<Self, C>>, Tracked(pending): Tracked<Pending<Self, C>>,
        Tracked(seen): Tracked<&mut ViewSeen>,
    ) -> (sent: Tracked<Published<Self, C>>)
        requires ready::<T, Self, C>(shared, pending, core, pointer, position, old(seen)@),
        ensures delivered(sent@, pending, value, old(seen)@, final(seen)@), final(seen)@.contains(old(seen)@),
        opens_invariants any;
}

pub(in crate::queues) open spec fn ready<T, S: Payload<T>, C: Allocation<S>>(
    shared: &ClaimWindow<S, C>, pending: Pending<S, C>, core: &C::Queue, pointer: *mut C, position: i64, seen: ThreadView,
) -> bool {
    let k = pending.key;
    let (grant, cell) = pending.grant;
    let p = grant.right().position;
    let owner = grant.share().resource();
    let slots = C::slots(owner);
    let index = k.index(p);
    let ctx = shared.constant();
    &&& ctx.0 == guarded_key(k, owner, pending.id) && ctx.1 == pending.instance
    &&& forall |a: Slots<S, C>, b: Slots<S, C>, protocol: C::Protocol|
        #[trigger] (ctx.2)(a, protocol) && a.end == #[trigger] b.end && a.frozen == b.frozen ==> (ctx.2)(b, protocol)
    &&& S::accepts(k, slots)
    &&& index < k.slots() && k.slots() == slots.len()
    &&& C::size(core) == slots.len()
    &&& C::index(core, position) == index
    &&& represents(position, 2 * p)
    &&& C::binds(owner, pointer)
    &&& seen.contains(C::initialized(owner)) && seen.contains(k.initial) && seen.contains(grant.right().mark@.granted)
    &&& grant.issued_for(pending.winner, pending.generation)
    &&& grant.right().ticket.instance_id() == k.registry
    &&& grant.right().mark@.seen == k.initial
    &&& grant.share().valid(pending.id, remaining((index + 1) as nat))
    &&& (k.vacant)(index, cell, k.initial)
    &&& 0 <= pending.offset && pending.winner.interval().2 + 2 * pending.offset == 2 * p < pending.winner.interval().3
}

pub(in crate::queues) closed spec fn delivered<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, pending: Pending<S, C>, value: T, before: ThreadView, after: ThreadView,
) -> bool {
    let owner = pending.grant.0.share().resource();
    let right = pending.grant.0.right();
    let p = right.position;
    let i = pending.key.index(p);
    &&& sent.winner.interval().2 + 2 * sent.offset == 2 * p
    &&& sent.winner == pending.winner && sent.offset == pending.offset && sent.generation == pending.generation
    &&& sent.life.valid() && sent.life.key == guarded_key(pending.key, owner, pending.id)
    &&& sent.life.state(p) == PosState::Published && sent.life.marks[p].id() == right.mark.id()
    &&& sent.life.records.contains_key(p) && S::item(sent.life.records[p].0) == value
    &&& loan::value(sent.life.records[p].1) == pending.grant.0.share()
    &&& sent.life.stamp(p) == sent.release.timestamp
    &&& sent.life.points[i].loc() == pending.key.cells[i as int]
    &&& (pending.key.full)(sent.word)
    &&& sent.start.contains(before)
    &&& store_release(sent.before, sent.life.points[i], sent.start, after, sent.word,
        sent.release.timestamp, sent.release.message_view)
}

/// The consumer may already have removed this occurrence by the time the producer returns.
pub(in crate::queues) closed spec fn publication_id<S: FrontWord, C: Allocation<S>>(
    sent: Published<S, C>,
) -> (TailReservation, nat, int) {
    (sent.winner, sent.generation, sent.offset)
}

pub(in crate::queues) closed spec fn stored<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, position: int,
) -> (vstd::resource::Loc, T) {
    (sent.life.marks[position].id(), S::item(sent.life.records[position].0))
}

pub(in crate::queues) open spec fn occurrence<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, winner: TailReservation, generation: nat,
    offset: int, position: int, mark: vstd::resource::Loc, value: T,
) -> bool {
    &&& publication_id(sent) == (winner, generation, offset)
    &&& winner.interval().2 + 2 * offset == 2 * position
    &&& stored(sent, position) == (mark, value)
}

pub(in crate::queues) proof fn publication<T, S: Payload<T>, C: Allocation<S>>(
    sent: Published<S, C>, pending: Pending<S, C>, value: T, before: ThreadView, after: ThreadView,
)
    requires delivered(sent, pending, value, before, after),
    ensures occurrence(sent, pending.winner, pending.generation, pending.offset,
        pending.grant.0.right().position, pending.grant.0.right().mark.id(), value),
{}

impl<T, S: SlotStorage<T>> Allocation<S> for Chunk<T, S> {
    type Queue = Core<T, S>;
    type Lease = ChunkLease<T, S>;
    type Protocol = Protocol<T, S>;

    open spec fn size(core: &Self::Queue) -> int { core.ring_layout().slots() as int }
    open spec fn index(core: &Self::Queue, position: i64) -> int { core.slot_index(position) }
    open spec fn binds(lease: Self::Lease, pointer: *mut Self) -> bool { lease.binds(pointer) }
    open spec fn slots(lease: Self::Lease) -> Seq<S> { lease.chunk_value().slot_values() }
    open spec fn initialized(lease: Self::Lease) -> ThreadView { lease.initialized_at() }

    #[inline(always)]
    unsafe fn borrow_slot<'a>(
        core: &Self::Queue,
        pointer: *mut Self,
        position: i64,
        lease: Tracked<&'a Self::Lease>,
        seen: Tracked<&ViewSeen>,
    ) -> &'a S {
        // SAFETY: The slot grant holds the exact allocation through this borrow.
        let chunk = unsafe { crate::queues::chunk::raw_owner::borrow_raw(pointer, lease, seen) };
        // SAFETY: The index is in the slot array of that allocation.
        unsafe { core.slot_at(chunk, position) }
    }
}

impl<T> Payload<T> for TaggedSlot<T> {
    closed spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool {
        key == tagged_key(slots, key.first, key.initial, key.registry, key.reader)
    }

    closed spec fn item(record: Self::Record) -> T { record.0.value().value() }
}

pub(in crate::queues::chunk) proof fn expose_tagged_item<T>(record: <TaggedSlot<T> as FrontWord>::Record)
    ensures TaggedSlot::<T>::item(record) == record.0.value().value(),
{}
}

#[verus_verify]
impl<T> Publisher<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        value: T,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _pending: Tracked<Pending<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<Published<Self, C>> {
        proof_decl! {
            let tracked pending = _pending.get();
            let tracked seen = _seen.get();
            let tracked shared = _shared.get();
            let tracked instance = pending.instance;
            let tracked (grant, cell) = pending.grant;
            let tracked (right, share) = grant.into_parts();
            let ghost slots = C::slots(share.resource());
            let ghost p = right.position;
            let ghost i = pending.key.index(p);
            let ghost base = seen@;
            assert(C::index(core, position) == i);
            let tracked mut permission = take_tagged_vacancy(slots, i, cell, pending.key.initial, *seen);
            let tracked loan = Loan::start(share, seen);
            ThreadView::contains_trans(seen@, base, C::initialized(share.resource()));
        }
        // SAFETY: This reservation holds its slot's share until the Release.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        {
            proof_with! { Tracked(&mut permission) }
            slot.value.put(value);
        }
        proof_decl! {
            let tracked (staged, written) = ViewAt::new_incl(permission, *seen);
            *seen = written;
        }
        proof_decl! {
            let ghost start = seen@;
            let ghost target = *slot;
            let tracked sent;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut live, protocol) = Life::open_shared(key, state, instance);
                let ghost before = live;
                proof { live.slot_words(i); }
                let tracked mut point = live.extract_word(i);
                let Tracked(seal) = slot.state.publish_tag(Tracked(&mut point), Tracked(&mut *seen));
                proof {
                    let tracked returned = loan.finish();
                    let tracked filled = PublishedValue::from_tag_release(&target, point, staged, seal);
                    let tracked parts = filled.pack_recorded(slots, i, point);
                    let ghost release = filled.receipt();
                    ThreadView::contains_trans(start, returned.0.thread_view(), base);
                    ThreadView::contains_trans(start, base, pending.key.initial);
                    ThreadView::contains_trans(start, base, right.mark@.granted);
                    ThreadView::contains_trans(release.message_view, start, returned.0.thread_view());
                    live.publish(before, right, (parts, returned), point, FULL, release, start, seen@);
                    ThreadView::contains_trans(seen@, start, base);
                    sent = Published {
                        winner: pending.winner, offset: pending.offset, generation: pending.generation,
                        life: live, before: before.points[i], start, release, word: FULL,
                    };
                    state = live.share(key, protocol);
                }
            });
            Tracked(sent)
        }}
    }
}

verus! {
impl<T: CompactPointer> Payload<T> for PointerSlot<T> {
    closed spec fn accepts(key: Key<Self>, slots: Seq<Self>) -> bool {
        &&& key.cells == Seq::new(slots.len(), |i: int| slots[i].ptr.loc())
        &&& key.full == compact_payload_word()
        &&& key.records == (|i, r, point, message| compact_records(slots, i, r, point, message))
    }

    closed spec fn item(record: Self::Record) -> T { packed_item(record) }
}

pub(in crate::queues::chunk) proof fn expose_compact_item<T: CompactPointer>(record: <PointerSlot<T> as FrontWord>::Record)
    ensures PointerSlot::<T>::item(record) == packed_item(record),
{}
}

#[verus_verify]
impl<T: CompactPointer> Publisher<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn publish_reserved<C: Allocation<Self>>(
        core: &C::Queue,
        pointer: *mut C,
        position: i64,
        value: T,
        _shared: Tracked<&ClaimWindow<Self, C>>,
        _pending: Tracked<Pending<Self, C>>,
        _seen: Tracked<&mut ViewSeen>,
    ) -> Tracked<Published<Self, C>> {
        proof_decl! {
            let tracked pending = _pending.get();
            let tracked seen = _seen.get();
            let tracked shared = _shared.get();
            let tracked instance = pending.instance;
            let tracked (grant, cell) = pending.grant;
            let tracked (right, share) = grant.into_parts();
            let ghost slots = C::slots(share.resource());
            let ghost p = right.position;
            let ghost i = pending.key.index(p);
            let ghost base = seen@;
            assert(C::index(core, position) == i);
            let tracked staged;
            let tracked loan = Loan::start(share, seen);
            ThreadView::contains_trans(seen@, base, C::initialized(share.resource()));
        }
        // SAFETY: This reservation holds its slot's share until the Release.
        let slot = verus_exec_expr! { unsafe {
            C::borrow_slot(core, pointer, position, Tracked(loan.borrow().borrow()), Tracked(&*seen))
        } };
        let raw = {
            proof_with! { Tracked(&mut *seen) => Tracked(staged) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost start = seen@;
            let ghost target = *slot;
            let tracked sent;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                let ghost key = shared.constant();
                let tracked (mut live, protocol) = Life::open_shared(key, state, instance);
                let ghost before = live;
                proof { live.slot_words(i); }
                let tracked mut point = live.extract_word(i);
                let Tracked(seal) = slot.ptr.atomic.store_for_peek(raw, Tracked(&mut point), Tracked(&mut *seen));
                proof {
                    let tracked returned = loan.finish();
                    let ghost release = seal.receipt();
                    let tracked parts = crate::queues::chunk::compact_payload::pack_release(
                        slots, i, point, staged, seal, raw, value);
                    assert(packed_item(parts) == value);
                    ThreadView::contains_trans(start, returned.0.thread_view(), base);
                    ThreadView::contains_trans(start, base, pending.key.initial);
                    ThreadView::contains_trans(start, base, right.mark@.granted);
                    ThreadView::contains_trans(release.message_view, start, returned.0.thread_view());
                    live.publish(before, right, (parts, returned), point, raw, release, start, seen@);
                    ThreadView::contains_trans(seen@, start, base);
                    sent = Published {
                        winner: pending.winner, offset: pending.offset, generation: pending.generation,
                        life: live, before: before.points[i], start, release, word: raw,
                    };
                    state = live.share(key, protocol);
                }
            });
            Tracked(sent)
        }}
    }
}
