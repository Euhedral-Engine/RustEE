// verus: proven
//! The native chunk reuse counters and cells.

use crate::box_lease;
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, PAtomicWeakUsize};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::box_lease::BoxLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_acquire, load_relaxed, store_insert_history,
    store_relaxed, store_release, store_timestamp_in_view,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::CellLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_history::{CursorHistory, CursorObservation};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_reuse::counter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{
    IdleRights, RingInvariant, SampleFrom, SideRight, Window,
};
use vstd::open_atomic_invariant;

verus! {

broadcast use {
    euhedral_weak_memory::atomic_weak::group_view_history,
    euhedral_weak_memory::thread_view::group_thread_view_axioms,
};

#[repr(transparent)]
pub(in crate::queues::chunk) struct Cursor {
    atomic: PAtomicWeakUsize,
}

impl Cursor {
    pub(in crate::queues::chunk) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

#[repr(transparent)]
pub(in crate::queues::chunk) struct Cell<T> {
    atomic: PAtomicWeakPtr<T>,
}

impl<T> Cell<T> {
    pub(in crate::queues::chunk) closed spec fn loc(&self) -> CellId { self.atomic.loc() }
}

} // verus!

#[verus_verify]
impl Cursor {
    #[verus_spec(result =>
        with -> initial: (Tracked<AtomicPointsTo<usize>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (value, initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
    )]
    pub(in crate::queues::chunk) fn new(value: usize) -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakUsize::new(value);
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }

    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the reuse interval is erased"
    )]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(source): Ghost<SampleFrom>
        requires
            self.loc() == if source.head() { invariant.constant().head } else { invariant.constant().tail },
            order == if source.peer() { Ordering::Acquire } else { Ordering::Relaxed },
            old(owner).id() == if source is OwnHead || source is PeerTail {
                invariant.constant().head_owner
            } else {
                invariant.constant().tail_owner
            },
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(),
            final(owner)@.position == old(owner)@.position,
            final(owner)@.pending == old(owner)@.pending,
            final(view)@.contains(old(view)@),
            final(view)@.contains(final(owner)@.view),
            if source.peer() {
                result == counter(final(owner)@.peer_position)
                    && old(owner)@.peer_position <= final(owner)@.peer_position
                    && (if source is PeerHead {
                        0 <= final(owner)@.position - final(owner)@.peer_position <= invariant.constant().max
                    } else {
                        0 <= final(owner)@.peer_position - final(owner)@.position <= invariant.constant().max
                    })
            } else {
                final(owner)@ == old(owner)@ && result == counter(old(owner)@.position)
            },
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn sample<T>(&self, order: Ordering) -> usize {
        verus_exec_expr! {{
            let value;
            open_atomic_invariant!(invariant.inner() => state => {
                let ghost key = invariant.constant();
                let tracked mut window = Window::unpack(state, key);
                let ghost before = view@;
                proof {
                    if source is OwnHead || source is PeerTail {
                        window.taker.agree(owner);
                    } else {
                        window.returner.agree(owner);
                    }
                }
                let tracked cursor = if source.head() { &window.head } else { &window.tail };
                let ghost floor = if source.peer() { owner@.peer_sample } else { cursor.stamp() };
                proof { cursor.point.get_timestamp_monotonic(view@, owner@.view); }
                let (raw, Ghost(read)) = self.atomic.load(order, Tracked(view), Tracked(&cursor.point));
                value = raw;
                proof {
                    assert(read.order == order);
                    cursor.read_position(raw, read, before, view@, floor);
                    if source is PeerHead {
                        cursor.position_at_most_tip(read.timestamp);
                        window.sample_head(key, owner, read.timestamp, view@);
                    } else if source is PeerTail {
                        cursor.position_at_most_tip(read.timestamp);
                        window.sample_tail(key, owner, read.timestamp, view@);
                    }
                    state = window.pack(key);
                }
            });
            value
        }}
    }

    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the reuse interval is erased"
    )]
    #[verus_spec(
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(head): Ghost<bool>
        requires
            self.loc() == if head { invariant.constant().head } else { invariant.constant().tail },
            old(owner).id() == if head { invariant.constant().head_owner } else { invariant.constant().tail_owner },
            old(owner)@.pending,
            old(view)@.contains(old(owner)@.view),
            next == counter(old(owner)@.position + 1),
        ensures
            final(owner).id() == old(owner).id(),
            final(owner)@.position == old(owner)@.position + 1,
            final(owner)@.peer_position == old(owner)@.peer_position,
            !final(owner)@.pending,
            final(view)@ == final(owner)@.view,
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn publish<T>(&self, next: usize) {
        verus_exec_expr! {{
            open_atomic_invariant!(invariant.inner() => state => {
                let ghost key = invariant.constant();
                let tracked mut window = Window::unpack(state, key);
                proof {
                    if head {
                        window.taker.agree(owner);
                    } else {
                        window.returner.agree(owner);
                    }
                }
                let ghost before = view@;
                let ghost prior = window;
                let tracked (mut changing, fixed) =
                    if head { (window.head, window.tail) } else { (window.tail, window.head) };
                let ghost past_cursor = changing;
                proof { changing.point.get_timestamp_monotonic(view@, owner@.view); }
                let Ghost(written) = self.atomic.store(next, Ordering::Release, Tracked(view), Tracked(&mut changing.point));
                proof {
                    let tracked successor = CursorHistory::advance(past_cursor, changing.point, next, before, view@, written);
                    if head {
                        window.head = successor;
                        window.tail = fixed;
                        window.publish_head(prior, key, owner, view@);
                    } else {
                        window.head = fixed;
                        window.tail = successor;
                        window.publish_tail(prior, key, owner, view@);
                    }
                    state = window.pack(key);
                }
            });
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the reuse interval is erased"
    )]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(head): Ghost<bool>, Tracked(idle): Tracked<IdleRights>
            -> observation: Ghost<CursorObservation>
        requires
            self.loc() == if head { invariant.constant().head } else { invariant.constant().tail },
            (invariant.constant().observes_idle(idle, old(view)@)),
        ensures
            observation@.location == self.loc(),
            observation@.read.order == Ordering::Acquire,
            result == counter(observation@.position),
            idle matches Some((taker, returner)) ==> {
                &&& observation@.position == if head { taker@.position } else { returner@.position }
                &&& 0 <= returner@.position - taker@.position <= invariant.constant().max
            },
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn observe<T>(&self) -> usize {
        proof_decl! { let ghost observed; }
        let value = verus_exec_expr! {{
            let raw;
            open_atomic_invariant!(invariant.inner() => state => {
                let ghost key = invariant.constant();
                let tracked window = Window::unpack(state, key);
                let tracked cursor = if head { &window.head } else { &window.tail };
                let ghost before = view@;
                proof {
                    if let Some((taker, returner)) = idle {
                        window.taker.agree(taker);
                        window.returner.agree(returner);
                        let ghost covering = if head { taker@.view } else { returner@.view };
                        cursor.point.get_timestamp_monotonic(before, covering);
                        assert(cursor.seen(before, cursor.stamp()));
                    }
                }
                let (value, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&cursor.point));
                raw = value;
                proof {
                    assert(read.order == Ordering::Acquire);
                    assert(load_acquire(cursor.point, before, view@, raw, read.timestamp, read.message_view));
                    assert(cursor.has(read.timestamp));
                    if idle.is_some() {
                        cursor.read_position(raw, read, before, view@, cursor.stamp());
                    }
                    observed = CursorObservation { location: self.loc(), position: cursor.position(read.timestamp), read };
                    state = window.pack(key);
                }
            });
            raw
        }};
        proof_with! { |= Ghost(observed) }
        value
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&AtomicPointsTo<usize>>
            -> observation: Ghost<LoadData>
        requires self.loc() == point.loc(), order == Ordering::Relaxed || order == Ordering::Acquire,
        ensures
            observation@.order == order,
            if order == Ordering::Relaxed {
                load_relaxed(*point, old(view)@, final(view)@, result, observation@.timestamp, observation@.message_view)
            } else {
                load_acquire(*point, old(view)@, final(view)@, result, observation@.timestamp, observation@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::chunk) fn load(&self, order: Ordering) -> usize {
        let (value, _observation) = verus_exec_expr! {
            self.atomic.load(order, Tracked(view), Tracked(point))
        };
        proof_with! { |= _observation }
        value
    }

    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the wraparound fixture seeds native cursor positions"
    )]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(point): Tracked<&mut AtomicPointsTo<usize>>
            -> publication: Ghost<StoreData>
        requires self.loc() == old(point).loc(), order == Ordering::Relaxed || order == Ordering::Release,
        ensures
            publication@.order == order,
            if order == Ordering::Release {
                store_release(*old(point), *final(point), old(view)@, final(view)@, value,
                    publication@.timestamp, publication@.message_view)
            } else {
                store_relaxed(*old(point), *final(point), old(view)@, final(view)@, value,
                    publication@.timestamp, publication@.message_view)
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::chunk) fn store(&self, value: usize, order: Ordering) {
        let _publication = verus_exec_expr! {
            self.atomic.store(value, order, Tracked(view), Tracked(point))
        };
        proof_with! { |= _publication }
        ()
    }
}

#[verus_verify]
impl<T> Cell<T> {
    #[verus_spec(result =>
        with -> initial: (Tracked<AtomicPointsTo<*mut T>>, Tracked<ViewSeen>, Ghost<nat>)
        ensures
            result.loc() == initial.0@.loc(),
            initial.0@.hist().is_singleton(initial.2@, (ptr::null_mut::<T>(), initial.1@@)),
            initial.0@.get_timestamp(initial.1@@) == Some(initial.2@),
    )]
    pub(in crate::queues::chunk) fn new() -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakPtr::new(ptr::null_mut());
        proof_with! { |= (_point, _view, _stamp) }
        Self { atomic }
    }

    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the proof carries the staged box lease")]
    #[verus_spec(
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(lease): Tracked<BoxLease<T>>, Tracked(ready): Tracked<ViewSeen>, Ghost(index): Ghost<usize>
            -> staged: Ghost<CellLease<T>>
        requires
            raw == lease.pointer(), raw.addr() != 0,
            (invariant.constant().accepts)(lease.value()),
            (invariant.constant().covers_payload(lease.value(), old(view)@)),
            ready@ == lease.initialized_at(),
            index < invariant.constant().cells.len(),
            index == invariant.constant().index(old(owner)@.position),
            self.loc() == invariant.constant().cells[index as int],
            old(owner).id() == invariant.constant().tail_owner,
            !old(owner)@.pending,
            old(owner)@.position - old(owner)@.peer_position < invariant.constant().max,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(),
            final(owner)@.position == old(owner)@.position,
            final(owner)@.peer_position == old(owner)@.peer_position,
            final(owner)@.pending,
            staged@.loc() == self.loc(),
            staged@.lease == lease,
            staged@.lease.pointer() == raw,
            final(owner)@.view == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn stage(&self, raw: *mut T) {
        proof_decl! { let ghost staged; }
        verus_exec_expr! {{
            open_atomic_invariant!(invariant.inner() => state => {
                let ghost key = invariant.constant();
                let tracked mut window = Window::unpack(state, key);
                let ghost prior = window;
                let tracked sealed;
                let ghost original = lease;
                let ghost entered = view@;
                proof {
                    window.returner.agree(owner);
                    window.allocated_cell(key, index);
                    let tracked (packed, seen) = ViewAt::new_incl(lease, view.join(ready));
                    sealed = packed;
                    *view = seen;
                }
                let tracked cell = window.cells.tracked_borrow_mut(index);
                let ghost previous = cell.0;
                let ghost before = view@;
                let ghost tip = cell.1@.0;
                proof {
                    assert(prior.returner@.view.contains(cell.1@.1));
                    assert(view@.contains(prior.returner@.view));
                    assert(cell.0.loc() == self.loc());
                    cell.0.get_timestamp_monotonic(view@, cell.1@.1);
                }
                let Ghost(write) = self.atomic.store(raw, Ordering::Relaxed, Tracked(view), Tracked(&mut cell.0));
                proof {
                    assert(write.order == Ordering::Relaxed);
                    assert(store_timestamp_in_view(previous, cell.0, before, view@, write.message_view, write.timestamp));
                    assert(store_insert_history(previous, cell.0, raw, write.timestamp, write.message_view));
                    assert(tip < write.timestamp);
                    assert(cell.0.hist().is_max_timestamp(write.timestamp)) by {
                        assert forall |at: nat| #[trigger] cell.0.hist().contains_timestamp(at)
                            implies at <= write.timestamp by {
                            if at != write.timestamp {
                                assert(previous.hist().contains_timestamp(at));
                            }
                        };
                    };
                    cell.1 = Ghost((write.timestamp, view@));
                    let ghost metadata = (self.loc(), write.timestamp, view@);
                    key.keep_payload_view(original.value(), entered, view@);
                    staged = CellLease { lease: original, write: Ghost(metadata) };
                    window.stage(prior, key, owner, index, view@, (sealed, Ghost(metadata)));
                    state = window.pack(key);
                }
            });
        }};
        proof_with! { |= Ghost(staged) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(invariant): Tracked<&RingInvariant<T>>,
            Tracked(owner): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(index): Ghost<usize> -> removed: (Tracked<BoxLease<T>>, Ghost<CellLease<T>>)
        requires
            index < invariant.constant().cells.len(),
            index == invariant.constant().index(old(owner)@.position),
            self.loc() == invariant.constant().cells[index as int],
            old(owner).id() == invariant.constant().head_owner,
            !old(owner)@.pending,
            old(owner)@.position < old(owner)@.peer_position,
            old(view)@.contains(old(owner)@.view),
        ensures
            final(owner).id() == old(owner).id(),
            final(owner)@.position == old(owner)@.position,
            final(owner)@.peer_position == old(owner)@.peer_position,
            final(owner)@.pending,
            final(owner)@.view == final(view)@,
            final(view)@.contains(old(view)@),
            removed.0@ == removed.1@.lease,
            (invariant.constant().accepts)(removed.0@.value()),
            (invariant.constant().covers_payload(removed.0@.value(), removed.1@.stored_at())),
            final(view)@.contains(removed.1@.stored_at()),
            removed.1@.loc() == self.loc(),
            result == removed.0@.pointer(), result.addr() != 0,
            final(view)@.contains(removed.0@.initialized_at()),
        opens_invariants [invariant.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn read(&self) -> *mut T {
        proof_decl! { let tracked owned; let ghost receipt; }
        let result = verus_exec_expr! {{
            let raw;
            open_atomic_invariant!(invariant.inner() => state => {
                let ghost key = invariant.constant();
                let tracked mut window = Window::unpack(state, key);
                let ghost before = view@;
                let ghost head = window.head.tip();
                let ghost sample = window.taker@.peer_sample;
                let ghost staged = window.lease(head);
                let tracked cell = window.cells.tracked_borrow(index);
                proof {
                    window.taker.agree(owner);
                    window.tail.position_at_most_tip(sample);
                    window.live_cell(key, head);
                    window.published_cell(key, head, sample);
                    window.allocated_cell(key, index);
                    assert(index == key.index(head));
                    assert(window.cell(index).owns(staged));
                    assert(cell.0.loc() == self.loc());
                    assert(window.tail.message(sample).contains(staged.stored_at()));
                    assert(before.contains(staged.stored_at()));
                    cell.0.get_timestamp_monotonic(before, staged.stored_at());
                }
                let (found, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(&cell.0));
                raw = found;
                proof {
                    assert(read.order == Ordering::Relaxed);
                    assert(load_relaxed(cell.0, before, view@, raw, read.timestamp, read.message_view));
                    assert(staged.stamp() <= read.timestamp);
                    assert(read.timestamp == staged.stamp());
                    assert(view@.contains(staged.lease.initialized_at()));
                    let tracked (sealed, _) = window.take(key, owner, view@);
                    assert(staged.stored_at().contains(sealed.thread_view()));
                    assert(view@.contains(staged.stored_at()));
                    owned = sealed.into_inner(*view);
                    receipt = staged;
                    state = window.pack(key);
                }
            });
            raw
        }};
        proof_with! { |= (Tracked(owned), Ghost(receipt)) }
        result
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&AtomicPointsTo<*mut T>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(sealed): Tracked<ViewAt<BoxLease<T>>>,
            Ghost(stamp): Ghost<nat> -> held: Tracked<BoxLease<T>>
        requires
            self.loc() == point.loc(),
            point.hist().is_max_timestamp(stamp),
            point.hist().value(stamp) == sealed.value().pointer(),
            point.get_timestamp(old(view)@) matches Some(seen) && stamp <= seen,
            old(view)@.contains(sealed.thread_view()),
            old(view)@.contains(sealed.value().initialized_at()),
            sealed.value().pointer().addr() != 0,
        ensures
            final(view)@.contains(old(view)@),
            result == held@.pointer(), result.addr() != 0,
            held@ == sealed.value(),
            final(view)@.contains(held@.initialized_at()),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::chunk) fn read_detached(&self) -> *mut T {
        proof_decl! { let tracked owned; }
        let raw = verus_exec_expr! {{
            let (value, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point));
            proof {
                assert(read.order == Ordering::Relaxed);
                assert(read.timestamp == stamp);
                owned = sealed.into_inner(*view);
            }
            value
        }};
        proof_with! { |= Tracked(owned) }
        raw
    }

    /// The raw pointer must own the original boxed chunk and be visible on this thread.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(lease): Tracked<BoxLease<T>>, Tracked(view): Tracked<ViewSeen>
        requires raw == lease.pointer(), raw.addr() != 0, view@.contains(lease.initialized_at()),
        ensures *result == lease.value(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn recover(raw: *mut T) -> Box<T> {
        // SAFETY: the caller transfers the original pointer with exclusive custody.
        verus_exec_expr! { unsafe { box_lease::into_box(raw, Tracked(lease), Tracked(view)) } }
    }
}
