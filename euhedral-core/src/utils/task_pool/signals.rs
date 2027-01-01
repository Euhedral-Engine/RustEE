// verus: proven
//! Worker wakeups and their pre-park rechecks use the same SC event stream.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

struct Location;

impl<T> InvariantPredicate<CellId, AtomicPointsTo<T>> for Location {
    open spec fn inv(key: CellId, point: AtomicPointsTo<T>) -> bool { key == point.loc() }
}

pub struct Flag {
    word: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased flag history")]
    inv: Tracked<ObjectiveInvariant<CellId, AtomicPointsTo<bool>, Location>>,
}

pub type Sample = (Event, AtomicHistory<bool>, nat, bool);
pub type Mark = (Event, AtomicHistory<bool>, nat);
pub type Posted = (Event, AtomicHistory<bool>, UpdateData);
pub type Change = (AtomicPointsTo<bool>, AtomicPointsTo<bool>, UpdateData, ThreadView, ThreadView);

impl Flag {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool { self.inv@.constant() == self.word.loc() }

    pub closed spec fn loc(&self) -> CellId { self.word.loc() }

    pub open spec fn read(&self, r: Sample) -> bool {
        &&& r.0.kind() == (EventKind::Load { location: self.loc(), source: r.2 })
        &&& r.1.get_value(r.2) == Some(r.3)
        &&& r.0.occurred() && r.0.execution() == execution()
    }

    pub open spec fn exchanged(&self, post: Posted, value: bool) -> bool {
        let t = post.2.load_timestamp;
        &&& post.0.occurred() && post.0.execution() == execution()
        &&& post.0.kind() == (EventKind::Write { location: self.loc(), timestamp: t + 1, seq_cst: true })
        &&& post.1.get(t + 1) == Some((value, post.2.store_message_view))
        &&& post.1.get_thread_view(t) == Some(post.2.load_message_view)
        &&& post.2.store_message_view.contains_strict(post.2.load_message_view)
    }

    #[inline]
    pub fn new() -> Self {
        let (word, Tracked(pt), _, _) = PAtomicWeakBool::new(false);
        Flag { word, inv: Tracked(ObjectiveInvariant::new(word.loc(), pt, 0)) }
    }

    #[inline]
    pub fn sample(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((value, read, thread): (bool, Ghost<Sample>, Tracked<IsThread>))
        ensures
            self.read(read@), read@.3 == value, records(*old(order), *final(order), thread@, read@.0),
            final(view)@.contains(old(view)@), final(view)@.contains(read@.1.thread_view(read@.2)),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => pt => {
            let (v, Ghost(load), _event, thread) = self.word.load_sc_event(order, Tracked(view), Tracked(&pt));
            result = (v, Ghost((_event@, pt.hist(), load.timestamp, v)), thread);
        });
        result
    }

    pub open spec fn written(&self, w: Mark, value: bool, sc: bool) -> bool {
        &&& w.0.occurred() && w.0.execution() == execution()
        &&& w.0.kind() == (EventKind::Write { location: self.loc(), timestamp: w.2, seq_cst: sc })
        &&& w.1.get_value(w.2) == Some(value)
    }

    #[inline]
    pub fn mark(&self, value: bool, strength: Ordering, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((event, thread): (Ghost<Mark>, Tracked<IsThread>))
        requires strength == Ordering::Release || strength == Ordering::SeqCst
        ensures
            final(view)@.contains(old(view)@), records(*old(order), *final(order), thread@, event@.0),
            self.written(event@, value, strength == Ordering::SeqCst),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => pt => {
            let (Ghost(store), _event, thread) = self.word.store_event(value, strength, order, Tracked(view), Tracked(&mut pt));
            result = (Ghost((_event@, pt.hist(), store.timestamp)), thread);
        });
        result
    }

    #[inline]
    fn take(&self, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((won, change): (bool, Ghost<Change>))
        ensures final(view)@.contains(old(view)@), self.cas(change@, won),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => pt => {
            let ghost prior = pt;
            let ghost before = view@;
            let (outcome, Ghost(update)) = self.word.compare_exchange(
                true, false, Ordering::AcqRel, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut pt));
            result = (outcome, Ghost((prior, pt, update, before, view@)));
        });
        (result.0.is_ok(), result.1)
    }

    pub open spec fn cas(&self, c: Change, won: bool) -> bool {
        &&& c.0.loc() == self.loc()
        &&& c.2.weak == Some(false)
        &&& if won {
            update_success(c.0, c.1, c.3, c.4, true, false, Ordering::AcqRel, c.2)
        } else {
            update_fail(c.0, c.1, c.3, c.4, false, Ordering::Relaxed, c.2)
        }
    }
}

} // verus!

#[verus_verify]
impl Flag {
    #[inline]
    #[verus_spec(value =>
        with Tracked(view): Tracked<&mut ViewSeen> -> read: Ghost<Sample>
        requires _strength == Ordering::SeqCst,
        ensures self.read(read@), read@.3 == value, final(view)@.contains(old(view)@),
    )]
    pub fn load(&self, _strength: Ordering) -> bool {
        let (value, _read, _) =
            verus_exec_expr! { self.sample(&mut LocalOrder::begin(), Tracked(view)) };
        proof_with! { |= _read }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires _strength == Ordering::SeqCst,
        ensures self.exchanged(result.1@, value),
            result.1@.2.store_message_view.contains(old(view)@),
            final(view)@.contains(old(view)@), result.0.last() == Some(result.1@.0),
            result.1@.0.thread() == result.2@@,
    )]
    pub fn swap(
        &self,
        value: bool,
        _strength: Ordering,
    ) -> (LocalOrder, Ghost<Posted>, Tracked<IsThread>) {
        verus_exec_expr! {{
            proof { use_type_invariant(self); }
            let mut order = LocalOrder::begin();
            let result;
            open_atomic_invariant!(self.inv.borrow().inner() => pt => {
                let (_, Ghost(update), _event, thread) = self.word.swap_sc_event(value, &mut order, Tracked(view), Tracked(&mut pt));
                result = (Ghost((_event@, pt.hist(), update)), thread);
            });
            (order, result.0, result.1)
        }}
    }
}

verus! {

pub struct WorkerSlot<H> {
    pub thread: H,
    pub parked: Flag,
}

impl<H> WorkerSlot<H> {
    pub fn new(thread: H) -> (slot: Self)
        ensures slot.thread == thread,
    {
        WorkerSlot { thread, parked: Flag::new() }
    }
}

pub struct Cursor {
    word: PAtomicWeakUsize,
    #[allow(dead_code, reason = "erased cursor history")]
    inv: Tracked<ObjectiveInvariant<CellId, AtomicPointsTo<usize>, Location>>,
}

pub type Probe = (Sample, Option<Change>);
#[allow(dead_code, reason = "erased record of a rotating scan")]
pub ghost struct Rotation {
    pub prior: AtomicPointsTo<usize>,
    pub next: AtomicPointsTo<usize>,
    pub before: ThreadView,
    pub after: ThreadView,
    pub previous: usize,
    pub update: UpdateData,
}

pub type Scan = (Rotation, usize, Seq<Probe>, bool);
pub type Prior = (Ghost<Event>, IsThread);
pub type Wake = (Event, Result<Scan, Seq<Mark>>);

pub open spec fn ordered(prior: Option<Prior>, order: LocalOrder) -> bool {
    prior matches Some((e, t)) ==> order.last() == Some(e@) && e@.thread() == t@
}

#[verifier::prophetic]
pub open spec fn awakened<H, F: Fn(&H)>(slots: &[WorkerSlot<H>], notify: F, w: Wake, cursor: Option<&Cursor>) -> bool {
    &&& w.0.occurred() && w.0.execution() == execution() && w.0.kind() == EventKind::Fence
    &&& w.1.is_ok() == cursor.is_some()
    &&& match w.1 {
        Err(marks) => {
            &&& marks.len() == slots.len()
            &&& forall|i: int| 0 <= i < slots.len() ==> {
                &&& slots[i].parked.written(#[trigger] marks[i], false, false)
                &&& call_ensures(notify, (&slots[i].thread,), ())
            }
        },
        Ok((rotation, start, probes, won)) => {
            &&& cursor.unwrap().advanced(rotation)
            &&& 0 < slots.len() && start == rotation.previous % slots.len()
            &&& start < slots.len()
            &&& 0 < probes.len() <= slots.len()
            &&& !won ==> probes.len() == slots.len()
            &&& forall|i: int| 0 <= i < probes.len() ==> {
                let slot = slots[(start + i) % slots.len() as int];
                let p = #[trigger] probes[i];
                &&& slot.parked.read(p.0) && sequenced_before(w.0, p.0.0)
                &&& p.0.3 == p.1.is_some()
                &&& p.1 matches Some(c) ==> slot.parked.cas(c, won && i + 1 == probes.len())
                &&& won && i + 1 == probes.len() ==> p.0.3 && call_ensures(notify, (&slot.thread,), ())
            }
        },
    }
}

#[verifier::prophetic]
pub open spec fn callable<H, F: Fn(&H)>(slots: &[WorkerSlot<H>], notify: F) -> bool {
    forall|i: int| #![trigger slots[i]] 0 <= i < slots.len() ==> call_requires(notify, (&slots[i].thread,))
}

impl Cursor {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool { self.inv@.constant() == self.word.loc() }

    #[inline]
    pub fn new() -> Self {
        let (word, Tracked(pt), _, _) = PAtomicWeakUsize::new(0);
        Cursor { word, inv: Tracked(ObjectiveInvariant::new(word.loc(), pt, 0)) }
    }

    pub closed spec fn loc(&self) -> CellId { self.word.loc() }

    pub open spec fn advanced(&self, rotation: Rotation) -> bool {
        let value = rotation.previous;
        let next = if value == usize::MAX { 0usize } else { (value + 1) as usize };
        &&& rotation.prior.loc() == self.loc()
        &&& rotation.update.success_order == Ordering::Relaxed
        &&& rotation.update.failure_order.is_none() && rotation.update.weak.is_none()
        &&& update_success(rotation.prior, rotation.next, rotation.before, rotation.after,
            value, next, Ordering::Relaxed, rotation.update)
    }

    #[inline]
    fn advance(&self, Tracked(view): Tracked<&mut ViewSeen>) -> ((value, receipt): (usize, Ghost<Rotation>))
        ensures final(view)@.contains(old(view)@), self.advanced(receipt@),
            receipt@.previous == value, receipt@.before == old(view)@, receipt@.after == final(view)@
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => pt => {
            let ghost prior = pt;
            let ghost before = view@;
            let (previous, Ghost(update)) = self.word.fetch_add_wrapping(
                1, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut pt));
            result = (previous, Ghost(Rotation { prior, next: pt, before, after: view@, previous, update }));
        });
        result
    }

    pub fn wake_one<H, F: Fn(&H)>(&self, slots: &[WorkerSlot<H>], notify: F, order: &mut LocalOrder,
        Tracked(prior): Tracked<Option<Prior>>, Tracked(view): Tracked<&mut ViewSeen>) -> (wake: Ghost<Wake>)
        requires 0 < slots.len() <= usize::MAX / 2, callable(slots, notify), ordered(prior, *old(order))
        ensures awakened(slots, notify, wake@, Some(self)), final(view)@.contains(old(view)@),
            prior matches Some((e, _)) ==> sequenced_before(e@, wake@.0),
    {
        let (Ghost(fence), Tracked(thread)) = fence_sc(order, Tracked(&mut *view));
        proof { if prior.is_some() { prior.tracked_unwrap().1.agrees(thread); } }
        let len = slots.len();
        let (previous, Ghost(rotation)) = self.advance(Tracked(&mut *view));
        let start = previous % len;
        let mut offset = 0;
        let ghost mut probes = Seq::<Probe>::empty();
        while offset < len
            invariant
                len == slots.len(), 0 < len <= usize::MAX / 2, start < len, offset <= len,
                self.advanced(rotation), start == rotation.previous % len,
                callable(slots, notify), view@.contains(old(view)@),
                prior matches Some((e, _)) ==> sequenced_before(e@, fence),
                fence.occurred(), fence.execution() == execution(), fence.kind() == EventKind::Fence,
                fence.thread() == thread@, order.last().is_some(),
                offset > 0 ==> sequenced_before(fence, order.last().unwrap()),
                offset == 0 ==> order.last() == Some(fence),
                order.last().unwrap().thread() == thread@,
                probes.len() == offset,
                forall|i: int| 0 <= i < offset ==> {
                    let slot = slots[(start + i) % len as int];
                    let p = #[trigger] probes[i];
                    &&& slot.parked.read(p.0) && sequenced_before(fence, p.0.0)
                    &&& p.0.3 == p.1.is_some()
                    &&& p.1 matches Some(c) ==> slot.parked.cas(c, false)
                },
            decreases len - offset,
        {
            let slot = &slots[(start + offset) % len];
            let ghost previous = order.last().unwrap();
            let (parked, Ghost(sample), Tracked(reader)) = slot.parked.sample(order, Tracked(&mut *view));
            proof {
                thread.agrees(reader);
                if offset > 0 { sequenced_before_transitive(fence, previous, sample.0); }
            }
            if parked {
                let (won, Ghost(change)) = slot.parked.take(Tracked(&mut *view));
                proof { probes = probes.push((sample, Some(change))); }
                if won {
                    notify(&slot.thread);
                    return Ghost((fence, Ok((rotation, start, probes, true))));
                }
            } else {
                proof { probes = probes.push((sample, None)); }
            }
            offset += 1;
        }
        Ghost((fence, Ok((rotation, start, probes, false))))
    }
}

pub fn wake_all<H, F: Fn(&H)>(slots: &[WorkerSlot<H>], notify: F, order: &mut LocalOrder,
    Tracked(prior): Tracked<Option<Prior>>, Tracked(view): Tracked<&mut ViewSeen>) -> (wake: Ghost<Wake>)
    requires callable(slots, notify), ordered(prior, *old(order))
    ensures awakened(slots, notify, wake@, None), final(view)@.contains(old(view)@),
        prior matches Some((e, _)) ==> sequenced_before(e@, wake@.0),
{
    let (Ghost(fence), Tracked(thread)) = fence_sc(order, Tracked(&mut *view));
    proof { if prior.is_some() { prior.tracked_unwrap().1.agrees(thread); } }
    let ghost mut marks = Seq::<Mark>::empty();
    let mut index = 0;
    while index < slots.len()
        invariant
            prior matches Some((e, _)) ==> sequenced_before(e@, fence),
            fence.occurred(), fence.execution() == execution(), fence.kind() == EventKind::Fence,
            index <= slots.len(), marks.len() == index, callable(slots, notify),
            view@.contains(old(view)@),
            forall|i: int| 0 <= i < index ==> {
                &&& slots[i].parked.written(#[trigger] marks[i], false, false)
                &&& call_ensures(notify, (&slots[i].thread,), ())
            },
        decreases slots.len() - index,
    {
        let slot = &slots[index];
        let (Ghost(mark), _) = slot.parked.mark(false, Ordering::Release, order, Tracked(&mut *view));
        notify(&slot.thread);
        proof { marks = marks.push(mark); }
        index += 1;
    }
    assert(marks.len() == slots.len());
    assert forall|i: int| 0 <= i < slots.len() implies {
        &&& slots[i].parked.written(#[trigger] marks[i], false, false)
        &&& call_ensures(notify, (&slots[i].thread,), ())
    } by {}
    assert(awakened(slots, notify, (fence, Err(marks)), None));
    Ghost((fence, Err(marks)))
}

} // verus!
