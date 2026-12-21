// verus: proven
//! Physical successor publication and observation.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

#[cfg(verus_keep_ghost)]
use super::word::END;

verus! {

broadcast use group_view_history;

type Key = (CellId, u32);
type Inv = ObjectiveInvariant<Key, AtomicPointsTo<u32>, LinkPred>;

pub(super) open spec fn valid_successor(slot: u32, capacity: u32) -> bool {
    slot == END || slot < capacity
}

struct LinkPred;

impl InvariantPredicate<Key, AtomicPointsTo<u32>> for LinkPred {
    closed spec fn inv(key: Key, point: AtomicPointsTo<u32>) -> bool {
        &&& point.loc() == key.0
        &&& forall|at: nat| #[trigger] point.hist().contains_timestamp(at) ==>
            valid_successor(point.hist().value(at), key.1)
    }
}

pub(super) struct NextLink {
    atomic: PAtomicWeakU32,
    #[allow(dead_code, reason = "successor ownership is used only in proofs")]
    invariant: Tracked<Inv>,
}

impl NextLink {
    pub(super) closed spec fn wf(&self) -> bool {
        self.invariant@.constant().0 == self.loc()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().1
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }
}

} // verus!

#[verus_verify]
impl NextLink {
    #[inline]
    #[verus_spec(link =>
        with Ghost(capacity): Ghost<u32>, Ghost(ns): Ghost<int>
        requires valid_successor(next, capacity),
        ensures link.wf(), link.capacity() == capacity, link.namespace() == ns,
    )]
    pub(super) fn new(next: u32) -> Self {
        verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(time)) = PAtomicWeakU32::new(next);
            proof {
                assert forall|at: nat| #[trigger] point.hist().contains_timestamp(at) implies
                    valid_successor(point.hist().value(at), capacity) by {
                    assert(at == time);
                    assert(point.hist().get(at) == Some((next, view@)));
                }
            }
            let tracked invariant = Inv::new((atomic.loc(), capacity), point, ns);
            Self { atomic, invariant: Tracked(invariant) }
        }}
    }

    #[inline]
    #[verus_spec(next =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> event: Ghost<(AtomicPointsTo<u32>, LoadData)>
        requires self.wf(),
        ensures
            valid_successor(next, self.capacity()),
            event@.0.loc() == self.loc(),
            load_relaxed(event@.0, old(vs)@, final(vs)@, next, event@.1.timestamp, event@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u32 {
        proof_decl! {
            let ghost point;
            let ghost load;
        }
        let next = verus_exec_expr! {{
            let next;
            open_atomic_invariant!(self.invariant.borrow().inner() => held => {
                let (value, Ghost(event)) = self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(&held));
                next = value;
                proof {
                    point = held;
                    load = event;
                    assert(held.hist().contains_timestamp(event.timestamp));
                }
            });
            next
        }};
        proof_with! { |= Ghost((point, load)) }
        next
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the store receipt to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> event: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, StoreData)>
        requires self.wf(), valid_successor(next, self.capacity()),
        ensures
            event@.0.loc() == self.loc(),
            event@.1.loc() == self.loc(),
            store_relaxed(event@.0, event@.1, old(vs)@, final(vs)@,
                next, event@.2.timestamp, event@.2.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn store(&self, next: u32) {
        proof_decl! {
            let ghost before;
            let ghost after;
            let ghost store;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(self.invariant.borrow().inner() => held => {
                let ghost old_point = held;
                let Ghost(event) = self.atomic.store(next, Ordering::Relaxed, Tracked(vs), Tracked(&mut held));
                proof {
                    before = old_point;
                    after = held;
                    store = event;
                    assert forall|at: nat| #[trigger] held.hist().contains_timestamp(at) implies
                        valid_successor(held.hist().value(at), self.capacity()) by {
                        if at != event.timestamp {
                            assert(old_point.hist().contains_timestamp(at));
                            assert(held.hist().get(at) == old_point.hist().get(at));
                        }
                    }
                }
            });
        }}
        proof_with! { |= Ghost((before, after, store)) }
        ()
    }
}
