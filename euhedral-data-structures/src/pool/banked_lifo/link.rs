// verus: proven
//! Physical successor publication and observation.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{LinkOwner, LinkWrite, SeenLink};
use super::trusted::{LinkLog, LinkWrites};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

#[cfg(verus_keep_ghost)]
use super::word::END;

verus! {

broadcast use group_view_history;

type Key = (CellId, u32, InstanceId);
type Content = (AtomicPointsTo<u32>, LinkWrites);
type Inv = ObjectiveInvariant<Key, Content, LinkPred>;

spec fn written_values(point: AtomicPointsTo<u32>, writes: Map<nat, u32>) -> bool {
    &&& writes.dom() == point.hist().dom()
    &&& forall|at: nat| #[trigger] writes.dom().contains(at) ==> writes[at] == point.hist().value(at)
}

pub(super) open spec fn valid_successor(slot: u32, capacity: u32) -> bool {
    slot == END || slot < capacity
}

struct LinkPred;

impl InvariantPredicate<Key, Content> for LinkPred {
    closed spec fn inv(key: Key, contents: Content) -> bool {
        let (point, writes) = contents;
        &&& point.loc() == key.0
        &&& writes.instance_id() == key.2
        &&& written_values(point, writes.value())
        &&& forall|at: nat| #[trigger] point.hist().contains_timestamp(at) ==>
            valid_successor(point.hist().value(at), key.1)
    }
}

pub(super) struct NextLink {
    atomic: PAtomicWeakU32,
    #[allow(dead_code, reason = "successor ownership is used only in proofs")]
    invariant: Tracked<Inv>,
    #[allow(dead_code, reason = "only proofs use the physical link's history authority")]
    log: Tracked<LinkLog>,
}

impl NextLink {
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.loc()
        &&& self.invariant@.constant().2 == self.log@.id()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) closed spec fn history_id(&self) -> InstanceId {
        self.log@.id()
    }

    pub(super) open spec fn current_write_seen(&self, owner: LinkOwner, view: ThreadView) -> bool {
        &&& owner.write.instance_id() == self.history_id()
        &&& owner.point.loc() == self.loc()
        &&& owner.point.get_timestamp(view).is_some()
        &&& owner.write.value().at <= owner.point.get_timestamp(view).unwrap()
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
            -> initialized: Tracked<(LinkOwner, ViewSeen)>
        requires valid_successor(next, capacity),
        ensures
            link.wf(), link.capacity() == capacity, link.namespace() == ns,
            link.current_write_seen(initialized@.0, initialized@.1@),
            initialized@.0.write.value().successor == next,
    )]
    pub(super) fn new(next: u32) -> Self {
        proof_decl! { let tracked initialized; }
        let link = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(time)) = PAtomicWeakU32::new(next);
            proof {
                assert forall|at: nat| #[trigger] point.hist().contains_timestamp(at) implies
                    valid_successor(point.hist().value(at), capacity) by {
                    assert(at == time);
                    assert(point.hist().get(at) == Some((next, view@)));
                }
            }
            let tracked (Tracked(log), Tracked(writes), Tracked(write), _) =
                LinkLog::initialize(LinkWrite { at: time, successor: next });
            proof {
                assert(writes.value().dom() =~= point.hist().dom());
                initialized = (LinkOwner { write, point }, view);
            }
            let tracked invariant = Inv::new((atomic.loc(), capacity, log.id()), (point, writes), ns);
            Self { atomic, invariant: Tracked(invariant), log: Tracked(log) }
        }};
        proof_with! { |= Tracked(initialized) }
        link
    }

    #[inline]
    #[verus_spec(next =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> seen: Tracked<SeenLink>
        requires self.wf(),
        ensures
            valid_successor(next, self.capacity()),
            seen@.point.loc() == self.loc(),
            seen@.receipt.instance_id() == self.history_id(),
            seen@.receipt.element().1 == next,
            seen@.witnessed(),
            load_relaxed(seen@.point, old(vs)@, final(vs)@, next, seen@.load.timestamp, seen@.load.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u32 {
        proof_decl! { let tracked seen; }
        let next = verus_exec_expr! {{
            let next;
            open_atomic_invariant!(self.invariant.borrow().inner() => held => {
                let tracked (point, mut writes) = held;
                let (value, Ghost(event)) = self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(&point));
                next = value;
                proof {
                    assert(point.hist().contains_timestamp(event.timestamp));
                    let tracked receipt = self.log.borrow().observe(event.timestamp, value, &writes);
                    seen = SeenLink { receipt, point, load: event };
                    held = (point, writes);
                }
            });
            next
        }};
        proof_with! { |= Tracked(seen) }
        next
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the store receipt to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<&mut LinkOwner>
            -> event: Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, StoreData)>
        requires self.wf(), valid_successor(next, self.capacity()), self.current_write_seen(*old(owner), old(vs)@),
        ensures
            self.current_write_seen(*final(owner), final(vs)@),
            final(owner).write.value().successor == next,
            final(owner).write.value().at == event@.2.timestamp,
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
                let tracked (mut point, mut writes) = held;
                let ghost old_point = point;
                let ghost views = vs@;
                let Ghost(event) = self.atomic.store(next, Ordering::Relaxed, Tracked(vs), Tracked(&mut point));
                proof {
                    before = old_point;
                    after = point;
                    store = event;
                    old_point.get_timestamp_loc(owner.point, views);
                    self.log.borrow().write(LinkWrite { at: event.timestamp, successor: next }, &mut writes, &mut owner.write);
                    owner.point = point;
                    assert(writes.value().dom() =~= point.hist().dom());
                    assert forall|at: nat| #[trigger] point.hist().contains_timestamp(at) implies
                        valid_successor(point.hist().value(at), self.capacity())
                        && writes.value()[at] == point.hist().value(at) by {
                        if at != event.timestamp {
                            assert(old_point.hist().contains_timestamp(at));
                            assert(point.hist().get(at) == old_point.hist().get(at));
                        }
                    }
                    held = (point, writes);
                }
            });
        }}
        proof_with! { |= Ghost((before, after, store)) }
        ()
    }
}
