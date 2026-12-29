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
use super::trusted::link_model::{ChainWalk, LinkOwner, LinkWrite, SeenLink};
use super::trusted::{LinkLog, LinkWrites};
use super::word::END;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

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

pub(super) open spec fn initial_successor(index: nat, capacity: u32, full: bool) -> u32 {
    if full && index + 1 < capacity { (index + 1) as u32 } else { END }
}

pub(super) open spec fn initial_links(
    links: Seq<NextLink>, owners: Map<nat, LinkOwner>, view: ThreadView, capacity: u32, full: bool, ns: int,
) -> bool {
    &&& links.len() <= capacity
    &&& forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> idx < links.len()
    &&& forall|idx: nat| idx < links.len() ==> {
        let link = #[trigger] links[idx as int];
        &&& link.wf()
        &&& link.namespace() == ns
        &&& link.capacity() == capacity
        &&& link.current_write_seen(owners[idx], view)
        &&& owners[idx].write.value().successor == initial_successor(idx, capacity, full)
        &&& owners[idx].payload.is_none()
    }
}

pub(super) proof fn keep_initialized_links_in_view(
    links: Seq<NextLink>, owners: Map<nat, LinkOwner>, before: ThreadView, after: ThreadView,
    capacity: u32, full: bool, ns: int,
)
    requires initial_links(links, owners, before, capacity, full, ns), after.contains(before),
    ensures initial_links(links, owners, after, capacity, full, ns),
{
    assert forall|idx: nat| idx < links.len() implies {
        let link = #[trigger] links[idx as int];
        &&& link.wf()
        &&& link.namespace() == ns
        &&& link.capacity() == capacity
        &&& link.current_write_seen(owners[idx], after)
        &&& owners[idx].write.value().successor == initial_successor(idx, capacity, full)
        &&& owners[idx].payload.is_none()
    } by {
        let link = links[idx as int];
        assert(link.current_write_seen(owners[idx], before));
        owners[idx].point.get_timestamp_monotonic(after, before);
    }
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
        &&& owner.valid()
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
    #[allow(
        clippy::question_mark,
        reason = "a reservation error returns the original proof view"
    )]
    #[verus_spec(result =>
        with Tracked(initial): Tracked<ViewSeen>, Ghost(ns): Ghost<int>
            -> assembled: Tracked<(Map<nat, LinkOwner>, ViewSeen)>
        ensures match result {
            Some(links) => links@.len() == capacity
                && initial_links(links@, assembled@.0, assembled@.1@, capacity, full, ns)
                && assembled@.1@.contains(initial@),
            None => assembled@.0.dom().is_empty() && assembled@.1 == initial,
        },
    )]
    pub(super) fn allocate(capacity: u32, full: bool) -> Option<Vec<Self>> {
        let mut links = Vec::new();
        if links.try_reserve_exact(capacity as usize).is_err() {
            proof_decl! { let tracked assembled = (Map::tracked_empty(), initial); }
            return {
                proof_with! { |= Tracked(assembled) }
                None
            };
        }
        let mut index = 0u32;
        proof_decl! {
            let tracked mut owners = Map::tracked_empty();
            let tracked mut view = initial;
            let ghost initial_view = initial@;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                initial_view == initial@,
                view@.contains(initial_view),
                index <= capacity,
                links@.len() == index,
                initial_links(links@, owners, view@, capacity, full, ns),
            decreases capacity - index,
        ))]
        while index < capacity {
            let next = if full && index + 1 < capacity {
                index + 1
            } else {
                END
            };
            proof_decl! {
                let ghost prior_links = links@;
                let ghost prior_owners = owners;
                let ghost prior_view = view@;
                let tracked initialized;
            }
            let link = {
                proof_with! { Tracked(view), Ghost(capacity), Ghost(ns) => Tracked(initialized) }
                Self::new(next)
            };
            links.push(link);
            proof! {
                let tracked (owner, installed) = initialized;
                keep_initialized_links_in_view(prior_links, prior_owners, prior_view, installed@, capacity, full, ns);
                owners.tracked_insert(index as nat, owner);
                view = installed;
                assert forall|idx: nat| #[trigger] owners.dom().contains(idx) <==> idx < links@.len() by {
                    assert(prior_owners.dom().contains(idx) <==> idx < index);
                }
                assert forall|idx: nat| idx < links@.len() implies {
                    let link = #[trigger] links@[idx as int];
                    &&& link.wf()
                    &&& link.namespace() == ns
                    &&& link.capacity() == capacity
                    &&& link.current_write_seen(owners[idx], view@)
                    &&& owners[idx].write.value().successor == initial_successor(idx, capacity, full)
                    &&& owners[idx].payload.is_none()
                } by {
                    if idx < index {
                        assert(links@[idx as int] == prior_links[idx as int]);
                    }
                }
            }
            index += 1;
        }
        proof_decl! { let tracked assembled = (owners, view); }
        proof_with! { |= Tracked(assembled) }
        Some(links)
    }

    #[inline]
    #[verus_spec(link =>
        with Tracked(initial): Tracked<ViewSeen>, Ghost(capacity): Ghost<u32>, Ghost(ns): Ghost<int>
            -> initialized: Tracked<(LinkOwner, ViewSeen)>
        requires valid_successor(next, capacity),
        ensures
            link.wf(), link.capacity() == capacity, link.namespace() == ns,
            link.current_write_seen(initialized@.0, initialized@.1@),
            initialized@.0.write.value().successor == next,
            initialized@.0.payload.is_none(),
            initialized@.1@.contains(initial@),
    )]
    pub(super) fn new(next: u32) -> Self {
        proof_decl! { let tracked initialized; }
        let link = verus_exec_expr! {{
            let (atomic, Tracked(point), Tracked(view), Ghost(time)) = PAtomicWeakU32::new_incl(next, Tracked(initial));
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
                initialized = (LinkOwner { write, log: log.clone(), point, payload: None }, view);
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
            seen@.load.order == Ordering::Relaxed,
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
            final(owner).write.value().at > old(owner).write.value().at,
            final(owner).payload == old(owner).payload,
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

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(ns): Ghost<int>, Ghost(initial): Ghost<ThreadView>
            -> walked: Tracked<ChainWalk>
        requires
            bound <= links@.len() < END, old(vs)@.contains(initial),
            forall|i: int| 0 <= i < links@.len() ==> {
                let link = #[trigger] links@[i];
                link.wf() && link.namespace() == ns
            },
        ensures
            final(vs)@.contains(old(vs)@), walked@.from_links(links@, start, initial),
            walked@.slots.len() == result.0 + 1, walked@.slots.last() == result.1,
            result.0 <= bound, result.0 < bound ==> result.1 >= links@.len(),
            bound == links@.len() ==> walked@.length_result(bound as nat,
                if result.1 == END { Some(result.0) } else { None }),
    )]
    pub(super) fn chain_length(links: &[Self], start: u32, bound: usize) -> (u32, u32) {
        let mut slot = start;
        let mut index = 0;
        proof_decl! {
            let ghost entered = vs@;
            let tracked mut trace = ChainWalk::start(start, links@, initial);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                entered == old(vs)@, entered.contains(initial), vs@.contains(entered),
                index <= bound <= links@.len() < END,
                trace.from_links(links@, start, initial), trace.slots.len() == index + 1,
                trace.slots.last() == slot,
                forall|i: int| 0 <= i < links@.len() ==> {
                    let link = #[trigger] links@[i];
                    link.wf() && link.namespace() == ns
                },
            decreases bound - index,
        ))]
        while index < bound {
            let Some(link) = links.get(slot as usize) else {
                return {
                    proof_with! { |= Tracked(trace) }
                    (index as u32, slot)
                };
            };
            proof_decl! { let tracked seen; let ghost before = vs@; }
            let next = {
                proof_with! { Tracked(&mut *vs) => Tracked(seen) }
                link.load()
            };
            proof! { trace.extend(seen, links@, start, initial, before); }
            slot = next;
            index += 1;
        }
        proof_with! { |= Tracked(trace) }
        (index as u32, slot)
    }
}
