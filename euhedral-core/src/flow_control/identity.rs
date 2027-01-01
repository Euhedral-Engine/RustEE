// verus: proven
//! Checked allocation of identities that may outlive the object that issued them.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[allow(dead_code, reason = "erased identity resource algebra")]
struct IdentitySet(Option<ISet<u64>>);

impl ResourceAlgebra for IdentitySet {
    closed spec fn valid(self) -> bool {
        self.0.is_some()
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        match (a.0, b.0) {
            (Some(left), Some(right)) if left.disjoint(right) => Self(Some(left.union(right))),
            _ => Self(None),
        }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
        if let (Some(x), Some(y), Some(z)) = (a.0, b.0, c.0) {
            assert(x.disjoint(y.union(z)) <==> x.disjoint(y) && x.disjoint(z));
            assert(x.union(y).disjoint(z) <==> x.disjoint(z) && y.disjoint(z));
            assert(x.union(y.union(z)) =~= x.union(y).union(z));
        }
    }

    proof fn commutative(a: Self, b: Self) {
        if let (Some(x), Some(y)) = (a.0, b.0) {
            assert(x.union(y) =~= y.union(x));
        }
    }

    proof fn valid_op(a: Self, b: Self) {}
}

#[allow(dead_code, reason = "erased identity allocation receipt")]
pub(super) tracked struct AllocationReceipt {
    issued: Resource<IdentitySet>,
    identity: u64,
}

impl View for AllocationReceipt {
    type V = u64;

    closed spec fn view(&self) -> u64 { self.identity }
}

impl AllocationReceipt {
    pub(super) closed spec fn id(&self) -> Loc { self.issued.loc() }

    #[verifier::type_invariant]
    closed spec fn singleton(&self) -> bool {
        self.issued.value() == IdentitySet(Some(ISet::empty().insert(self.identity)))
    }

    pub(super) proof fn disjoint(tracked &mut self, tracked other: &Self)
        requires old(self).id() == other.id(),
        ensures *final(self) == *old(self), final(self)@ != other@,
    {
        use_type_invariant(&*self);
        use_type_invariant(other);
        self.issued.validate_2(&other.issued);
        if self.identity == other.identity {
            let ids = ISet::empty().insert(self.identity);
            assert(ids.contains(self.identity));
            assert(!ids.disjoint(ids));
        }
    }
}

type AllocatorKey = (CellId, nat, Loc);
type Shared = (AtomicPointsTo<u64>, (Ghost<nat>, Resource<IdentitySet>));

struct IdentityHistory;

spec fn unissued(next: u64) -> ISet<u64> {
    ISet::new(|id: u64| next <= id < u64::MAX)
}

impl InvariantPredicate<AllocatorKey, Shared> for IdentityHistory {
    closed spec fn inv(key: AllocatorKey, state: Shared) -> bool {
        &&& state.0.loc() == key.0
        &&& state.0.hist().is_max_timestamp(state.1.0@)
        &&& state.1.1.loc() == key.2
        &&& state.1.1.value() == IdentitySet(Some(unissued(state.0.hist().value(state.1.0@))))
        &&& forall|t: nat| #[trigger] state.0.hist().contains_timestamp(t)
            <==> key.1 <= t <= state.1.0@
        &&& forall|t: nat| (#[trigger] state.0.hist().get_value(t)).is_some()
            ==> state.0.hist().get_value(t).unwrap() as int == t as int - key.1 as int + 1
    }
}

pub(super) struct IdentityAllocator {
    next: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased identity history")]
    history: Tracked<ObjectiveInvariant<AllocatorKey, Shared, IdentityHistory>>,
}

impl IdentityAllocator {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.next.loc() == self.history@.constant().0
    }

    pub(super) const fn new() -> Self {
        let (next, Tracked(points), _, Ghost(start)) = PAtomicWeakU64::new(1);
        let tracked available = Resource::alloc(IdentitySet(Some(unissued(1))));
        let tracked history = ObjectiveInvariant::new(
            (next.loc(), start, available.loc()), (points, (Ghost(start), available)), 0,
        );
        Self { next, history: Tracked(history) }
    }

    pub(super) closed spec fn receipt_domain(&self) -> Loc {
        self.history@.constant().2
    }

    pub(super) fn try_allocate(&self) -> (identity: Option<u64>)
        ensures identity.is_some() ==> 0 < identity.unwrap() < u64::MAX,
    {
        self.try_allocate_with_receipt().0
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn try_allocate_with_receipt(&self)
        -> (outcome: (Option<u64>, Tracked<Option<AllocationReceipt>>))
        ensures
            outcome.0.is_some() == outcome.1@.is_some(),
            outcome.0.is_some() ==> {
                &&& 0 < outcome.0.unwrap() < u64::MAX
                &&& outcome.1@.unwrap()@ == outcome.0.unwrap()
                &&& outcome.1@.unwrap().id() == self.receipt_domain()
            },

    {
        let tracked mut view = ViewSeen::new();
        proof { use_type_invariant(self); }
        let mut current;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let (value, Ghost(sample)) =
                self.next.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            assert(state.0.hist().get_value(sample.timestamp) == Some(value));
            current = value;
        });
        loop
            invariant self.linked(), current > 0,
        {
            let Some(next) = successor(current) else {
                return (None, Tracked(None));
            };
            let result;
            let tracked mut receipt = None;
            open_atomic_invariant!(self.history.borrow().inner() => state => {
                let ghost prior = state.0.hist();
                let ghost tip = state.1.0@;
                let ghost start = self.history@.constant().1;
                let (outcome, Ghost(change)) = self.next.compare_exchange_weak(
                    current, next, Ordering::Relaxed, Ordering::Relaxed,
                    Tracked(&mut view), Tracked(&mut state.0),
                );
                result = outcome;
                proof {
                    if outcome.is_ok() {
                        let source = change.load_timestamp;
                        assert(source == tip) by {
                            if source < tip {
                                assert(prior.contains_timestamp(source + 1));
                            }
                        }
                        assert forall|t: nat| t < source && (#[trigger] prior.get_value(t)).is_some()
                            implies prior.get_value(t).unwrap() < current by {};
                        let updated = state.0.hist();
                        assert forall|t: nat| #[trigger] updated.contains_timestamp(t)
                            <==> start <= t <= source + 1 by {
                            if t != source + 1 {
                                assert(prior.contains_timestamp(t) <==> start <= t <= source);
                            }
                        }
                        assert forall|t: nat| (#[trigger] updated.get_value(t)).is_some()
                            implies updated.get_value(t).unwrap() as int == t as int - start as int + 1 by {
                            if t == source + 1 {
                                assert(prior.get_value(source) == Some(current));
                            } else {
                                assert(prior.get_value(t) == updated.get_value(t));
                            }
                        }
                        assert(prior.get_value(source) == Some(current));
                        let singleton = ISet::empty().insert(current);
                        assert(unissued(next).union(singleton) =~= unissued(current));
                        let tracked (available, issued) = state.1.1.extract().split(
                            IdentitySet(Some(unissued(next))),
                            IdentitySet(Some(singleton)),
                        );
                        state.1.1 = available;
                        receipt = Some(AllocationReceipt { issued, identity: current });
                        state.1.0 = Ghost(source + 1);
                    } else {
                        assert(prior.get_value(change.load_timestamp) == Some(outcome.unwrap_err()));
                    }
                }
            });
            match result {
                Ok(_) => return (Some(current), Tracked(receipt)),
                Err(observed) => current = observed,
            }
        }
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl IdentityAllocator {
    pub(super) fn allocate(&self) -> u64 {
        self.try_allocate()
            .expect("flow control identities exhausted")
    }
}

#[verus_verify]
#[verus_spec(next =>
    ensures
        next.is_none() <==> current == u64::MAX,
        next.is_some() ==> next.unwrap() as int == current as int + 1,
)]
pub(super) fn successor(current: u64) -> Option<u64> {
    current.checked_add(1)
}
