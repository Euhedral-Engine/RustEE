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

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Shared = (AtomicPointsTo<u64>, Ghost<nat>);

struct IdentityHistory;

impl InvariantPredicate<(CellId, nat), Shared> for IdentityHistory {
    open spec fn inv(key: (CellId, nat), state: Shared) -> bool {
        &&& state.0.loc() == key.0
        &&& state.0.hist().is_max_timestamp(state.1@)
        &&& forall|t: nat| #[trigger] state.0.hist().contains_timestamp(t)
            <==> key.1 <= t <= state.1@
        &&& forall|t: nat| (#[trigger] state.0.hist().get_value(t)).is_some()
            ==> state.0.hist().get_value(t).unwrap() as int == t as int - key.1 as int + 1
    }
}

pub(super) struct IdentityAllocator {
    next: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased identity history")]
    history: Tracked<ObjectiveInvariant<(CellId, nat), Shared, IdentityHistory>>,
}

impl IdentityAllocator {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.next.loc() == self.history@.constant().0
    }

    pub(super) const fn new() -> Self {
        let (next, Tracked(points), _, Ghost(start)) = PAtomicWeakU64::new(1);
        let tracked history =
            ObjectiveInvariant::new((next.loc(), start), (points, Ghost(start)), 0);
        Self { next, history: Tracked(history) }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn try_allocate(&self) -> (identity: Option<u64>)
        ensures identity.is_some() ==> 0 < identity.unwrap() < u64::MAX,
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
                return None;
            };
            let result;
            open_atomic_invariant!(self.history.borrow().inner() => state => {
                let ghost prior = state.0.hist();
                let ghost tip = state.1@;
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
                        state.1 = Ghost(source + 1);
                    } else {
                        assert(prior.get_value(change.load_timestamp) == Some(outcome.unwrap_err()));
                    }
                }
            });
            match result {
                Ok(_) => return Some(current),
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
