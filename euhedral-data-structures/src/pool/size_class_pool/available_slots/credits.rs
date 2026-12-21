// verus: proven
//! Occupancy credits sampled and transferred through one weak-memory atomic.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use trusted::u32_wrapping_add;
use trusted::{Availability, ViewSeen};

#[cfg(verus_keep_ghost)]
pub(super) use trusted::axiom_u64_trailing_zeros;

#[cfg(verus_keep_ghost)]
mod model;
mod trusted;

verus! {

broadcast use group_view_history;

type Contents = (AtomicPointsTo<u32>, Availability::available);
type Key = (CellId, InstanceId, nat);
type CountInvariant = ObjectiveInvariant<Key, Contents, CountPred>;

/// The shared credit count and the machine that accounts for each granted credit.
pub(super) struct Credits {
    count: PAtomicWeakU32,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<Availability::Instance>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    invariant: Tracked<CountInvariant>,
}

struct CountPred;

impl InvariantPredicate<Key, Contents> for CountPred {
    open spec fn inv(key: Key, content: Contents) -> bool {
        &&& content.0.loc() == key.0
        &&& content.1.instance_id() == key.1
        &&& contiguous(content.0.hist(), key.2, last_of(content.0, key.2))
        &&& content.0.hist().value(last_of(content.0, key.2)) as nat == content.1.value()
    }
}

pub open spec fn contiguous(h: AtomicHistory<u32>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

pub closed spec fn last_of(pt: AtomicPointsTo<u32>, first: nat) -> nat {
    choose|last: nat| contiguous(pt.hist(), first, last)
}

proof fn last_is_unique(pt: AtomicPointsTo<u32>, first: nat, last: nat)
    requires contiguous(pt.hist(), first, last),
    ensures last_of(pt, first) == last,
{
    reveal(last_of);
    let other = last_of(pt, first);
    assert(contiguous(pt.hist(), first, other));
    assert(pt.hist().contains_timestamp(other));
    assert(pt.hist().contains_timestamp(last));
}

proof fn advance(
    old: AtomicPointsTo<u32>,
    new: AtomicPointsTo<u32>,
    first: nat,
    last: nat,
    before: u32,
    after: u32,
    up: UpdateData,
)
    requires
        contiguous(old.hist(), first, last),
        old.hist().contains_timestamp(up.load_timestamp),
        old.hist().value(up.load_timestamp) == before,
        store_insert_history(old, new, after, up.load_timestamp + 1, up.store_message_view),
    ensures
        up.load_timestamp == last,
        old.hist().value(last) == before,
        new.loc() == old.loc(),
        contiguous(new.hist(), first, last + 1),
        new.hist().value(last + 1) == after,
{
    assert(first <= up.load_timestamp <= last);
    if up.load_timestamp < last {
        assert(old.hist().contains_timestamp(up.load_timestamp + 1));
    }
    assert(up.load_timestamp == last);
    assert forall|t: nat| #[trigger] new.hist().contains_timestamp(t)
        <==> first <= t <= last + 1 by {
        if t != last + 1 {
            assert(new.hist().contains_timestamp(t) == old.hist().contains_timestamp(t));
        }
    }
}

impl Credits {
    pub closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.count.loc()
        &&& self.invariant@.constant().1 == self.instance@.id()
        &&& self.instance@.capacity() <= u32::MAX
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub closed spec fn identity(&self) -> InstanceId {
        self.instance@.id()
    }
}

} // verus!

#[verus_verify]
impl Credits {
    #[verus_spec(result =>
        with Ghost(ns): Ghost<int> -> occupied: Tracked<Availability::occupied>
        ensures
            result.wf(),
            result.namespace() == ns,
            occupied@.instance_id() == result.identity(),
            occupied@.value() == Set::<nat>::empty(),
    )]
    pub(super) fn new(capacity: u32) -> Self {
        let (count, _pt, _view, _timestamp) = PAtomicWeakU32::new(capacity);
        proof_decl! {
            let tracked pt = _pt.get();
            let ghost timestamp = _timestamp@;
            let tracked (Tracked(instance), Tracked(available), _, _, Tracked(occupied), _) =
                Availability::Instance::new(capacity as nat);
            let ghost key: Key = (count.loc(), instance.id(), timestamp);
        }
        proof! {
            assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t)
                <==> timestamp <= t <= timestamp by {}
            assert(contiguous(pt.hist(), timestamp, timestamp));
            assert(pt.hist().get(timestamp) == Some((capacity, _view@@)));
            assert(pt.hist().value(timestamp) == capacity);
            assert(available.value() == capacity as nat);
            last_is_unique(pt, timestamp, timestamp);
            assert(CountPred::inv(key, (pt, available)));
        }
        proof_decl! {
            let tracked invariant = CountInvariant::new(key, (pt, available), ns);
        }
        let result = verus_exec_expr! {
            Self {
                count,
                instance: Tracked(instance),
                invariant: Tracked(invariant),
            }
        };
        proof_with! { |= Tracked(occupied) }
        result
    }

    #[verus_spec(granted =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> reservation: Tracked<Option<Availability::reserved>>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            (granted != 0) == reservation@.is_some(),
            reservation@.is_some() ==> reservation@.unwrap().count() == 1
                && reservation@.unwrap().instance_id() == self.identity(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub(super) fn reserve(&self) -> u32 {
        let (value, _reservation) = verus_exec_expr! { self.reserve_with_progress(Tracked(vs)) };
        proof_with! { |= _reservation }
        value
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>,
            Tracked(pending): Tracked<Availability::pending_credit>
        requires
            self.wf(),
            pending.count() == 1,
            pending.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub(super) fn return_credit(&self) {
        open_atomic_invariant!(self.invariant.borrow().inner() => content => {
            let tracked (mut pt, mut credits) = content;
            let ghost latest = last_of(pt, self.invariant@.constant().2);
            let ghost prior = pt;
            proof { self.instance.borrow().credit_has_room(&credits, &pending); }
            let (_before, Ghost(step)) = self.count.fetch_add_wrapping(
                1, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
            );
            proof {
                let after = u32_wrapping_add(_before, 1u32);
                advance(prior, pt, self.invariant@.constant().2, latest, _before, after, step);
                assert(_before as nat == credits.value());
                self.instance.borrow().credit_return(&mut credits, pending);
                assert(after as nat == (_before as nat) + 1);
                last_is_unique(pt, self.invariant@.constant().2, step.load_timestamp + 1);
                content = (pt, credits);
            }
        });
    }
}

verus! {

impl Credits {
    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn reserve_with_progress(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (result: (u32, Tracked<Option<Availability::reserved>>))
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            (result.0 != 0) == result.1@.is_some(),
            result.1@.is_some() ==> result.1@.unwrap().count() == 1
                && result.1@.unwrap().instance_id() == self.identity(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut token: Option<Availability::reserved> = None;
        let ghost initial_view = vs@;
        let mut available;
        open_atomic_invariant!(self.invariant.borrow().inner() => content => {
            let (value, _) = self.count.load(
                Ordering::Relaxed, Tracked(vs), Tracked(&content.0),
            );
            available = value;
        });
        // A failed strong CAS observes a count change. Zero uses a no-op CAS to confirm refusal.
        loop
            invariant_except_break
                self.wf(),
                vs@.contains(initial_view),
                token.is_none(),
            ensures
                vs@.contains(initial_view),
                (available != 0) == token.is_some(),
                token.is_some() ==> token.unwrap().count() == 1
                    && token.unwrap().instance_id() == self.identity(),
        {
            let next = if available == 0 { 0 } else { available - 1 };
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, mut credits) = content;
                let ghost key = self.invariant@.constant();
                let ghost latest = last_of(pt, key.2);
                let ghost prior = pt;
                let (out, Ghost(step)) = self.count.compare_exchange(
                    available, next, Ordering::AcqRel, Ordering::Relaxed,
                    Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    if out.is_ok() {
                        advance(prior, pt, key.2, latest, available, next, step);
                        if available != 0 {
                            let tracked reservation = self.instance.borrow().reserve(&mut credits);
                            token = Some(reservation);
                        }
                        last_is_unique(pt, key.2, step.load_timestamp + 1);
                    }
                    content = (pt, credits);
                }
            });
            match result {
                Ok(_) => break,
                Err(actual) => available = actual,
            }
        }
        (available, Tracked(token))
    }
}

} // verus!
