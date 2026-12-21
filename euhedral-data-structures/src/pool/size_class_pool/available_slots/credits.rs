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
mod history;
#[cfg(verus_keep_ghost)]
mod model;
#[cfg(verus_keep_ghost)]
use history::{advance, contiguous, last_is_unique, last_of};
pub(super) mod physical_word;

#[cfg(verus_keep_ghost)]
use model::initial_words;
#[cfg(verus_keep_ghost)]
pub(super) use model::{initial_bitmap, initial_bitmap_valid, word_of, word_value};
use trusted::WordTokens;
pub(super) use trusted::{Availability as SlotState, ViewSeen as SlotView};
mod trusted;

verus! {

broadcast use group_view_history;

type Contents = (AtomicPointsTo<u32>, Availability::available);
type Key = (CellId, InstanceId, nat);
type CountInvariant = ObjectiveInvariant<Key, Contents, CountPred>;

/// The shared credit count and the machine that accounts for each granted credit.
#[repr(align(128))]
pub(super) struct Credits {
    count: PAtomicWeakU32,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<Availability::Instance>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    invariant: Tracked<CountInvariant>,
}

struct CountPred;

impl InvariantPredicate<Key, Contents> for CountPred {
    closed spec fn inv(key: Key, content: Contents) -> bool {
        &&& content.0.loc() == key.0
        &&& content.1.instance_id() == key.1
        &&& contiguous(content.0.hist(), key.2, last_of(content.0, key.2))
        &&& content.0.hist().value(last_of(content.0, key.2)) as nat == content.1.value()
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

    pub closed spec fn slots(&self) -> nat {
        self.instance@.capacity()
    }
}

} // verus!

#[verus_verify]
impl Credits {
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
    #[allow(
        dead_code,
        reason = "the allocator test stages a reservation before claiming a bit"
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
    pub(super) fn new(
        capacity: u32,
        Ghost(ns): Ghost<int>,
        Ghost(initial): Ghost<Map<nat, u64>>,
    ) -> (result: (Self, Tracked<(Availability::Instance, WordTokens)>))
        requires initial_words(initial, capacity as nat),
        ensures
            result.0.wf(),
            result.0.namespace() == ns,
            result.1@.0.id() == result.0.identity(),
            result.1@.0.capacity() == capacity as nat,
            result.1@.1.map() == initial,
            result.1@.1.instance_id() == result.0.identity(),
            result.0.slots() == capacity as nat,
    {
        let (count, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU32::new(capacity);
        let tracked (Tracked(instance), Tracked(available), _, _, Tracked(words), _) =
            Availability::Instance::new(capacity as nat, initial);
        let tracked state = (instance.clone(), words);
        let ghost key: Key = (count.loc(), instance.id(), timestamp);
        proof {
            assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t)
                <==> timestamp <= t <= timestamp by {}
            assert(pt.hist().get(timestamp) == Some((capacity, view@)));
            last_is_unique(pt, timestamp, timestamp);
        }
        let tracked invariant = CountInvariant::new(key, (pt, available), ns);
        (Self {
            count,
            instance: Tracked(instance),
            invariant: Tracked(invariant),
        }, Tracked(state))
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn reserve_with_progress(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (result: (u32, Tracked<Option<Availability::reserved>>))
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            (result.0 != 0) == result.1@.is_some(),
            result.0 <= self.slots(),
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
                available <= self.slots(),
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
                        self.instance.borrow().credit_count_valid(&credits);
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
