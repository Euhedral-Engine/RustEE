// verus: proven
//! Occupancy credits sampled and transferred through one weak-memory atomic.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use trusted::u32_wrapping_add;
use trusted::{Availability, ViewSeen};

#[cfg(verus_keep_ghost)]
pub(super) use trusted::axiom_u64_trailing_zeros;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool) use trusted::values;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};
#[cfg(verus_keep_ghost)]
use history::{extend_read_log, newer_failure, read_log, record_read};
pub(in crate::pool::size_class_pool) use trusted::LinkDirectory;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool) use trusted::LinkOwner;
use trusted::ReadLog;
pub(super) use trusted::Seen;
pub(super) mod physical_word;

#[cfg(verus_keep_ghost)]
pub(super) use model::initial_words;
#[cfg(verus_keep_ghost)]
pub(super) use model::{
    AvailabilityState, bit_of, initial_bitmap, initial_bitmap_valid, is_free,
    reserved_has_free_bit, word_of, word_value,
};
#[cfg(verus_keep_ghost)]
pub use model::{CreditEvent, CreditRequest};
#[cfg(verus_keep_ghost)]
use reads::ReadHistory;
pub(super) use trusted::{Availability as SlotState, ViewSeen as SlotView};
use trusted::{StampTokens, WordTokens};
#[cfg(verus_keep_ghost)]
use trusted::{history, model, reads};
mod trusted;

verus! {

broadcast use group_view_history;

type Contents = (AtomicPointsTo<u32>, ((Availability::available, Availability::last_credit), ReadLog));
type Key = (CellId, InstanceId, nat, InstanceId);
type InitState = (Availability::Instance, WordTokens, StampTokens, CreditIssuer);
type CountInvariant = ObjectiveInvariant<Key, Contents, CountPred>;

pub type CreditCall = Availability::calls;
pub type CreditIssuer = Availability::issued;

pub type CreditReceipt = Availability::events;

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
        &&& content.1.0.0.instance_id() == key.1
        &&& content.1.0.1.instance_id() == key.1
        &&& content.1.0.1.value() == last_of(content.0, key.2)
        &&& content.1.1.0.id() == key.3
        &&& read_log(content.0.hist(), content.1.1, |v: u32| v as u64)
        &&& contiguous(content.0.hist(), key.2, last_of(content.0, key.2))
        &&& content.0.hist().value(last_of(content.0, key.2)) as nat == content.1.0.0.value()
    }
}


impl Credits {
    pub(super) proof fn refusal_bound(tracked &self, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt)
        requires issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.slots() < issuer.value(),
    {
        self.instance.borrow().refusal_bound(event.element(), event, issuer);
    }

    pub(super) proof fn unspent_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.slots() + 1 < issuer.value(),
    {
        self.instance.borrow().unspent_refusal_bound(
            event.element(), unspent.key(), unspent.value(), event, issuer, unspent,
        );
    }

    pub(super) proof fn distinct_grants(
        tracked &self, tracked issuer: &CreditIssuer, tracked first: &CreditReceipt, tracked second: &CreditReceipt,
    )
        requires
            issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(), second.instance_id() == self.identity(),
            first.element().2.granted(), second.element().2.granted(), first.element().0 != second.element().0,
        ensures 4 <= self.slots() + issuer.value(),
    {
        self.instance.borrow().distinct_grants(first.element(), second.element(), first, second, issuer);
    }

    pub(super) proof fn unspent_distinct_grants(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            first.element().2.granted(),
            second.element().2.granted(),
            first.element().0 != second.element().0,
        ensures 5 <= self.slots() + issuer.value(),
    {
        self.instance.borrow().unspent_distinct_grants(
            first.element(), second.element(), unspent.key(), unspent.value(),
            first, second, issuer, unspent,
        );
    }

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

    closed spec fn loc(&self) -> CellId {
        self.count.loc()
    }

    closed spec fn read_id(&self) -> InstanceId {
        self.invariant@.constant().3
    }

    pub proof fn issue(
        tracked &self,
        tracked issuer: &mut CreditIssuer,
        request: CreditRequest,
    ) -> (tracked call: CreditCall)
        requires self.wf(), old(issuer).instance_id() == self.identity(),
        ensures
            final(issuer).instance_id() == self.identity(),
            final(issuer).value() == old(issuer).value() + 1,
            call.instance_id() == self.identity(),
            call.key() == old(issuer).value(),
            call.value() == request,
    {
        self.instance.borrow().issue(request, issuer)
    }

    pub proof fn acquire_covers_return(
        tracked &self,
        tracked lease: &physical_word::SlotLease,
        tracked publication: &physical_word::SlotPublication,
    )
        requires
            self.wf(),
            lease.instance_id() == self.identity(),
            publication.instance_id() == self.identity(),
            lease.element() == publication.element().0,
            lease.valid_publication(),
        ensures lease.released_at() >= publication.element().1.0,
            lease.released_view().contains(publication.element().1.1),
    {
        lease.covers_return(self.instance.borrow(), publication);
    }

    pub closed spec fn slots(&self) -> nat {
        self.instance@.capacity()
    }
}

} // verus!

#[verus_verify]
impl Credits {
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>,
            Tracked(pending): Tracked<Availability::pending_credit_multiset>,
            Ghost(idx): Ghost<nat>,
            Tracked(call): Tracked<CreditCall> -> receipt: Tracked<CreditReceipt>
        requires
            self.wf(),
            pending.multiset() == Multiset::singleton(idx),
            pending.instance_id() == self.identity(),
            call.instance_id() == self.identity(),
            call.value() == CreditRequest::Return,
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.instance_id() == self.identity(),
            receipt@.element().0 == call.key(),
            receipt@.element().2.returned_slot == Some(idx),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[cfg_attr(
        not(doc),
        allow(clippy::unused_unit, reason = "the proof returns a receipt")
    )]
    #[inline]
    pub(super) fn return_credit(&self) {
        proof_decl! { let tracked receipt; }
        open_atomic_invariant!(self.invariant.borrow().inner() => content => {
            let tracked (mut pt, ((mut credits, mut timestamp), reads)) = content;
            let ghost latest = last_of(pt, self.invariant@.constant().2);
            let ghost prior = pt;
            proof { self.instance.borrow().credit_has_room(idx, &credits, &pending); }
            let (_before, Ghost(step)) = self.count.fetch_add_wrapping(
                1, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
            );
            proof {
                let after = u32_wrapping_add(_before, 1u32);
                advance(prior, pt, self.invariant@.constant().2, latest, _before, after, step);
                assert(_before as nat == credits.value());
                receipt = self.instance.borrow().credit_return(
                    idx, call.key(), step.load_timestamp + 1, &mut credits, pending, &mut timestamp, call,
                );
                assert(after as nat == (_before as nat) + 1);
                last_is_unique(pt, self.invariant@.constant().2, step.load_timestamp + 1);
                extend_read_log(prior.hist(), pt.hist(), reads, |v: u32| v as u64,
                    step.load_timestamp + 1, after, step.store_message_view);
                content = (pt, ((credits, timestamp), reads));
            }
        });
        proof_with! { |= Tracked(receipt) }
        ()
    }
}

verus! {

impl Credits {
    pub(super) fn new(
        capacity: u32,
        Ghost(ns): Ghost<int>,
        Ghost(initial): Ghost<Map<nat, u64>>,
    ) -> (result: (Self, Tracked<InitState>))
        requires initial_words(initial, capacity as nat),
        ensures
            result.0.wf(),
            result.0.namespace() == ns,
            result.1@.0.id() == result.0.identity(),
            result.1@.0.capacity() == capacity as nat,
            result.1@.1.map() == initial,
            result.1@.1.instance_id() == result.0.identity(),
            result.0.slots() == capacity as nat,
            result.1@.2.instance_id() == result.0.identity(),
            result.1@.2.map() == initial.map_values(|_: u64| Map::empty()),
            result.1@.3.instance_id() == result.0.identity(),
            result.1@.3.value() == 0,
    {
        let (count, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU32::new(capacity);
        let tracked (Tracked(instance), Tracked(available), _, _, Tracked(words), _, _,
            Tracked(last_credit), Tracked(issuer), _, Tracked(stamps), _) =
            Availability::Instance::new(capacity as nat, initial, timestamp);
        let tracked state = (instance.clone(), words, stamps, issuer);
        let tracked (Tracked(read_history), Tracked(log), _) = ReadHistory::Instance::new();
        let ghost key: Key = (count.loc(), instance.id(), timestamp, read_history.id());
        proof {
            assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t)
                <==> timestamp <= t <= timestamp by {}
            assert(pt.hist().get(timestamp) == Some((capacity, view@)));
            last_is_unique(pt, timestamp, timestamp);
        }
        let tracked invariant = CountInvariant::new(key, (pt, ((available, last_credit), (read_history, log))), ns);
        (Self {
            count,
            instance: Tracked(instance),
            invariant: Tracked(invariant),
        }, Tracked(state))
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn reserve_with_progress(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(call): Tracked<CreditCall>,
    ) -> (result: (u32, Tracked<Option<Availability::reserved>>, Tracked<CreditReceipt>))
        requires
            self.wf(),
            call.instance_id() == self.identity(),
            call.value() == CreditRequest::Reserve,
        ensures
            final(vs)@.contains(old(vs)@),
            (result.0 != 0) == result.1@.is_some(),
            result.0 <= self.slots(),
            result.1@.is_some() ==> result.1@.unwrap().count() == 1
                && result.1@.unwrap().instance_id() == self.identity(),
            result.2@.instance_id() == self.identity(),
            result.2@.element().0 == call.key(),
            result.2@.element().2 == CreditEvent::admission(result.0 as nat),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut right = Some(call);
        let tracked mut token: Option<Availability::reserved> = None;
        let tracked mut receipt: Option<CreditReceipt> = None;
        let ghost initial_view = vs@;
        let mut available;
        let tracked mut seen;
        open_atomic_invariant!(self.invariant.borrow().inner() => content => {
            let tracked (pt, ((credits, timestamp), mut reads)) = content;
            let (value, Ghost(ld)) = self.count.load(
                Ordering::Relaxed, Tracked(vs), Tracked(&pt),
            );
            available = value;
            proof {
                seen = record_read(pt, &mut reads, |v: u32| v as u64, ld.timestamp, value as u64);
                assert(seen.applies(self.loc(), self.read_id(), vs@));
                content = (pt, ((credits, timestamp), reads));
            }
        });
        // A failed strong CAS observes a count change. Zero uses a no-op CAS to confirm refusal.
        loop
            invariant_except_break
                self.wf(),
                vs@.contains(initial_view),
                token.is_none(),
                right == Some(call),
                call.instance_id() == self.identity(),
                call.value() == CreditRequest::Reserve,
                receipt.is_none(),
                seen.applies(self.loc(), self.read_id(), vs@),
                seen.value() == available as u64,
            ensures
                vs@.contains(initial_view),
                (available != 0) == token.is_some(),
                available <= self.slots(),
                token.is_some() ==> token.unwrap().count() == 1
                    && token.unwrap().instance_id() == self.identity(),
                receipt is Some,
                receipt->0.instance_id() == self.identity(),
                receipt->0.element().0 == call.key(),
                receipt->0.element().2 == CreditEvent::admission(available as nat),
        {
            let next = if available == 0 { 0 } else { available - 1 };
            let result;
            let ghost before_view = vs@;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, ((mut credits, mut timestamp), mut reads)) = content;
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
                        let tracked held = right.tracked_unwrap();
                        right = None;
                        assert(held == call);
                        assert(timestamp.value() == step.load_timestamp);
                        if available != 0 {
                            let tracked (Tracked(reservation), Tracked(event)) = self.instance.borrow()
                                .reserve(call.key(), step.load_timestamp + 1, &mut credits, &mut timestamp, held);
                            token = Some(reservation);
                            receipt = Some(event);
                        } else {
                            receipt = Some(self.instance.borrow()
                                .refuse(call.key(), step.load_timestamp + 1, &credits, &mut timestamp, held));
                        }
                        extend_read_log(prior.hist(), pt.hist(), reads, |v: u32| v as u64,
                            step.load_timestamp + 1, next, step.store_message_view);
                        last_is_unique(pt, key.2, step.load_timestamp + 1);
                    } else {
                        let actual = out->Err_0;
                        newer_failure(prior, before_view, &reads, &seen, |v: u32| v as u64,
                            actual, step.load_timestamp);
                        let previous_time = seen.time();
                        seen = record_read(prior, &mut reads, |v: u32| v as u64,
                            step.load_timestamp, actual as u64);
                        assert(seen.applies(self.loc(), self.read_id(), vs@));
                        assert(seen.time() > previous_time);
                    }
                    content = (pt, ((credits, timestamp), reads));
                }
            });
            match result {
                Ok(_) => break,
                Err(actual) => available = actual,
            }
        }
        (available, Tracked(token), Tracked(receipt.tracked_unwrap()))
    }
}

} // verus!
