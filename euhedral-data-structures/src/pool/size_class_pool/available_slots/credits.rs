// verus: proven
//! Occupancy credits sampled and transferred through one weak-memory atomic.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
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
    reserved_has_free_bit, subset_len_le, word_of, word_value,
};
#[cfg(verus_keep_ghost)]
pub use model::{CreditEvent, CreditRequest};
#[cfg(verus_keep_ghost)]
use reads::ReadHistory;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool) use trusted::Availability::snapshots as CreditReading;
pub(super) use trusted::{Availability as SlotState, ViewSeen as SlotView};
use trusted::{StampTokens, WordTokens};
#[cfg(verus_keep_ghost)]
use trusted::{history, model, reads};
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::size_class_pool) use proof::verus as traffic;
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
pub(in crate::pool::size_class_pool) type Awaiting = Availability::awaiting;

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
        &&& content.1.0.1.value().0 == last_of(content.0, key.2)
        &&& content.1.1.0.id() == key.3
        &&& read_log(content.0.hist(), content.1.1, |v: u32| v as u64)
        &&& contiguous(content.0.hist(), key.2, last_of(content.0, key.2))
        &&& content.0.hist().value(last_of(content.0, key.2)) as nat == content.1.0.0.value()
    }
}


impl Credits {
    pub(super) proof fn respond(
        tracked &self, tracked issuer: &CreditIssuer, tracked pending: Awaiting,
    ) -> (tracked observed: CreditReading)
        requires
            issuer.instance_id() == self.identity(), pending.instance_id() == self.identity(),
        ensures
            observed.instance_id() == self.identity(),
            observed.element().accounted() && observed.element().responses > 0,
            observed.element().admissions.contains(pending.element()),
            observed.element().admissions.len() <= issuer.value(),
    {
        let tracked sample = self.instance.borrow().respond(pending.element(), issuer.value(), pending, issuer).2.get();
        traffic::pending(sample, sample.element().edits);
        sample
    }

    pub(super) proof fn while_awaiting(
        tracked &self, tracked issuer: &CreditIssuer, tracked pending: &Awaiting, tracked prior: &CreditReading,
    ) -> (counts: (nat, nat, nat))
        requires
            issuer.instance_id() == self.identity(), pending.instance_id() == self.identity(),
            prior.instance_id() == self.identity(),
        ensures
            counts.0 == counts.1 + counts.2,
            counts.0 <= issuer.value(), counts.1 > 0, counts.2 >= prior.element().responses,
    {
        let tracked sample = self.instance.borrow().while_awaiting(
            pending.element(), prior.element(), issuer.value(), prior, pending, issuer,
        ).2.get();
        sample.element().totals()
    }

    pub(super) proof fn admission_counts(
        tracked &self, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt,
    ) -> (counts: (nat, nat, nat, nat))
        requires
            issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.returned_slot.is_none(),
        ensures ({
            let (first, credits, admissions, edits) = counts;
            &&& first < event.element().1 <= first + credits
            &&& 1 <= admissions <= issuer.value()
            &&& credits <= issuer.value()
            &&& credits <= 2 * admissions
            &&& edits <= 2 * admissions
        }),
    {
        let tracked observation = self.instance.borrow().inspect_credit(event.element(), issuer.value(), event, issuer).2.get();
        let sample = observation.element();
        let first = self.instance@.first_credit();
        let credits = (sample.credit_time - first) as nat;
        assert(sample.admissions.len() > 0);
        if issuer.value() == 1 {
            traffic::single(observation, *event);
        }
        traffic::pending(observation, credits);
        traffic::pending(observation, sample.edits);
        (first, credits, sample.admissions.len(), sample.edits)
    }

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

    pub(super) proof fn return_recorded(
        tracked &self,
        tracked returned: &CreditReceipt,
        tracked event: &CreditReceipt,
    )
        requires
            returned.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            returned.element().2.returned_slot.is_some(),
            returned.element().1 < event.element().1,
        ensures
            event.element().2.completed_returns.contains(returned.element().1),
    {
        self.instance.borrow().return_recorded(returned.element(), event.element(), returned, event);
    }

    pub(super) proof fn distinct_return_timestamps(
        tracked &self,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
    )
        requires
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            first.element().0 != second.element().0,
        ensures
            first.element().1 != second.element().1,
    {
        self.instance.borrow().distinct_event_timestamps(
            first.element(), second.element(), first, second,
        );
    }

    pub(super) proof fn recycled_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        stamps: Set<nat>,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() < issuer.value(),
            self.slots() + 2 * stamps.len() < issuer.value(),
    {
        self.instance.borrow().recycled_refusal_bound(event.element(), event, issuer);
        subset_len_le(stamps, event.element().2.completed_returns);
    }

    pub(super) proof fn unspent_recycled_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
        stamps: Set<nat>,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() + 1 < issuer.value(),
            self.slots() + 2 * stamps.len() + 1 < issuer.value(),
    {
        self.instance.borrow().unspent_recycled_refusal_bound(
            event.element(), unspent.key(), unspent.value(), event, issuer, unspent,
        );
        subset_len_le(stamps, event.element().2.completed_returns);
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
        &&& self.instance@.first_credit() == self.invariant@.constant().2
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

    pub closed spec fn seen(&self, view: ThreadView, at: nat) -> bool {
        exists|pt: AtomicPointsTo<u32>|
            pt.loc() == self.loc()
                && (#[trigger] pt.get_timestamp(view)).is_some()
                && at <= pt.get_timestamp(view).unwrap()
    }

    pub proof fn carry_seen(&self, earlier: ThreadView, later: ThreadView, at: nat)
        requires
            self.seen(earlier, at),
            later.contains(earlier),
        ensures
            self.seen(later, at),
    {
        let pt = choose|pt: AtomicPointsTo<u32>|
            pt.loc() == self.loc()
                && (#[trigger] pt.get_timestamp(earlier)).is_some()
                && at <= pt.get_timestamp(earlier).unwrap();
        pt.get_timestamp_monotonic(later, earlier);
        assert(pt.get_timestamp(later).is_some() && at <= pt.get_timestamp(later).unwrap());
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
            self.seen(final(vs)@, receipt@.element().1),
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
                assert(pt.loc() == self.loc()
                    && pt.get_timestamp(vs@).is_some()
                    && receipt.element().1 <= pt.get_timestamp(vs@).unwrap());
                assert(self.seen(vs@, receipt.element().1));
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
            result.1@.1.map() == initial.map_values(|bits: u64| (bits, 0nat)),
            result.1@.1.instance_id() == result.0.identity(),
            result.0.slots() == capacity as nat,
            result.1@.2.instance_id() == result.0.identity(),
            result.1@.2.map() == initial.map_values(|_: u64| Map::empty()),
            result.1@.3.instance_id() == result.0.identity(),
            result.1@.3.value() == 0,
    {
        let (count, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU32::new(capacity);
        let tracked (Tracked(instance), Tracked(available), _, _, Tracked(words), _, _, _, _,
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
    ) -> (result: (u32, Tracked<Option<Availability::reserved>>, Tracked<(CreditReceipt, Awaiting)>))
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
            result.2@.1.instance_id() == self.identity(),
            result.2@.1.element() == result.2@.0.element(),
            result.2@.0.instance_id() == self.identity(),
            result.2@.0.element().0 == call.key(),
            result.2@.0.element().2.before == result.0 as nat,
            result.2@.0.element().2.returned_slot.is_none(),
            forall|ts: nat| #[trigger] self.seen(old(vs)@, ts) ==> ts < result.2@.0.element().1,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut right = Some(call);
        let tracked mut token: Option<Availability::reserved> = None;
        let tracked mut receipt: Option<CreditReceipt> = None;
        let tracked mut response: Option<Awaiting> = None;
        let ghost initial_view = vs@;
        let ghost first = self.instance@.first_credit();
        let ghost mut losses = 0nat;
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
                response.is_none(),
                seen.applies(self.loc(), self.read_id(), vs@),
                seen.value() == available as u64,
                first == self.invariant@.constant().2,
                first + losses <= seen.time(),
            ensures
                vs@.contains(initial_view),
                (available != 0) == token.is_some(),
                available <= self.slots(),
                token.is_some() ==> token.unwrap().count() == 1
                    && token.unwrap().instance_id() == self.identity(),
                receipt is Some,
                response is Some,
                response->0.instance_id() == self.identity(),
                response->0.element() == receipt->0.element(),
                first + losses < receipt->0.element().1,
                receipt->0.instance_id() == self.identity(),
                receipt->0.element().0 == call.key(),
                receipt->0.element().2.before == available as nat,
                receipt->0.element().2.returned_slot.is_none(),
                forall|ts: nat| #[trigger] self.seen(initial_view, ts) ==> ts < receipt->0.element().1,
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
                        seen.latest_at(prior, before_view, &reads, |v: u32| v as u64, latest);
                        let tracked held = right.tracked_unwrap();
                        right = None;
                        assert(held == call);
                        assert(timestamp.value().0 == step.load_timestamp);
                        if available != 0 {
                            let tracked (Tracked(reservation), Tracked(event), Tracked(due)) = self.instance.borrow()
                                .reserve(call.key(), step.load_timestamp + 1, &mut credits, &mut timestamp, held);
                            token = Some(reservation);
                            receipt = Some(event);
                            response = Some(due);
                        } else {
                            let tracked (Tracked(event), Tracked(due)) = self.instance.borrow()
                                .refuse(call.key(), step.load_timestamp + 1, &credits, &mut timestamp, held);
                            receipt = Some(event);
                            response = Some(due);
                        }
                        assert forall|ts: nat| #[trigger] self.seen(initial_view, ts)
                            implies ts < receipt->0.element().1 by {
                            let obs = choose|p: AtomicPointsTo<u32>|
                                p.loc() == self.loc()
                                    && (#[trigger] p.get_timestamp(initial_view)).is_some()
                                    && ts <= p.get_timestamp(initial_view).unwrap();
                            obs.get_timestamp_loc(prior, initial_view);
                            prior.get_timestamp_monotonic(before_view, initial_view);
                            assert(prior.get_timestamp(before_view).is_some());
                            assert(prior.get_timestamp(before_view).unwrap() <= step.load_timestamp);
                        };
                        extend_read_log(prior.hist(), pt.hist(), reads, |v: u32| v as u64,
                            step.load_timestamp + 1, next, step.store_message_view);
                        last_is_unique(pt, key.2, step.load_timestamp + 1);
                    } else {
                        let actual = out->Err_0;
                        newer_failure(prior, before_view, &reads, &seen, |v: u32| v as u64,
                            actual, step.load_timestamp, key.2, latest);
                        losses = losses + 1;
                        let tracked snapshot = self.instance.borrow().sample_credit(latest, &timestamp).2.get();
                        assert(first + losses <= latest);
                        assert(losses <= 2 * snapshot.element().admissions.len());
                        traffic::pending(snapshot, losses);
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
        (available, Tracked(token), Tracked((receipt.tracked_unwrap(), response.tracked_unwrap())))
    }
}

} // verus!
