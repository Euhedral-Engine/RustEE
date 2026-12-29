// verus: proven
//! Ordered evidence for lost selector comparisons and allocation retries.

use super::system::EpochLoop;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::root_records::{CohortCas, CohortMessage, CohortSample};
use crate::pool::banked_lifo::trusted::slot_actors::{
    RecordCounter, RiseGrant, TransferCounts, claim_limit, slot_actors,
};
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering::Acquire;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, group_view_history, update_fail, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// The record reservation of a failed candidate and, for a first push,
/// the epoch reserved with that same record. An ordinary lost pin has
/// neither receipt and cannot account for a bitmap reservation.
pub(in crate::pool::banked_lifo) type Candidate = (
    bitmap_inventory::samples, Option<bitmap_inventory::samples>,
    (vstd::tokens::InstanceId, nat), Option<EpochLoop>,
);

impl BankedLifo {
    /// The sponsor and record birth come from the same reservation. Only
    /// the first push in a cohort can spend an epoch in that position.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn reserved_candidate(&self, candidate: Candidate) -> bool {
        let (record, epoch, actor, scans) = candidate;
        &&& record.instance_id() == self.free_records.inventory_id()
        &&& record.key() == record.value().revision && record.value().counted()
        &&& record.value().changed_birth == Some(record.key())
        &&& record.value().change.is_some() && !record.value().change.unwrap().available
        &&& actor.0 == self.slot_actor_id()
        &&& record.value().change.unwrap().record_sponsor == Some(actor)
        &&& epoch.is_some() ==> {
            let at = epoch.unwrap();
            &&& scans.is_some()
            &&& at.instance_id() == self.free_epochs.inventory_id()
            &&& at.key() == at.value().revision && at.value().counted() && at.value().changed_birth == Some(at.key())
            &&& at.value().change.is_some() && !at.value().change.unwrap().available
        }
        &&& scans.is_some() ==> {
            let (misses, entered, returned) = scans.unwrap();
            self.epoch_retries(misses, entered, returned)
        }
    }
}

/// The two physical selector versions observed by one unsuccessful
/// admission. Retaining both messages allows the enclosing operation to
/// compare them with the actual history, including when the word recurs.
pub(in crate::pool::banked_lifo) type AdmissionLoss = (CohortRoots::messages, CohortRoots::messages, Ghost<AtomicPointsTo<u64>>, Ghost<Option<Candidate>>);

impl LifoHead {
    pub(in crate::pool::banked_lifo) open spec fn evidence_of_change(
        &self, loss: AdmissionLoss, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        let (start, finish, point, _) = loss;
        let lower = point@.get_timestamp(entered);
        let upper = point@.get_timestamp(returned);
        &&& start.instance_id() == self.fast.tagged.record_log_id()
        &&& finish.instance_id() == start.instance_id()
        &&& point@.loc() == self.fast.tagged.cohort_loc()
        &&& lower.is_some() ==> lower.unwrap() < start.key()
        &&& start.key() < finish.key()
        &&& start.value().word != finish.value().word
        &&& upper.is_some() && finish.key() <= upper.unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn lost_admission(
        tracked &self, tracked sample: &CohortSample, tracked cas: &CohortCas,
        entered: ThreadView, sampled: ThreadView, returned: ThreadView,
    ) -> (tracked loss: AdmissionLoss)
        requires
            self.fast.tagged.wf(),
            sample.after.loc() == self.fast.tagged.cohort_loc(),
            sample.before.loc() == sample.after.loc(),
            sample.stored.instance_id() == self.fast.tagged.record_log_id(),
            sample.stored.key() == sample.event.load_timestamp + 1,
            sample.after.get_timestamp(sampled).is_some(),
            sample.after.get_timestamp(sampled).unwrap() >= sample.stored.key(),
            sample.event.success_order == Acquire,
            update_success(sample.before, sample.after, entered, sampled, sample.stored.value().word,
                sample.stored.value().word, Acquire, sample.event),
            cas.before.loc() == self.fast.tagged.cohort_loc(), cas.failed.is_some(),
            {
                let failed = cas.failed.unwrap();
                &&& failed.instance_id() == self.fast.tagged.record_log_id()
                &&& failed.key() == cas.event.load_timestamp
                &&& failed.value().word != sample.stored.value().word
                &&& update_fail(cas.before, cas.after, sampled, returned, failed.value().word, Acquire, cas.event)
            },
        ensures
            self.evidence_of_change(loss, entered, returned),
            loss.0 == sample.stored, loss.1 == cas.failed.unwrap(),
    {
        self.fast.tagged.retry_observed_progress(sample, cas, sampled, sampled, returned);
        sample.before.get_timestamp_loc(cas.before, entered);
        (sample.stored.clone(), cas.failed.tracked_borrow().clone(), Ghost(cas.before), Ghost(None))
    }
}

/// The observations surround disjoint intervals, so an unsuccessful
/// admission cannot reuse a change already charged by this operation.
impl LifoHead {
    pub(in crate::pool::banked_lifo) open spec fn awaiting_admission(
        &self, losses: Map<nat, AdmissionLoss>, view: ThreadView,
    ) -> bool {
        let n = losses.len();
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) <==> i < n
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) ==> {
            let (start, finish, point, _) = losses[i];
            &&& start.instance_id() == self.fast.tagged.record_log_id()
            &&& finish.instance_id() == start.instance_id()
            &&& point@.loc() == self.fast.tagged.cohort_loc()
            &&& start.key() < finish.key()
            &&& start.value().word != finish.value().word
            &&& i > 0 ==> losses[(i - 1) as nat].1.key() < start.key()
        }
        &&& n > 0 ==> {
            let (_, finish, point, _) = losses[(n - 1) as nat];
            &&& point@.get_timestamp(view).is_some() && finish.key() <= point@.get_timestamp(view).unwrap()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_losses(
        &self, losses: Map<nat, AdmissionLoss>, before: ThreadView, after: ThreadView,
    )
        requires self.awaiting_admission(losses, before), after.contains(before),
        ensures self.awaiting_admission(losses, after),
    {
        if losses.len() > 0 {
            losses[(losses.len() - 1) as nat].2@.get_timestamp_monotonic(after, before);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn append_loss(
        tracked &self, tracked losses: &mut Map<nat, AdmissionLoss>, tracked loss: AdmissionLoss,
        before: ThreadView, after: ThreadView, tracked credit: OpenInvariantCredit,
    ) -> (observed: Map<nat, CohortMessage>)
        requires
            self.fast.tagged.wf(), self.awaiting_admission(*old(losses), before),
            self.evidence_of_change(loss, before, after),
        ensures
            self.awaiting_admission(*final(losses), after),
            *final(losses) == old(losses).insert(old(losses).len(), loss),
            final(losses).len() == old(losses).len() + 1,
            recorded_losses(*final(losses), observed),
            final(losses).len() + edits_to(observed, final(losses)[0nat].0.key())
                <= edits_to(observed, loss.1.key()),
        opens_invariants [self.fast.tagged.namespace()]
    {
        let n = losses.len();
        assert(!losses.dom().contains(n));
        if n > 0 {
            let prev = losses[(n - 1) as nat];
            assert(losses.dom().contains((n - 1) as nat));
            prev.2@.get_timestamp_loc(loss.2@, before);
            assert(prev.1.key() < loss.0.key());
        }
        losses.tracked_insert(n, loss);
        assert(losses.len() == n + 1);
        assert forall|i: nat| #[trigger] losses.dom().contains(i) implies {
            let (start, finish, point, _) = losses[i];
            &&& start.instance_id() == self.fast.tagged.record_log_id()
            &&& finish.instance_id() == start.instance_id()
            &&& point@.loc() == self.fast.tagged.cohort_loc()
            &&& start.key() < finish.key()
            &&& start.value().word != finish.value().word
            &&& i > 0 ==> losses[(i - 1) as nat].1.key() < start.key()
        } by {
            if i != n { assert(old(losses).dom().contains(i)); }
        }
        assert(self.awaiting_admission(*losses, after));
        let tracked read = self.fast.tagged.record_losses(losses, credit);
        let (observed, high, counts) = read.0@;
        count_interval(*losses, observed, n);
        assert(losses.dom().contains(n));
        assert(observed.get(loss.1.key()) == Some(loss.1.value()));
        assert(observed.dom().contains(loss.1.key()));
        count_edits(observed, loss.1.key(), high);
        assert(losses.len() <= 5 * self.fast.tagged.capacity() + 1 + 4 * (counts.unfinished + counts.returned));
        counts.rank(self.fast.tagged.capacity(), losses.len());
        observed
    }
}

pub(in crate::pool::banked_lifo) open spec fn covers(
    log: Map<nat, CohortMessage>, first: nat, last: nat,
) -> bool {
    forall|at: nat| #[trigger] log.dom().contains(at) <==> first <= at <= last
}

pub(in crate::pool::banked_lifo) open spec fn recorded_losses(losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>) -> bool {
    &&& losses.len() > 0 ==> exists|first: nat, last: nat| #[trigger] covers(log, first, last)
    &&& forall|i: nat| #[trigger] losses.dom().contains(i) ==> {
        let (a, b, _, _) = losses[i];
        &&& log.get(a.key()) == Some(a.value())
        &&& log.get(b.key()) == Some(b.value())
        &&& forall|at: nat| a.key() <= at <= b.key() ==> #[trigger] log.dom().contains(at)
    }
}

/// A record position may be reused. Compare its authenticated publication as
/// well as the physical selector. Sampling stores preserve all three fields.
pub(in crate::pool::banked_lifo) open spec fn same_selector(a: CohortMessage, b: CohortMessage) -> bool {
    a.word == b.word && a.identity == b.identity && a.publication == b.publication
}

/// Only edits count. The repeated stores used to read a selector do not
/// contribute, regardless of the number of concurrent readers.
pub(in crate::pool::banked_lifo) open spec fn edits_to(log: Map<nat, CohortMessage>, at: nat) -> nat
    decreases at,
{
    if at == 0 { 0 }
    else {
        let prior = (at - 1) as nat;
        let changed = log.dom().contains(prior) && log.dom().contains(at) && !same_selector(log[prior], log[at]);
        edits_to(log, prior) + if changed { 1nat } else { 0nat }
    }
}

pub(super) proof fn count_edits(log: Map<nat, CohortMessage>, low: nat, high: nat)
    requires low <= high,
    ensures
        edits_to(log, low) <= edits_to(log, high),
        (forall|at: nat| low <= at <= high ==> #[trigger] log.dom().contains(at))
            && !same_selector(log[low], log[high]) ==> edits_to(log, low) < edits_to(log, high),
    decreases high - low,
{
    if low < high {
        let prior = (high - 1) as nat;
        count_edits(log, low, prior);
        if !same_selector(log[low], log[high]) && same_selector(log[prior], log[high]) {
            assert(!same_selector(log[low], log[prior]));
        }
    }
}

pub(super) proof fn count_interval(losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>, last: nat)
    requires
        last < losses.len(), recorded_losses(losses, log),
        forall|i: nat| #[trigger] losses.dom().contains(i) <==> i < losses.len(),
        forall|i: nat| #[trigger] losses.dom().contains(i) ==> {
            let (a, b, _, _) = losses[i];
            &&& a.key() < b.key() && !same_selector(a.value(), b.value())
            &&& i > 0 ==> losses[(i - 1) as nat].1.key() < a.key()
        },
    ensures last + 1 + edits_to(log, losses[0nat].0.key()) <= edits_to(log, losses[last].1.key()),
    decreases last,
{
    assert(losses.dom().contains(last));
    let (a, b, _, _) = losses[last];
    count_edits(log, a.key(), b.key());
    if last > 0 {
        let prior = (last - 1) as nat;
        count_interval(losses, log, prior);
        count_edits(log, losses[prior].1.key(), a.key());
    }
}

/// Retain the first and last bitmap samples and the number of disjoint
/// scans charged between them. Selector changes use their own clock.
pub(in crate::pool::banked_lifo) type Flights = (
    Map<nat, AdmissionLoss>,
    Option<(bitmap_inventory::samples, bitmap_inventory::samples, Ghost<nat>)>,
);

pub(in crate::pool::banked_lifo) type Delay = (
    Option<AdmissionLoss>, Option<(bitmap_inventory::samples, bitmap_inventory::samples)>,
);

pub(in crate::pool::banked_lifo) open spec fn no_delays() -> (Flights, Map<nat, CohortMessage>) {
    ((Map::empty(), None), Map::empty())
}

/// Root losses and scan misses for one prefix. Multiple workers may
/// count the same intervening change in their separate prefixes.
pub(in crate::pool::banked_lifo) open spec fn attempt_limit(capacity: u32, entered: nat) -> nat {
    (5 * capacity + 1 + 4 * entered + 2 * entered * claim_limit(capacity, entered)) as nat
}

pub(in crate::pool::banked_lifo) open spec fn retries(prefix: Flights) -> nat {
    prefix.0.len() + if prefix.1.is_some() { prefix.1.unwrap().2@ } else { 0 }
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn ordered_prefix(&self, head: &LifoHead, prefix: Flights) -> bool {
        let (losses, scans) = prefix;
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) <==> i < losses.len()
        &&& forall|i: nat| #[trigger] losses.dom().contains(i) ==> {
            let (a, b, _, candidate) = losses[i];
            &&& candidate@.is_some() ==> self.reserved_candidate(candidate@.unwrap())
            &&& a.instance_id() == head.fast.tagged.record_log_id()
            &&& b.instance_id() == a.instance_id()
            &&& a.key() < b.key() && !same_selector(a.value(), b.value())
            &&& i > 0 ==> losses[(i - 1) as nat].1.key() < a.key()
        }
        &&& scans.is_some() ==> {
            let (first, last, count) = scans.unwrap();
            &&& first.instance_id() == self.free_records.inventory_id()
            &&& last.instance_id() == first.instance_id()
            &&& count@ > 0 && first.key() + count@ <= last.key()
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn charged(
        &self, head: &LifoHead, prefix: Flights, delay: Delay,
    ) -> bool {
        let (losses, scans) = prefix;
        &&& delay.0.is_some() != delay.1.is_some()
        &&& delay.0.is_some() ==> {
            let (a, b, _, candidate) = delay.0.unwrap();
            &&& candidate@.is_some() ==> self.reserved_candidate(candidate@.unwrap())
            &&& a.instance_id() == head.fast.tagged.record_log_id()
            &&& b.instance_id() == a.instance_id()
            &&& a.key() < b.key() && !same_selector(a.value(), b.value())
            &&& losses.len() > 0 ==> losses[(losses.len() - 1) as nat].1.key() < a.key()
        }
        &&& delay.1.is_some() ==> {
            let (first, last) = delay.1.unwrap();
            &&& first.instance_id() == self.free_records.inventory_id()
            &&& last.instance_id() == first.instance_id()
            &&& first.key() < last.key()
            &&& scans.is_some() ==> scans.unwrap().1.key() <= first.key()
        }
    }

    pub(in crate::pool::banked_lifo) proof fn record_delay(
        tracked &self, tracked head: &LifoHead, tracked prefix: Flights, tracked delay: Delay,
    ) -> (tracked next: Flights)
        requires self.ordered_prefix(head, prefix), self.charged(head, prefix, delay),
        ensures
            self.ordered_prefix(head, next), retries(next) == retries(prefix) + 1,
            next.0.len() == prefix.0.len() + if delay.0.is_some() { 1nat } else { 0nat },
            delay.0.is_some() ==> next.0 == prefix.0.insert(prefix.0.len(), delay.0.unwrap())
                && next.1 == prefix.1,
            delay.1.is_some() ==> next.1.is_some() && next.1.unwrap().1 == delay.1.unwrap().1
                && next.0 == prefix.0,
    {
        reveal(BankedLifo::charged);
        let tracked (mut losses, scans) = prefix;
        if delay.0.is_some() {
            let n = losses.len();
            assert(!losses.dom().contains(n));
            losses.tracked_insert(n, delay.0.tracked_unwrap());
            assert(losses.len() == n + 1);
            assert forall|i: nat| #[trigger] losses.dom().contains(i) implies {
                let (a, b, _, candidate) = losses[i];
                &&& candidate@.is_some() ==> self.reserved_candidate(candidate@.unwrap())
                &&& a.instance_id() == head.fast.tagged.record_log_id()
                &&& b.instance_id() == a.instance_id()
                &&& a.key() < b.key() && !same_selector(a.value(), b.value())
                &&& i > 0 ==> losses[(i - 1) as nat].1.key() < a.key()
            } by {
                if i != n { assert(prefix.0.dom().contains(i)); }
            }
            (losses, scans)
        } else {
            let tracked (first, last) = delay.1.tracked_unwrap();
            let tracked interval = if scans.is_some() {
                let tracked (initial, _, count) = scans.tracked_unwrap();
                (initial, last, Ghost(count@ + 1))
            } else {
                (first, last, Ghost(1nat))
            };
            (losses, Some(interval))
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn bounds_delays(
        &self, head: &LifoHead, evidence: (Flights, Map<nat, CohortMessage>), attempts: nat,
    ) -> bool {
        let (prefix, log) = evidence;
        &&& self.ordered_prefix(head, prefix) && recorded_losses(prefix.0, log)
        &&& prefix.1.is_some() ==> {
            let last = prefix.1.unwrap().1;
            &&& last.value().counted()
            &&& last.key() == last.value().revision
        }
        &&& retries(prefix) == attempts
        &&& retries(prefix) <= {
                let selector = if prefix.0.len() == 0 { 0nat } else {
                    let last = (prefix.0.len() - 1) as nat;
                    (edits_to(log, prefix.0[last].1.key()) - edits_to(log, prefix.0[0nat].0.key())) as nat
                };
                let bitmap = if prefix.1.is_some() {
                    let (first, last, _) = prefix.1.unwrap();
                    first.value().occupied.len() + 2 * last.value().new_claims(first.value()).len()
                } else { 0nat };
                selector + bitmap
            }
    }

    /// The bound holds for every finite prefix, including a caller that
    /// never gets another turn. Each bitmap claim permits at most a reserve
    /// and a return. A return can also come from the starting inventory.
    pub(in crate::pool::banked_lifo) proof fn count_delays(
        tracked &self, tracked head: &LifoHead, tracked prefix: &Flights, tracked credit: OpenInvariantCredit,
    ) -> (log: Map<nat, CohortMessage>)
        requires
            self.free_records.wf(), head.fast.tagged.wf(), self.ordered_prefix(head, *prefix),
        ensures
            recorded_losses(prefix.0, log),
            self.bounds_delays(head, (*prefix, log), retries(*prefix)),
        opens_invariants [head.fast.tagged.namespace()]
    {
        let tracked pair = self.sample_delays(head, prefix, credit);
        pair.0@.0
    }

    /// One admission attempt may precede the attempts counted by the
    /// two disjoint delay histories. One visit pays for either path.
    pub(in crate::pool::banked_lifo) proof fn visit_prefix(
        tracked &self, tracked cursor: &mut RecordCounter, tracked prefix: &Flights,
        tracked observed: &slot_actors::observations,
    ) -> (tracked grants: (RiseGrant, RiseGrant))
        requires
            old(cursor).valid(self.slot_actor_id()), observed.instance_id() == self.slot_actor_id(),
            old(cursor).visits() <= retries(*prefix) + 1,
            retries(*prefix) <= attempt_limit(self.slot_actor_capacity(), observed.element().0.len()),
        ensures
            final(cursor).valid(self.slot_actor_id()), final(cursor).index() == old(cursor).index(),
            final(cursor).used() == old(cursor).used(), final(cursor).visits() == old(cursor).visits() + 1,
            grants.0.instance_id() == self.slot_actor_id(), grants.0.count() == 1,
            grants.1.instance_id() == self.slot_actor_id(), grants.1.count() == 1,
    {
        cursor.visit(self.slot_actor_catalog(), observed)
    }

    /// Fund the pin for this retry from the actual delay history. The same
    /// roster sample covers one proposal if revalidation finds work.
    pub(in crate::pool::banked_lifo) proof fn retained_visit(
        tracked &self, tracked head: &LifoHead, tracked cursor: &mut RecordCounter,
        tracked prefix: &Flights, tracked credit: OpenInvariantCredit, tracked inventory_credit: OpenInvariantCredit,
    ) -> (tracked grant: (slot_actors::observations, RiseGrant, RiseGrant))
        requires
            self.record_allocation_shape(), head.fast.tagged.wf(), self.ordered_prefix(head, *prefix),
            head.fast.tagged.actor_registration().0 == self.slot_actor_id(),
            head.fast.tagged.capacity() == self.slot_actor_capacity(),
            old(cursor).valid(self.slot_actor_id()), old(cursor).used() <= prefix.0.len() + 1,
            old(cursor).visits() <= retries(*prefix) + 1,
        ensures
            grant.0.instance_id() == self.slot_actor_id(),
            final(cursor).valid(self.slot_actor_id()), final(cursor).index() == old(cursor).index(),
            final(cursor).used() == old(cursor).used(), final(cursor).visits() == old(cursor).visits() + 1,
            final(cursor).used() < claim_limit(self.slot_actor_capacity(), grant.0.element().0.len()),
            grant.1.instance_id() == self.slot_actor_id(), grant.1.count() == 1,
            grant.2.instance_id() == self.slot_actor_id(), grant.2.count() == 1,
        opens_invariants [head.fast.tagged.namespace(), self.free_records.inventory_namespace()]
    {
        let tracked sample = self.retained_prefix(head, prefix, credit, inventory_credit);
        let tracked (pin, birth) = self.visit_prefix(cursor, prefix, &sample.1);
        (sample.1, pin, birth)
    }

    pub(in crate::pool::banked_lifo) proof fn retained_prefix(
        tracked &self, tracked head: &LifoHead, tracked prefix: &Flights,
        tracked credit: OpenInvariantCredit, tracked inventory_credit: OpenInvariantCredit,
    ) -> (tracked sample: (Ghost<TransferCounts>, slot_actors::observations))
        requires
            self.record_allocation_shape(), head.fast.tagged.wf(), self.ordered_prefix(head, *prefix),
            head.fast.tagged.actor_registration().0 == self.slot_actor_id(),
            head.fast.tagged.capacity() == self.slot_actor_capacity(),
        ensures
            sample.1.instance_id() == self.slot_actor_id(),
            prefix.0.len() <= 5 * self.slot_actor_capacity() + 1 + 4 * sample.1.element().0.len(),
            sample.1.element().0.len() == sample.0@.entered,
            sample.0@.bounded(), retries(*prefix) <= attempt_limit(self.slot_actor_capacity(), sample.0@.entered),
        opens_invariants [head.fast.tagged.namespace(), self.free_records.inventory_namespace()]
    {
        let tracked paid = self.funded_delays(head, prefix, credit, inventory_credit);
        (Ghost(paid.0@.1), paid.1)
    }

    /// Observe the roster again under the record inventory guard if a
    /// scan failed. The later entry count bounds both disjoint prefixes.
    pub(in crate::pool::banked_lifo) proof fn funded_delays(
        tracked &self, tracked head: &LifoHead, tracked prefix: &Flights,
        tracked credit: OpenInvariantCredit, tracked inventory_credit: OpenInvariantCredit,
    ) -> (tracked pair: (Ghost<(Map<nat, CohortMessage>, TransferCounts)>, slot_actors::observations))
        requires
            self.record_allocation_shape(), head.fast.tagged.wf(), self.ordered_prefix(head, *prefix),
            head.fast.tagged.actor_registration().0 == self.slot_actor_id(),
            head.fast.tagged.capacity() == self.slot_actor_capacity(),
        ensures
            self.bounds_delays(head, (*prefix, pair.0@.0), retries(*prefix)),
            charged_roots(prefix.0, pair.0@.0, pair.0@.1, head.fast.tagged.capacity() as nat),
            pair.1.instance_id() == self.slot_actor_id(),
            prefix.0.len() <= 5 * self.slot_actor_capacity() + 1 + 4 * pair.1.element().0.len(),
            pair.1.element().0.len() == pair.0@.1.entered,
            retries(*prefix) <= attempt_limit(self.slot_actor_capacity(), pair.0@.1.entered),
        opens_invariants [head.fast.tagged.namespace(), self.free_records.inventory_namespace()]
    {
        let tracked sample = self.sample_delays(head, prefix, credit);
        let (log, counts) = sample.0@;
        assert(prefix.0.len() <= 5 * self.slot_actor_capacity() + 1 + 4 * counts.entered);
        if prefix.1.is_some() {
            let tracked interval = prefix.1.tracked_borrow();
            let tracked (Ghost(latest), observation) = self.free_records.inventory().funded_sample(
                inventory_credit, &interval.1, self.slot_actor_catalog(), &sample.1,
            );
            assert(charged_roots(prefix.0, log, latest, head.fast.tagged.capacity() as nat));
            assert(retries(*prefix) <= attempt_limit(self.slot_actor_capacity(), latest.entered));
            latest.rank(self.slot_actor_capacity(), retries(*prefix) + 1);
            (Ghost((log, latest)), observation)
        } else {
            counts.rank(self.slot_actor_capacity(), retries(*prefix) + 1);
            sample
        }
    }

    pub(in crate::pool::banked_lifo) proof fn sample_delays(
        tracked &self, tracked head: &LifoHead, tracked prefix: &Flights, tracked credit: OpenInvariantCredit,
    ) -> (tracked pair: (Ghost<(Map<nat, CohortMessage>, TransferCounts)>, slot_actors::observations))
        requires
            self.free_records.wf(), head.fast.tagged.wf(), self.ordered_prefix(head, *prefix),
        ensures
            self.bounds_delays(head, (*prefix, pair.0@.0), retries(*prefix)),
            charged_roots(prefix.0, pair.0@.0, pair.0@.1, head.fast.tagged.capacity() as nat),
            pair.1.instance_id() == head.fast.tagged.actor_registration().0,
            pair.1.element().0.len() == pair.0@.1.entered,
            pair.1.element().3 * (head.fast.tagged.capacity() as nat) == pair.0@.1.startup,
            prefix.0.len() <= 5 * head.fast.tagged.capacity() + 1 + 4 * pair.1.element().0.len(),
        opens_invariants [head.fast.tagged.namespace()]
    {
        let tracked read = head.fast.tagged.record_losses(&prefix.0, credit);
        let (log, high, counts) = read.0@;
        if prefix.0.len() > 0 {
            let i = (prefix.0.len() - 1) as nat;
            count_interval(prefix.0, log, i);
            let last = prefix.0[i].1.key();
            assert(prefix.0.dom().contains(i));
            assert(log.get(last) == Some(prefix.0[i].1.value()));
            assert(log.dom().contains(last));
            count_edits(log, last, high);
        }
        if prefix.1.is_some() {
            let tracked pair = prefix.1.tracked_borrow();
            self.free_records.inventory().count_changes(&pair.0, &pair.1);
        }
        (Ghost((log, counts)), read.1)
    }
}

/// A worker can lose repeatedly, but its ordered loss intervals cannot
/// charge the same physical change twice.
pub(in crate::pool::banked_lifo) open spec fn charged_roots(
    losses: Map<nat, AdmissionLoss>, log: Map<nat, CohortMessage>, counts: TransferCounts, capacity: nat,
) -> bool {
    let n = losses.len();
    &&& counts.bounded() && counts.startup <= capacity
    &&& n > 0 ==> {
        let last = losses[(n-1) as nat].1.key();
        let first = losses[0nat].0.key();
        &&& n + edits_to(log, first) <= edits_to(log, last)
        &&& edits_to(log, last) <= capacity + 1 + 4 * (counts.startup + counts.entered)
    }
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) proof fn previous_delay<'a>(
        &self, head: &LifoHead, tracked prefix: &'a Flights,
    ) -> (tracked prior: (Option<&'a CohortRoots::messages>, Option<&'a bitmap_inventory::samples>))
        requires self.ordered_prefix(head, *prefix),
        ensures
            prior.0.is_some() == (prefix.0.len() > 0),
            prior.0.is_some() ==> *prior.0.unwrap() == prefix.0[(prefix.0.len()-1) as nat].1
                && prior.0.unwrap().instance_id() == head.fast.tagged.record_log_id(),
            prior.1.is_some() == prefix.1.is_some(),
            prior.1.is_some() ==> *prior.1.unwrap() == prefix.1.unwrap().1
                && prior.1.unwrap().instance_id() == self.free_records.inventory_id(),
    {
        let n = prefix.0.len();
        let tracked root = if n > 0 {
            assert(prefix.0.dom().contains((n - 1) as nat));
            Some(&prefix.0.tracked_borrow((n - 1) as nat).1)
        } else { None };
        let tracked bitmap = if prefix.1.is_some() {
            Some(&prefix.1.tracked_borrow().1)
        } else { None };
        (root, bitmap)
    }

    pub(in crate::pool::banked_lifo) proof fn selector_delay(
        &self, head: &LifoHead, prefix: Flights, tracked earlier: &CohortRoots::messages,
        tracked later: &CohortRoots::messages, point: AtomicPointsTo<u64>,
    ) -> (tracked delay: Delay)
        requires
            earlier.instance_id() == head.fast.tagged.record_log_id(),
            later.instance_id() == earlier.instance_id(),
            prefix.0.len() > 0 ==> prefix.0[(prefix.0.len()-1) as nat].1.key() < earlier.key(),
            earlier.key() < later.key(), !same_selector(earlier.value(), later.value()),
        ensures
            self.charged(head, prefix, delay), delay.0.is_some(),
            delay.0.unwrap().0 == *earlier, delay.0.unwrap().1 == *later,
    {
        reveal(BankedLifo::charged);
        (Some((earlier.clone(), later.clone(), Ghost(point), Ghost(None))), None)
    }
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) proof fn scan_delay(
        &self, head: &LifoHead, prefix: Flights, tracked earlier: &CohortRoots::messages,
        tracked miss: &crate::pool::banked_lifo::trusted::quota::MissInterval, point: AtomicPointsTo<u64>,
        census: crate::pool::banked_lifo::tagged::census::CohortCensus,
        sweep: crate::pool::banked_lifo::trusted::inventory::SweepResult,
    ) -> (tracked delay: Delay)
        requires
            earlier.instance_id() == head.fast.tagged.record_log_id(),
            prefix.0.len() > 0 ==> prefix.0[(prefix.0.len()-1) as nat].1.key() < earlier.key(),
            prefix.1.is_some() ==> prefix.1.unwrap().1.key() <= miss.1.key(),
            census.captured(*miss, sweep), census.retry_cause(&self.free_records, *earlier, sweep),
        ensures
            self.charged(head, prefix, delay),
            delay.0.is_some() ==> delay.0.unwrap().0 == *earlier && delay.0.unwrap().1 == miss.0,
            delay.1.is_some() ==> delay.1.unwrap() == (miss.1, miss.2),
    {
        reveal(BankedLifo::charged);
        if same_selector(earlier.value(), miss.0.value()) || earlier.key() == miss.0.key() {
            (None, Some((miss.1.clone(), miss.2.clone())))
        } else {
            self.selector_delay(head, prefix, earlier, &miss.0, point)
        }
    }
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) proof fn compare_delay(
        &self, tracked head: &LifoHead, prefix: Flights, tracked initial: &CohortSample,
        tracked later: &CohortRoots::messages, point: AtomicPointsTo<u64>,
        sampled: ThreadView, entered: ThreadView, returned: ThreadView, candidate: Option<Candidate>,
    ) -> (tracked delay: Delay)
        requires
            head.fast.tagged.wf(), initial.after.loc() == head.fast.tagged.cohort_loc(),
            point.loc() == head.fast.tagged.cohort_loc(),
            candidate.is_some() ==> self.reserved_candidate(candidate.unwrap()),
            initial.stored.instance_id() == head.fast.tagged.record_log_id(),
            later.instance_id() == initial.stored.instance_id(),
            prefix.0.len() > 0 ==> prefix.0[(prefix.0.len()-1) as nat].1.key() < initial.stored.key(),
            initial.after.get_timestamp(sampled).is_some(),
            initial.after.get_timestamp(sampled).unwrap() >= initial.stored.key(),
            entered.contains(sampled),
            euhedral_weak_memory::atomic_weak::load_timestamp_in_view(point, entered, returned, later.key()),
            later.value().word != initial.stored.value().word,
        ensures
            self.charged(head, prefix, delay), delay.0.is_some(),
            delay.0.unwrap().0 == initial.stored, delay.0.unwrap().1 == *later,
            delay.0.unwrap().3@ == candidate,
    {
        reveal(BankedLifo::charged);
        head.fast.tagged.later_conflicting_root(initial, later, point, sampled, entered, returned);
        (Some((initial.stored.clone(), later.clone(), Ghost(point), Ghost(candidate))), None)
    }
}

} // verus!
