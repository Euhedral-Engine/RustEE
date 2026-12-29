// verus: proven
//! Progress after an unsuccessful bounded epoch scan.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::free_ids::{FreeIds, ceil_words};
use crate::pool::banked_lifo::trusted::epoch_charges::epoch_charges;
use crate::pool::banked_lifo::trusted::inventory::{Revision, WordObservation, bitmap_inventory};
use crate::pool::banked_lifo::trusted::slot_actors::{TransferCounts, claim_limit};
use crate::pool::banked_lifo::trusted::startup::{BankedReady, EpochAllocation};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn epoch_paid(
        &self, misses: nat, counts: Option<TransferCounts>,
    ) -> bool {
        &&& counts.is_some() == (misses > 0)
        &&& counts.is_some() ==> {
            let observed = counts.unwrap();
            &&& observed.bounded()
            &&& misses <= 2 * observed.entered * claim_limit(self.capacity(), observed.entered)
        }
    }

    /// Each miss spans a fresh physical revision. The first push retains
    /// the same unspent grant through all scans until its epoch claim wins.
    pub(in crate::pool::banked_lifo) proof fn epoch_retry_bound(
        tracked &self, ready: BankedReady, misses: Seq<(WordObservation, WordObservation)>,
        entered: ThreadView, returned: ThreadView, tracked last: &bitmap_inventory::samples,
        tracked credit: OpenInvariantCredit,
    ) -> (counts: TransferCounts)
        requires
            self.epoch_storage_started(ready),
            self.epoch_retries(misses, entered, returned), misses.len() > 0,
            last.instance_id() == self.free_epochs.inventory_id(), *last == misses.last().1.snapshot,
        ensures self.epoch_paid(misses.len(), Some(counts)),
        opens_invariants [self.free_epochs.inventory_namespace()]
    {
        reveal(BankedLifo::ordered_epoch_misses);
        assert(0 < misses.len() <= last.key());
        self.epoch_allocation_range(ready);
        self.epoch_catalog(ready);
        let tracked catalog = self.slot_actor_catalog();
        let tracked observed = catalog.inspect().1.get();
        let tracked (Ghost(latest), _) = self.free_epochs.inventory().funded_sample(credit, last, catalog, &observed);
        latest.rank(self.capacity(), misses.len());
        latest
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn epoch_miss_progress(
        &self, observed: (WordObservation, WordObservation), entered: ThreadView, returned: ThreadView,
    ) -> bool {
        let (first, last) = observed;
        let bound = self.epochs@.len();
        let word = (ceil_words(bound) - 1) as nat;
        let directory = self.free_epochs.directory().1;
        &&& 0 < word < directory.len()
        &&& first.witnessed(self.free_epochs.inventory_id(), bound, self.free_epochs.locations(),
            0, directory[0].0, directory[0].1)
        &&& last.witnessed(self.free_epochs.inventory_id(), bound, self.free_epochs.locations(),
            word, directory[word as int].0, directory[word as int].1)
        &&& first.entered.contains(entered) && returned.contains(last.returned)
        &&& last.entered.contains(first.returned)
        &&& first.snapshot.key() < last.snapshot.key()
        &&& first.snapshot.value().counted() && last.snapshot.value().counted()
        &&& last.snapshot.value().includes(first.snapshot.value())
        &&& last.snapshot.value().change.is_some()
        &&& self.free_epochs.registered_change(last.snapshot.value().change.unwrap())
    }

    pub(in crate::pool::banked_lifo) open spec fn epoch_retries(
        &self, misses: Seq<(WordObservation, WordObservation)>, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        misses.len() == 0 || self.ordered_epoch_misses(misses, entered, returned)
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn ordered_epoch_misses(
        &self, misses: Seq<(WordObservation, WordObservation)>, entered: ThreadView, returned: ThreadView,
    ) -> bool {
        // Each unsuccessful sweep requires a distinct revision. Every
        // claim enables at most two changes, and each occupation already
        // present at the first observation enables only its own return.
        &&& misses.len() > 0 ==> {
            let first = misses[0].0.snapshot;
            let last = misses.last().1.snapshot;
            &&& misses.len() + first.key() <= last.key()
            &&& last.value().includes(first.value())
            &&& misses.len() <= first.value().occupied.len() + 2 * last.value().new_claims(first.value()).len()
            &&& misses.len() + 2 * first.value().births.len()
                <= first.value().occupied.len() + 2 * last.value().births.len()
        }
        &&& forall|i: int| 0 <= i < misses.len() ==> {
            let miss = misses[i];
            &&& #[trigger] self.epoch_miss_progress(misses[i], entered, returned)
            &&& i > 0 ==> misses[i - 1].1.snapshot.key() < miss.1.snapshot.key()
            &&& i > 0 ==> misses[i - 1].1.snapshot.key() <= miss.0.snapshot.key()
            &&& i > 0 ==> miss.0.snapshot.value().includes(misses[i - 1].1.snapshot.value())
        }
    }

    pub(in crate::pool::banked_lifo) proof fn append_epoch_miss(
        &self, misses: Seq<(WordObservation, WordObservation)>, entered: ThreadView,
        before: ThreadView, after: ThreadView, progress: (WordObservation, WordObservation),
    )
        requires
            self.epoch_retries(misses, entered, before), before.contains(entered), after.contains(before),
            self.epoch_miss_progress(progress, before, after),
            misses.len() > 0 ==> misses.last().1.snapshot.key() <= progress.0.snapshot.key(),
            misses.len() > 0 ==> progress.0.snapshot.value().includes(misses.last().1.snapshot.value()),
        ensures self.epoch_retries(misses.push(progress), entered, after),
    {
        reveal(BankedLifo::ordered_epoch_misses);
        reveal(BankedLifo::epoch_miss_progress);
        let extended = misses.push(progress);
        let first = extended[0].0.snapshot;
        let last = extended.last().1.snapshot;
        assert(last == progress.1.snapshot);
        if misses.len() > 0 {
            assert(extended[0] == misses[0]);
            assert(self.epoch_miss_progress(misses[0], entered, before));
            let prior = misses.last().1.snapshot.value();
            let next = progress.0.snapshot.value();
            assert(prior.includes(first.value()));
            assert forall|id: nat| id <= first.value().revision implies
                #[trigger] last.value().births.get(id) == first.value().births.get(id) by {
                assert(last.value().births.get(id) == next.births.get(id));
                assert(next.births.get(id) == prior.births.get(id));
                assert(prior.births.get(id) == first.value().births.get(id));
            }
        } else {
            assert(extended[0] == progress);
        }
        assert(last.value().includes(first.value()));
        last.value().bound_changes(first.value());
        assert(extended.len() + first.key() <= last.key());
        assert(extended.len() + 2 * first.value().births.len()
            <= first.value().occupied.len() + 2 * last.value().births.len());
        assert forall|i: int| 0 <= i < extended.len() implies {
            let miss = extended[i];
            &&& #[trigger] self.epoch_miss_progress(extended[i], entered, after)
            &&& i > 0 ==> extended[i - 1].1.snapshot.key() < miss.1.snapshot.key()
            &&& i > 0 ==> extended[i - 1].1.snapshot.key() <= miss.0.snapshot.key()
            &&& i > 0 ==> miss.0.snapshot.value().includes(extended[i - 1].1.snapshot.value())
        } by {
            if i == misses.len() {
                if i > 0 { assert(extended[i - 1] == misses.last()); }
                assert(progress.0.entered.contains(entered));
            } else {
                assert(misses[i] == extended[i]);
                assert(self.epoch_miss_progress(misses[i], entered, before));
                if i > 0 { assert(misses[i - 1] == extended[i - 1]); }
                assert(after.contains(misses[i].1.returned));
            }
        }
    }

    pub(in crate::pool::banked_lifo) proof fn resume_epoch_scan(
        tracked &self, tracked ready: &BankedReady, tracked missed: EpochAllocation,
        prior: Option<bitmap_inventory::samples>, entered: ThreadView, returned: ThreadView,
    ) -> (tracked retry: (epoch_charges::slots, bitmap_inventory::samples,
        Ghost<(WordObservation, WordObservation)>))
        requires
            self.epoch_storage_started(*ready), self.quota_layout(self.capacity()),
            missed.charge.is_some(), missed.started.is_none(),
            missed.charge.unwrap().instance_id() == self.backing_budget(),
            self.records@.len() <= missed.charge.unwrap().element() < self.epochs@.len(),
            missed.sweep.is_some() && missed.sweep.unwrap().later.is_some(),
            self.free_epochs.missed(self.epochs@.len() as usize,
                ceil_words(self.epochs@.len() as usize as nat), missed.inspected),
            self.free_epochs.completed(self.epochs@.len() as usize, missed.inspected, missed.sweep.unwrap()),
            missed.sweep.unwrap().witnessed(self.free_epochs.inventory_id(), self.epochs@.len()),
            FreeIds::scanned_in(missed.inspected, entered, returned),
            prior.is_some() ==> FreeIds::follows_floor(prior.unwrap(), missed.sweep.unwrap().first),
            prior.is_some() ==> missed.sweep.unwrap().first.snapshot.includes(prior.unwrap().value()),
        ensures
            retry.0 == missed.charge.unwrap(),
            self.epoch_miss_progress(retry.2@, entered, returned),
            retry.1.instance_id() == self.free_epochs.inventory_id(),
            retry.1.key() == retry.1.value().revision,
            retry.1.value().valid(),
            prior.is_some() ==> prior.unwrap().key() < retry.1.key(),
            prior.is_some() ==> prior.unwrap().key() <= retry.2@.0.snapshot.key(),
            prior.is_some() ==> retry.2@.0.snapshot.value().includes(prior.unwrap().value()),
            {
                let (first, last) = retry.2@;
                let bound = self.epochs@.len();
                let word = (ceil_words(bound) - 1) as nat;
                &&& first == missed.inspected[0nat] && last == missed.inspected[word]
                &&& retry.1 == last.snapshot
                &&& first.observed() == missed.sweep.unwrap().first
                &&& Revision::of(retry.1) == missed.sweep.unwrap().later.unwrap()
                &&& retry.1.value().change.is_some()
                &&& retry.1.value().change.unwrap().valid()
                &&& self.free_epochs.registered_change(retry.1.value().change.unwrap())
            },
    {
        reveal(BankedLifo::epoch_miss_progress);
        self.epoch_allocation_range(*ready);
        let bound = self.epochs@.len() as usize;
        let length = ceil_words(bound as nat);
        let last_word = (length - 1) as nat;
        assert(0 < length);
        self.free_epochs.missed_word(bound, length, missed.inspected, 0);
        self.free_epochs.missed_word(bound, length, missed.inspected, last_word);
        let tracked first = missed.inspected.tracked_borrow(0);
        let tracked last = missed.inspected.tracked_borrow(last_word);
        let sweep = missed.sweep.unwrap();
        assert(first.observed() == sweep.first && last.observed() == sweep.later.unwrap());
        assert(first.snapshot.key() < last.snapshot.key());
        self.free_epochs.inventory().count_changes(&first.snapshot, &last.snapshot);
        assert(last_word > 0);
        let tracked floor = last.snapshot.clone();
        (missed.charge.tracked_unwrap(), floor, Ghost((*first, *last)))
    }
}

} // verus!
