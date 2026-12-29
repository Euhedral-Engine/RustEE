// verus: proven
//! Reading the cohort and its available actors before a push.

#[cfg(verus_keep_ghost)]
use super::super::cohort_admission::progress::Flights;
#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::tagged::census::CensusSource;
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::CohortSample;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, RosterInvariant, SlotActor};
#[cfg(verus_keep_ghost)]
use super::super::word::UNINITIALIZED;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::Acquire;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::update_success;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(roster): Tracked<&RosterInvariant>,
            Tracked(actor): Tracked<&SlotActor>, Ghost(slot): Ghost<u32>, Ghost(link_ns): Ghost<int>, Tracked(prefix): Tracked<&Flights>
            -> sample: Tracked<CohortSample>
        requires
            self.ordered_prefix(head, *prefix),
            head.uses(self, link_ns), head.record_operations_ready(self, *ready),
            self.storage_ready(*ready), head.census_ready(self, *roster),
            cohort.instance_id() == head.fast.tagged.history_id(),
            actor.instance_id() == self.slot_actor_id(), actor.value() == ActorPhase::Reserved(slot),
        ensures
            final(view)@.contains(old(view)@),
            ({
                let (word, available, id) = result;
                let tagged = head.fast.tagged;
                let census = sample@.census.unwrap();
                let message = sample@.message;
                let stored = sample@.stored;
                &&& word != UNINITIALIZED && self.encoding.valid(available, id)
                &&& word == self.encoding.word(available, id)
                &&& (id == self.encoding.empty_id()) == (word == self.encoding.word(0, self.encoding.empty_id()))
                &&& available < self.capacity()
                &&& prefix.0.len() > 0 ==> prefix.0[(prefix.0.len()-1) as nat].1.key() < stored.key()
                &&& prefix.1.is_some() ==> prefix.1.unwrap().1.key() <= census.records().key()
                &&& sample@.after.get_timestamp(final(view)@).is_some()
                &&& sample@.after.get_timestamp(final(view)@).unwrap() >= stored.key()
                &&& sample@.census.is_some() && census.root() == stored
                &&& census.head() == (self.slot_actor_id(), tagged.actor_registration().1, tagged.history_id())
                &&& census.available().len() == available && !census.parked().dom().contains(actor.key())
                &&& census.records().instance_id() == self.free_records.inventory_id()
                &&& census.epochs().instance_id() == self.free_epochs.inventory_id()
                &&& sample@.before.loc() == tagged.cohort_loc() && sample@.after.loc() == tagged.cohort_loc()
                &&& sample@.before.hist().is_max_timestamp(sample@.event.load_timestamp)
                &&& sample@.after.hist().is_max_timestamp(sample@.event.load_timestamp + 1)
                &&& update_success(sample@.before, sample@.after, old(view)@, final(view)@, word, word, Acquire, sample@.event)
                &&& message.instance_id() == tagged.record_log_id() && message.key() == sample@.event.load_timestamp
                &&& message.value().word == word && message.value().view == sample@.event.load_message_view
                &&& stored.instance_id() == tagged.record_log_id() && stored.key() == message.key() + 1
                &&& stored.value().word == word && stored.value().view == sample@.event.store_message_view
                &&& id == self.encoding.empty_id() ==> stored.value().identity.is_none()
                &&& stored.value().identity == message.value().identity && stored.value().publication == message.value().publication
                &&& id != FIRST_EPOCH && id != self.encoding.empty_id() ==> {
                    &&& self.record_at(id) && stored.value().identity.is_some()
                    &&& stored.value().publication.is_some()
                    &&& stored.value().publication.unwrap().binding.key == self.records@[id as int].key()
                    &&& final(view)@.contains(stored.value().publication.unwrap().view)
                    &&& self.records@[id as int].ref_count().namespace() != tagged.namespace()
                }
            }),
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn sample_push(&self, head: &LifoHead) -> (u64, u32, usize) {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            self.record_allocation_range(*ready);
            let tracked source = self.push_source(head, *ready, roster, Some(actor), link_ns, view@);
            let tracked prior = self.previous_delay(head, prefix);
            let tracked source = CensusSource { floor: prior.1, ..source };
            let tracked sampled;
        }
        let word = {
            proof_with! { Tracked(&mut *view), Tracked(cohort), Tracked(prior.0), Tracked(None),
            Ghost(arbitrary()), Tracked(Some(source)), Tracked(&mut None), Tracked(None) => Tracked(sampled) }
            head.fast.tagged.current()
        };
        let (available, id) = self.encoding.unpack(word);
        proof! {
            let tagged = head.fast.tagged;
            let key = (self.slot_actor_id(), tagged.actor_registration().1, tagged.history_id());
            let pair = choose|pair: (u32, usize)| self.encoding.valid(pair.0, pair.1)
                && #[trigger] self.encoding.word(pair.0, pair.1) == word
                && sampled.census.unwrap().at(source, key, self.capacity(), pair.0, sampled.stored);
            self.encoding.same_word(pair, (available, id));
            if word == self.encoding.word(0, self.encoding.empty_id()) {
                self.encoding.same_word((available, id), (0, self.encoding.empty_id()));
                sampled.message.value().decode(self.encoding, self.free_records.start_id(), (available, id));
            }
            if id != FIRST_EPOCH && id != self.encoding.empty_id() {
                assert(self.encoding.record_id(id));
                self.project_record_at(id);
                self.record_startup_namespaces(*ready, id);
                let message = sampled.message.value();
                message.decode(self.encoding, self.free_records.start_id(), (available, id));
                ThreadView::contains_trans(view@, message.view, message.publication.unwrap().view);
            }
        }
        proof_with! { |= Tracked(sampled) }
        (word, available, id)
    }
}
