// verus: proven
//! Revalidating a cohort head after acquiring a record reference.

use super::{BankedLifo, LifoHead};
use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::pin::growth;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::tagged::cohort_encoding;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::active_chain::EpochRegistration;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::root_records::{
    CohortPin, CohortSample, RootDependency, RootPinSource, debt_on_head, exact_debt,
    registered_epoch, registered_publication,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::startup::BankedReady;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::{CohortRoots, RawActorRight, SlotActor};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::word::UNINITIALIZED;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_success};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(pinned =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(initial): Tracked<&CohortSample>,
            Tracked(floor): Tracked<Option<&CohortRoots::messages>>,
            Tracked(actor): Tracked<&SlotActor>,
            Tracked(raw): Tracked<RawActorRight>, Ghost(link_ns): Ghost<int>, Ghost(available): Ghost<u32>,
            Tracked(journal): Tracked<&mut growth::PopJournal>
            -> outcome: Tracked<CohortPin<'a>>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            old(journal).pending.1.is_none(), head.uses(self, link_ns),
            floor.is_some() ==> floor.unwrap().instance_id() == head.fast.tagged.record_log_id(),
            self.encoding.valid(available, id), self.encoding.word(available, id) == expected,
            id != self.encoding.empty_id(),
            cohort.instance_id() == head.fast.tagged.history_id(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            actor.instance_id() == self.slot_actor_id(), actor.value().can_pin(),
            raw.instance_id() == self.slot_actor_id(), raw.key() == actor.key(), raw.value().is_none(),
            id != FIRST_EPOCH ==> {
                &&& self.record_at(id)
                &&& self.backing_namespace() != head.fast.tagged.namespace()
                &&& self.records@[id as int].ref_count().namespace() != head.fast.tagged.namespace()
                &&& initial.stored.instance_id() == head.fast.tagged.record_log_id()
                &&& initial.stored.value().word == expected && expected != UNINITIALIZED
                &&& initial.stored.value().identity.is_some()
                &&& initial.stored.value().publication.is_some()
                &&& initial.stored.value().publication.unwrap().binding.key == self.records@[id as int].key()
                &&& old(vs)@.contains(initial.stored.value().publication.unwrap().view)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            final(journal).rows == old(journal).rows,
            final(journal).pending == (old(journal).pending.0,
                growth::observation(id, outcome@.raw)),
            growth::recorded(self, final(journal).pending.1),
            pinned ==> {
                let seen = final(journal).pending.1;
                let sample = outcome@.sample.unwrap().message.value();
                &&& seen.is_some() == (id != FIRST_EPOCH)
                &&& seen.is_some() ==> {
                    let pin = seen.unwrap();
                    &&& pin.0 == id && pin.4 == Some(true)
                    &&& pin.5 == Some((sample.identity.unwrap(), sample.publication.unwrap()))
                }
            },
            outcome@.raw.is_some() == (id != FIRST_EPOCH),
            outcome@.raw.is_some() ==> {
                let loaded = outcome@.raw.unwrap();
                &&& loaded.witnessed(self.records@[id as int].ref_count(), old(vs)@, loaded.terminal.returned)
                &&& final(vs)@.contains(loaded.terminal.returned)
                &&& loaded.units.is_some() ==> {
                    let units = loaded.units.unwrap();
                    &&& carries_raw(units.token.multiset(), Some(actor.key()))
                    &&& units.epoch_registered(self.free_epochs.start_id())
                }
            },
            outcome@.zero.is_some() == (outcome@.raw.is_some() && outcome@.raw.unwrap().units.is_none()),
            outcome@.zero.is_some() ==> {
                let evidence = outcome@.zero.unwrap();
                &&& evidence.conflicts(*initial, self.records@[id as int].ref_count(), head.fast.tagged.cohort_loc())
                &&& evidence.zero == outcome@.raw.unwrap().terminal
            },
            outcome@.pin.is_some() == (pinned && id != FIRST_EPOCH),
            outcome@.pin.is_some() ==> {
                let pin = outcome@.pin.unwrap();
                let units = pin.units.unwrap();
                let sample = outcome@.sample.unwrap();
                &&& Some(pin) == outcome@.raw && pin.units.is_some()
                &&& units.acquired(pin.count, final(vs)@, 1)
                &&& units.epoch_registered(self.free_epochs.start_id())
                &&& carries_raw(units.token.multiset(), Some(actor.key()))
                &&& sample.message.value().identity == Some((units.publication.instance_id(), units.birth))
                &&& sample.message.value().publication == Some(units.publication.value())
            },
            outcome@.sample.is_some() == (id == FIRST_EPOCH || outcome@.raw.unwrap().units.is_some()),
            outcome@.sample.is_some() == outcome@.sampled.is_some(),
            pinned == (outcome@.sample.is_some() && outcome@.sample.unwrap().message.value().word == expected),
            outcome@.sample.is_some() ==> {
                let sample = outcome@.sample.unwrap();
                let (entered, returned) = outcome@.sampled.unwrap();
                let word = sample.message.value().word;
                &&& entered == if outcome@.raw.is_some() { outcome@.raw.unwrap().terminal.returned } else { old(vs)@ }
                &&& final(vs)@.contains(returned)
                &&& sample.before.loc() == head.fast.tagged.cohort_loc()
                &&& sample.after.loc() == head.fast.tagged.cohort_loc()
                &&& sample.event.success_order == Ordering::Acquire
                &&& sample.event.failure_order.is_none() && sample.event.weak.is_none()
                &&& sample.before.hist().is_max_timestamp(sample.event.load_timestamp)
                &&& sample.after.hist().is_max_timestamp(sample.event.load_timestamp + 1)
                &&& update_success(sample.before, sample.after, entered, returned, word, word, Ordering::Acquire, sample.event)
                &&& sample.message.instance_id() == head.fast.tagged.record_log_id()
                &&& sample.message.key() == sample.event.load_timestamp
                &&& sample.message.value().view == sample.event.load_message_view
                &&& sample.message.value().decoded(cohort_encoding(self.capacity()), head.fast.tagged.record_registry())
                &&& sample.message.value().decoded_tip(cohort_encoding(self.capacity()), (self.link_directory(), self.capacity()))
                &&& sample.message.value().decoded_closure(cohort_encoding(self.capacity()), head.fast.tagged.inline_registration())
                &&& final(vs)@.contains(sample.message.value().view)
                &&& sample.message.value().publication.is_some() ==> {
                    let publication = sample.message.value().publication.unwrap();
                    &&& registered_publication(publication, self.free_records.keys())
                    &&& registered_epoch(publication, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& EpochRegistration::described_by(publication)
                }
                &&& sample.message.value().describes_debt(head.fast.tagged.cohort_loc())
                &&& exact_debt(sample.debt, sample.message.value(), self.debt_id())
                &&& sample.debt.is_some() ==> debt_on_head(sample.debt.unwrap().value(),
                    cohort_encoding(self.capacity()), self.free_records.keys(), self.backing_id(),
                    self.free_epochs.keys(), head.fast.tagged.inline_registration())
                &&& sample.departed.is_some() == (floor.is_some()
                    && floor.unwrap().value().rooted_epoch(head.fast.tagged.inline_registration()).is_some()
                    && floor.unwrap().value().rooted_epoch(head.fast.tagged.inline_registration())
                        != sample.message.value().rooted_epoch(head.fast.tagged.inline_registration()))
                &&& sample.departed.is_some() ==> sample.departed.unwrap().witnessed(
                    *floor.unwrap(), sample.message, head.fast.tagged.inline_registration(), sample.before, returned)
            },
            outcome@.idle.is_some() == !outcome@.pin.is_some(),
            outcome@.idle.is_some() ==> {
                let right = outcome@.idle.unwrap();
                &&& right.instance_id() == self.slot_actor_id() && right.key() == actor.key() && right.value().is_none()
            },
            (id == FIRST_EPOCH || !outcome@.raw.unwrap().units.is_some()) ==> outcome@.idle == Some(raw),
            outcome@.released.is_some() == (id != FIRST_EPOCH && outcome@.raw.unwrap().units.is_some() && !pinned),
            outcome@.released.is_some() ==> {
                let released = outcome@.released.unwrap();
                let previous = outcome@.raw.unwrap().units.unwrap();
                &&& outcome@.raw.is_some() && outcome@.raw.unwrap().units.is_some()
                &&& released.0.subject == ((previous.publication.instance_id(), previous.birth), previous.publication.value())
                &&& released.0.witnessed(self.records@[id as int].ref_count(), 1, outcome@.sampled.unwrap().1)
                &&& released.0.before >= 1 && final(vs)@.contains(released.0.view)
                &&& if released.1.is_some() {
                    let (bit, returned) = released.1.unwrap();
                    &&& bit.occupation == released.0.subject.1.binding.occupation
                    &&& returned.contains(released.0.view)
                    &&& self.free_records.released(id, bit, returned, final(vs)@)
                } else { final(vs)@ == released.0.view }
                &&& released.1.is_some() == (released.0.before == 1)
            },
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof receipt borrows the physical record counter"
    )]
    pub(in crate::pool::banked_lifo) fn pin<'a>(
        &'a self,
        head: &LifoHead,
        expected: u64,
        id: usize,
    ) -> bool {
        proof_decl! { reveal(growth::observation); let ghost invoked = vs@; }
        if id == FIRST_EPOCH {
            proof_decl! { let tracked sample; let ghost entered = vs@; }
            let observed = {
                proof_with! { Tracked(vs), Tracked(cohort), Tracked(floor), Tracked(None), Ghost((available, id)), Tracked(None), Tracked(&mut None), Tracked(None) => Tracked(sample) }
                head.fast.tagged.current()
            };
            proof_decl! {
                let tracked outcome = CohortPin { pin: None, sample: Some(sample), sampled: Some((entered, vs@)), idle: Some(raw), raw: None, released: None, zero: None };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                observed == expected
            };
        }
        proof_decl! {
            self.project_record_at(id);
            let tracked source = RootPinSource {
                head: &head.fast.tagged, initial, backing: self.allocator_backing(), pair: (available, id),
            };
            let tracked acquired;
        }
        let acquired_pin = {
            proof_with! { Tracked(rise), Tracked(&mut *vs), Tracked(actor), Tracked(raw), Tracked(&source) => Tracked(acquired) }
            self.try_pin_record(id)
        };
        proof_decl! {
            let tracked (pin, idle, zero) = acquired;
            let ghost attempted = pin;
            journal.pinned(id, pin);
            let ghost observation = growth::snapshot(self, id, Some(attempted), invoked);
        }
        if !acquired_pin {
            return {
                proof_decl! {
                    let tracked outcome = CohortPin { pin: None, sample: None, sampled: None, idle, raw: Some(attempted), released: None, zero };
                }
                proof_with! { |= Tracked(outcome) }
                false
            };
        }
        proof_decl! {
            let tracked dependency = RootDependency::raw(pin.count, pin.units.tracked_borrow(), 1);
            let ghost tagged = &head.fast.tagged;
            let ghost bound = cohort_encoding(tagged.capacity());
            assert(tagged.capacity() == self.capacity());
            assert(bound == self.encoding);
            assert(bound.valid(available, id) && bound.record_id(id));
            assert(self.backing@.constant().1 == tagged.backing_id());
            assert(self.backing@.namespace() != tagged.namespace());
            assert(pin.count.namespace() != tagged.namespace() && pin.count.namespace() != self.backing@.namespace());
            assert(pin.count.backing_id() == tagged.backing_id());
            assert(tagged.registered_records().dom().contains(id as nat));
            assert(tagged.registered_records()[id as nat] == pin.count.key());
            assert(dependency.acquired(tagged.record_registry(), id, vs@));
            let tracked sample;
            let ghost entered = vs@;
        }
        let observed = {
            proof_with! {
                Tracked(&mut *vs), Tracked(cohort), Tracked(floor), Tracked(Some((self.backing.borrow(), dependency))),
                Ghost((available, id)), Tracked(None), Tracked(&mut None), Tracked(None) => Tracked(sample)
            }
            head.fast.tagged.current()
        };
        proof_decl! { let ghost sampled = Some((entered, vs@)); }
        if observed == expected {
            return {
                proof_decl! {
                    let tracked outcome = CohortPin { pin: Some(pin), sample: Some(sample), sampled, idle: None,
                        raw: Some(attempted), released: None, zero: None };
                }
                proof_with! { |= Tracked(outcome) }
                true
            };
        }
        proof_decl! {
            let tracked epochs = ready.borrow_epochs();
            let tracked records = ready.borrow_records();
            self.epoch_allocation_range(*ready);
            self.published_epoch_at(ready, pin.units.tracked_borrow());
            let tracked released;
        }
        proof_with! {
            Tracked(vs), Tracked(pin.units), Tracked(records), Tracked(epochs), Ghost(Some(actor.key())), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released)
        }
        self.release_record(id, 1);
        proof_decl! {
            let tracked outcome = CohortPin { pin: None, sample: Some(sample), sampled, idle: released.1,
                raw: Some(attempted), released: Some((released.0@.0.unwrap(), released.0@.1)), zero: None };
        }
        proof_with! { |= Tracked(outcome) }
        false
    }
}
