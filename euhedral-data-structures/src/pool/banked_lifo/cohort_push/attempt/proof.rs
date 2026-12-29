// verus: proven
//! One physical sample and its complete choice of push, clear or retry.

use crate::pool::banked_lifo::cohort_admission::progress::charged_roots;
use crate::pool::banked_lifo::cohort_clear_pinned::PinnedClear;
use crate::pool::banked_lifo::cohort_push::extend::ExtendedPush;
use crate::pool::banked_lifo::cohort_push::first::FirstPush;
use crate::pool::banked_lifo::dispatch::SlotCustody;
use crate::pool::banked_lifo::encoding::FIRST_EPOCH;
use crate::pool::banked_lifo::trusted::refs_model::carries_raw;
use crate::pool::banked_lifo::trusted::root_records::{CohortPin, CohortSample};
use crate::pool::banked_lifo::trusted::slot_actors::TransferCounts;
use crate::pool::banked_lifo::trusted::{ActorPhase, SlotActor};
use crate::pool::banked_lifo::{BankedLifo, LifoHead};
use core::sync::atomic::Ordering::Acquire;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PushAttempt<'a> {
    pub tracked initial: CohortSample,
    pub ghost counts: TransferCounts,
    pub ghost history: (crate::pool::banked_lifo::cohort_admission::progress::Flights,
        Map<nat, crate::pool::banked_lifo::trusted::root_records::CohortMessage>),
    pub tracked delay: Option<crate::pool::banked_lifo::cohort_admission::progress::Delay>,
    pub ghost sampled: ThreadView,
    pub ghost pair: (u32, usize),
    pub ghost pin: Option<CohortPin<'a>>,
    pub ghost checked: ThreadView,
    pub ghost first: Option<FirstPush>,
    pub ghost clear: Option<PinnedClear>,
    pub ghost extension: Option<ExtendedPush>,
    pub tracked retry: Option<SlotCustody>,
}

pub(in crate::pool::banked_lifo) type PushHistory<'a> = Seq<(ThreadView, SlotCustody, PushAttempt<'a>)>;

impl PushAttempt<'_> {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, lifo: &BankedLifo, head: &LifoHead, slot: u32, original: SlotCustody,
        entered: ThreadView, finished: ThreadView, pushed: bool,
    ) -> bool {
        &&& finished.contains(self.checked) && self.checked.contains(self.sampled) && self.sampled.contains(entered)
        &&& self.retry.is_some() == !pushed
        &&& !pushed ==> lifo.holds_slot(slot, self.retry.unwrap(), ActorPhase::Reserved(slot), finished)
            && self.retry.unwrap().0.attached_to(lifo.attachment(), slot as nat, head.actor_ordinal(), finished)
            && self.retry.unwrap().1 == original.1
        &&& charged_roots(self.history.0.0, self.history.1, self.counts, lifo.capacity() as nat)
        &&& crate::pool::banked_lifo::cohort_admission::progress::retries(self.history.0)
            <= crate::pool::banked_lifo::cohort_admission::progress::attempt_limit(lifo.capacity(), self.counts.entered)
        &&& self.sampled_head(lifo, head, original, entered)
        &&& self.revalidated(lifo, head, original, finished, pushed)
        &&& self.publication(lifo, head, slot, original, finished, pushed)
    }

    pub(in crate::pool::banked_lifo) open spec fn sampled_head(
        self, lifo: &BankedLifo, head: &LifoHead, original: SlotCustody, entered: ThreadView,
    ) -> bool {
        let (available, id) = self.pair;
        let initial = self.initial;
        let census = initial.census.unwrap();
        let expected = lifo.encoding.word(available, id);
        let empty = id == lifo.encoding.empty_id();
        let pin = self.pin.unwrap();
        let validated = pin.sample.unwrap().message;
        let matched = !empty && pin.sample.is_some() && validated.value().word == expected;
        &&& lifo.encoding.valid(available, id) && available < lifo.capacity()
        &&& initial.census.is_some() && census.root() == initial.stored && census.available().len() == available
        &&& !census.parked().dom().contains(original.1.key())
        &&& census.records().instance_id() == lifo.free_records.inventory_id()
        &&& initial.before.loc() == head.fast.tagged.cohort_loc() && initial.after.loc() == initial.before.loc()
        &&& initial.message.instance_id() == head.fast.tagged.record_log_id()
        &&& initial.message.value().word == expected && initial.message.key() == initial.event.load_timestamp
        &&& initial.stored.key() == initial.message.key() + 1 && initial.stored.value().word == expected
        &&& initial.stored.instance_id() == initial.message.instance_id()
        &&& initial.stored.value().publication == initial.message.value().publication
        &&& initial.stored.value().identity == initial.message.value().identity
        &&& !empty && id != FIRST_EPOCH ==> {
            &&& initial.stored.value().publication.is_some() && initial.stored.value().identity.is_some()
            &&& initial.stored.value().publication.unwrap().binding.key == lifo.records@[id as int].key()
        }
        &&& update_success(initial.before, initial.after, entered, self.sampled, expected, expected, Acquire, initial.event)
        &&& self.first.is_some() == empty && self.pin.is_some() == !empty
        &&& self.clear.is_some() == (matched && available == 0)
        &&& self.extension.is_some() == (matched && available > 0)
        &&& empty ==> self.checked == self.sampled && available == 0 && self.retry == self.first.unwrap().retry
    }

    pub(in crate::pool::banked_lifo) open spec fn revalidated(
        self, lifo: &BankedLifo, head: &LifoHead, original: SlotCustody,
        finished: ThreadView, pushed: bool,
    ) -> bool {
        let (available, id) = self.pair;
        let initial = self.initial;
        let expected = lifo.encoding.word(available, id);
        let empty = id == lifo.encoding.empty_id();
        let pin = self.pin.unwrap();
        let validated = pin.sample.unwrap().message;
        let matched = !empty && pin.sample.is_some() && validated.value().word == expected;
        &&& !empty ==> {
            &&& pin.push_validation(lifo, initial, self.pair, original.1, self.sampled, self.checked)
            &&& !matched ==> {
                &&& !pushed && self.checked == finished && self.retry.unwrap().0 == original.0
                &&& Some(self.retry.unwrap().2) == pin.idle
            }
        }
        &&& self.clear.is_some() ==> {
            &&& !pushed && self.retry.unwrap().0 == original.0
            &&& self.clear.unwrap().witnessed(lifo, head, expected, id, pin, original.1, None, self.checked, finished)
            &&& self.retry.unwrap().2 == self.clear.unwrap().actors.1
        }
        &&& self.extension.is_some() ==> self.extension.unwrap().retry == self.retry
    }

    pub(in crate::pool::banked_lifo) open spec fn publication(
        self, lifo: &BankedLifo, head: &LifoHead, slot: u32, original: SlotCustody,
        finished: ThreadView, pushed: bool,
    ) -> bool {
        let (available, id) = self.pair;
        let expected = lifo.encoding.word(available, id);
        let floor = &self.initial.census.unwrap().records();
        let node = &lifo.links@[slot as int];
        &&& self.first.is_some() ==> lifo.first_push_result(head, node, slot, expected, original, self.initial.stored, Some(floor),
            self.sampled, finished, pushed, self.first.unwrap())
        &&& self.extension.is_some() ==> lifo.extended_push_result(head, node, slot, expected, available, id,
            self.pin.unwrap(), original.0, original.1, floor, self.checked, finished, pushed, self.extension.unwrap())
    }
}

impl CohortPin<'_> {
    /// Project only the conflicting selector or the validating comparison.
    /// The reservation path keeps the pin and its count history intact.
    pub(super) proof fn selector_read(
        self, lifo: &BankedLifo, initial: CohortSample, pair: (u32, usize), actor: SlotActor,
        sampled: ThreadView, checked: ThreadView,
    )
        requires self.push_validation(lifo, initial, pair, actor, sampled, checked),
        ensures
            self.zero.is_some() == self.sample.is_none(),
            self.zero.is_some() ==> self.zero.unwrap().conflicts(
                initial, lifo.records@[pair.1 as int].ref_count(), initial.before.loc()),
            self.sample.is_some() ==> {
                let read = self.sample.unwrap();
                let (before, after) = self.sampled.unwrap();
                let word = read.message.value().word;
                &&& self.sampled.is_some() && before.contains(sampled)
                &&& read.message.instance_id() == initial.message.instance_id()
                &&& read.message.key() == read.event.load_timestamp
                &&& read.before.loc() == initial.before.loc()
                &&& update_success(read.before, read.after, before, after, word, word, Acquire, read.event)
            },
    {
        reveal(CohortPin::push_validation);
        ThreadView::contains_refl(sampled);
        if self.sample.is_some() && self.raw.is_some() {
            let raw = self.raw.unwrap();
            let step = raw.terminal;
            assert(raw.units.is_some());
            ThreadView::contains_strict_contains(step.returned, step.event.intermediate_thread_view);
            ThreadView::contains_trans(step.returned, step.event.intermediate_thread_view, step.entered);
            ThreadView::contains_trans(step.entered, raw.initial.returned, sampled);
            ThreadView::contains_trans(step.returned, step.entered, sampled);
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn push_validation(
        self, lifo: &BankedLifo, initial: CohortSample, pair: (u32, usize), actor: SlotActor,
        sampled: ThreadView, checked: ThreadView,
    ) -> bool {
        let pin = self;
        let (available, id) = pair;
        let expected = lifo.encoding.word(available, id);
        let validated = pin.sample.unwrap().message;
        let matched = pin.sample.is_some() && validated.value().word == expected;
        &&& pin.raw.is_some() == (id != FIRST_EPOCH)
        &&& pin.raw.is_some() ==> {
            let raw = pin.raw.unwrap();
            &&& lifo.record_at(id)
            &&& raw.witnessed(lifo.records@[id as int].ref_count(), sampled, raw.terminal.returned)
            &&& raw.count.slot_catalog().1 == lifo.capacity()
            &&& checked.contains(raw.terminal.returned)
            &&& raw.units.is_some() ==> {
                let units = raw.units.unwrap();
                &&& units.raw_actor() == Some(actor.key()) && carries_raw(units.token.multiset(), Some(actor.key()))
                &&& units.epoch_registered(lifo.free_epochs.start_id())
            }
        }
        &&& pin.zero.is_some() == (pin.raw.is_some() && pin.raw.unwrap().units.is_none())
        &&& pin.sample.is_some() == (id == FIRST_EPOCH || pin.raw.unwrap().units.is_some())
        &&& pin.sample.is_some() == pin.sampled.is_some()
        &&& pin.released.is_some() == (!matched && id != FIRST_EPOCH && pin.sample.is_some())
        &&& pin.sample.is_some() ==> {
            let read = pin.sample.unwrap();
            let (before, after) = pin.sampled.unwrap();
            let word = validated.value().word;
            &&& before == if id == FIRST_EPOCH { sampled } else { pin.raw.unwrap().terminal.returned }
            &&& checked.contains(after)
            &&& validated.instance_id() == initial.message.instance_id() && validated.key() == read.event.load_timestamp
            &&& read.before.loc() == initial.before.loc() && read.after.loc() == initial.before.loc()
            &&& update_success(read.before, read.after, before, after, word, word, Acquire, read.event)
        }
        &&& pin.pin.is_some() == (matched && id != FIRST_EPOCH)
        &&& pin.pin.is_some() ==> {
            let live = pin.pin.unwrap();
            let held = live.units.unwrap();
            &&& pin.raw == Some(live) && live.units.is_some()
            &&& held.acquired(live.count, checked, 1) && held.raw_actor() == Some(actor.key())
            &&& validated.value().identity == Some((held.publication.instance_id(), held.birth))
            &&& validated.value().publication == Some(held.publication.value())
        }
        &&& !matched ==> {
            if pin.sample.is_none() {
                &&& pin.zero.is_some() && pin.zero.unwrap().zero == pin.raw.unwrap().terminal
                &&& pin.zero.unwrap().conflicts(initial, lifo.records@[id as int].ref_count(), initial.before.loc())
            } else {
                &&& validated.value().word != expected
                &&& pin.released.is_some() ==> {
                    let (dec, returned) = pin.released.unwrap();
                    let held = pin.raw.unwrap().units.unwrap();
                    &&& pin.raw.is_some() && pin.raw.unwrap().units.is_some()
                    &&& dec.subject == ((held.publication.instance_id(), held.birth), held.publication.value())
                    &&& dec.witnessed(lifo.records@[id as int].ref_count(), 1, pin.sampled.unwrap().1)
                    &&& returned.is_some() == (dec.before == 1)
                    &&& dec.before >= 1 && checked.contains(dec.view)
                    &&& if returned.is_some() {
                        let (bit, entered) = returned.unwrap();
                        &&& bit.occupation == dec.subject.1.binding.occupation && entered.contains(dec.view)
                        &&& lifo.free_records.released(id, bit, entered, checked)
                    } else { checked == dec.view }
                }
            }
        }
    }
}

} // verus!
