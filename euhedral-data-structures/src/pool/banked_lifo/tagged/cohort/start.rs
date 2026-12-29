// verus: proven
//! Physical handoff of a frozen selector chain to cohort mode.

use super::super::super::encoding::{Encoding, FIRST_EPOCH};
use super::super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::chain::{OwnedChain, top};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::link_model::{ChainWalk, describes_links};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::tags::{
    self, CohortOrigin, CohortReady, Generations, MarkObservation,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{ChainStorage, StampLog};
#[cfg(verus_keep_ghost)]
use super::super::super::word::COHORT;
use super::super::super::word::{END, UNINITIALIZED, low_index};
use super::super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::super::{cohort_encoding, generations, tag};
#[cfg(verus_keep_ghost)]
use super::verus::{
    advance_cohort, append_cohort_record, chain_at_pair, chain_at_word, cohort_record_history,
    cohort_valid,
};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, last_is_unique, last_of};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl TaggedHead {
    proof fn take_frozen_chain(
        tracked &self, tracked stored: &mut ChainStorage::state, tracked ledger: &StampLog::ledger,
        tracked stamp: &MarkObservation, tracked trace: &ChainWalk,
        point: AtomicPointsTo<u64>, known: Generations, links: Seq<NextLink>, frozen: u64,
        before: ThreadView, result: Option<u32>,
    ) -> (tracked chain: OwnedChain)
        requires
            self.wf(),
            old(stored).instance_id() == self.chain_storage@.id(), old(stored).value().is_some(),
            ledger.instance_id() == self.history_id(),
            point.loc() == self.loc(),
            tags::valid(ledger.value(), point.hist(), last_of(point, self.invariant@.constant().1), known),
            self.observes(frozen, *stamp, before), tag(frozen) == COHORT,
            ledger.value().marks[last_of(point, self.invariant@.constant().1)].cohort_view.is_some() ==> {
                let frozen_view = ledger.value().marks[last_of(point, self.invariant@.constant().1)].cohort_view.unwrap();
                &&& old(stored).value().unwrap().valid(self.directory(), frozen_view)
                &&& old(stored).value().unwrap().attached(self.attachment(), self.actor_registration().1, frozen_view)
            },
            top(old(stored).value().unwrap().order) == point.hist().value(last_of(point, self.invariant@.constant().1)) as u32,
            trace.from_links(links, frozen as u32, before), trace.length_result(links.len(), result),
            describes_links(self.directory(), links),
            links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
        ensures
            final(stored).instance_id() == old(stored).instance_id(),
            final(stored).value().is_none(),
            chain.valid(self.directory(), before),
            chain.attached(self.attachment(), self.actor_registration().1, before),
            chain.order == old(stored).value().unwrap().order,
            chain.top_publication() == old(stored).value().unwrap().top_publication(),
            top(chain.order) == frozen as u32,
            point.hist().value(last_of(point, self.invariant@.constant().1)) == frozen,
            result == Some(chain.order.len() as u32),
            trace.slots == chain.order.push(END),
    {
        let log = ledger.value();
        let last = last_of(point, self.invariant@.constant().1);
        let (time, seen) = stamp.element();
        self.stamp_log.borrow().observed(time, seen, ledger, stamp);
        assert(point.hist().contains_timestamp(time));
        assert(time <= last);
        assert(log.marks[time].word == frozen);
        assert(log.marks[time] == log.marks[last]);
        assert(point.hist().value(last) == frozen);
        let published = seen.cohort_view.unwrap();
        assert(before.contains(published));
        let shape = stored.value().unwrap();
        shape.preserve_view(self.directory(), published, before);
        shape.preserve_attached(self.attachment(), self.actor_registration().1, published, before);
        let tracked owners = self.chain_storage.borrow().take(shape, stored);
        let tracked chain = OwnedChain { owners, order: shape.order };
        chain.bound_to_directory(self.directory(), before, self.capacity());
        trace.authenticates(&chain, links, self.directory(), before, result);
        chain
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(outcome =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(trace): Tracked<ChainWalk>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(frozen): Ghost<u64>, Ghost(walk_view): Ghost<ThreadView>, Ghost(length): Ghost<u32>,
            Ghost(encoding): Ghost<Encoding> -> created: Tracked<(CohortReady, Ghost<Option<Seq<u32>>>)>
        requires
            self.wf(), self.observes(frozen, stamp, walk_view), tag(frozen) == COHORT,
            old(vs)@.contains(walk_view),
            trace.from_links(links, frozen as u32, walk_view), trace.length_result(links.len(), Some(length)),
            describes_links(self.directory(), links), links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
            encoding.wf(), encoding.capacity() == self.capacity(),
            word == encoding.word(length, if length == 0 { (2 * self.capacity()) as usize } else { FIRST_EPOCH }),
            word != UNINITIALIZED,
        ensures
            final(vs)@.contains(old(vs)@),
            created@.0.instance_id() == self.history_id(),
            outcome.is_ok() == created@.1@.is_some(),
            outcome.is_ok() ==> created@.1@.unwrap().len() == length && top(created@.1@.unwrap()) == frozen as u32,
            outcome.is_ok() ==> trace.slots == created@.1@.unwrap().push(END),
            outcome.is_ok() ==> created@.0.element().order == created@.1@.unwrap()
                && created@.0.element().word == word,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn initialize_cohort(&self, word: u64) -> Result<u64, u64> {
        proof_decl! { let ghost initial_order; let tracked ready; }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((tagged, ((design, ledger), mut stored)), (mut point, ((mut held, mut started), mut records))), actors) = contents;
                let ghost before = point;
                let ghost caller = vs@;
                let (replaced, Ghost(step)) = self.cohort.compare_exchange(
                    UNINITIALIZED, word, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut point),
                );
                result = replaced;
                proof {
                    if replaced.is_ok() {
                        let first = self.invariant@.constant().8;
                        let last = last_of(before, first);
                        advance(before, point, first, last, UNINITIALIZED, word, step);
                        last_is_unique(point, first, last + 1);
                        super::super::turns::extend_history(before, point, first, last);
                        let selector_last = last_of(tagged, self.invariant@.constant().1);
                        let frozen_tip = ledger.value().marks[selector_last].successor;
                        let tracked chain = self.take_frozen_chain(&mut stored, &ledger, &stamp, &trace,
                            tagged, generations(design.1), links, frozen, walk_view, Some(length));
                        initial_order = Some(chain.order);
                        assert(chain.top_publication() == frozen_tip);
                        assert(top(chain.order) == ledger.value().marks[selector_last].word as u32);
                        assert(length <= self.capacity());
                        let record = if length == 0 { (2 * self.capacity()) as usize } else { FIRST_EPOCH };
                        assert(encoding.valid(length, record));
                        assert(encoding.word(length, record) == word);
                        assert(encoding.valid_word(word)) by {
                            let entry = (length, record);
                            assert(encoding.valid(entry.0, entry.1));
                            assert(encoding.word(entry.0, entry.1) == word);
                        }
                        assert(encoding == cohort_encoding(self.capacity()));
                        assert(cohort_encoding(self.capacity()).valid_word(word));
                        assert(step.store_message_view.contains(walk_view));
                        chain.preserve_view(self.directory(), walk_view, step.store_message_view);
                        chain.preserve_attached(self.attachment(), self.actor_registration().1, walk_view, step.store_message_view);
                        let origin = CohortOrigin { at: last + 1, word, count: length, order: chain.order };
                        let preceding = records.value();
                        assert(preceding.matches_word(encoding, self.record_registry(), UNINITIALIZED));
                        preceding.before_initialization(encoding, self.record_registry(), step.load_message_view);
                        assert(preceding.closure.is_none());
                        if length != 0 {
                            self.record_roots.borrow().begin_inline((top(chain.order), chain.top_publication()), &mut records);
                        }
                        records.value().record_match(encoding, self.record_registry(), word, (length, record));
                        records.value().record_budget(encoding, word, (length, record), step.store_message_view);
                        let prior = records.value();
                        let tracked _publication = self.record_roots.borrow().write_message(
                            last + 1, word, step.store_message_view, &mut records);
                        records.value().preserve_after_message(prior, encoding, self.record_registry(),
                            word, step.store_message_view);
                        assert(prior.messages == preceding.messages);
                        append_cohort_record(before, point, preceding, records.value(), last, word, step, self.inline_registration());
                        let tracked dormant = self.rooted_chain.borrow().take(held.value().unwrap(), &mut held);
                        let tracked initialized = dormant.initialize(chain, self.inline_registration(), length, step.store_message_view);
                        self.rooted_chain.borrow().put(initialized, &mut held, initialized);
                        assert(records.value().closure.is_none());
                        assert(chain_at_pair(self.invariant@.constant(), initialized, records.value(), (length, record), step.store_message_view));
                        ready = self.stamp_log.borrow().start_cohort(origin, &mut started);
                        let key = self.invariant@.constant();
                        let now = records.value();
                        assert(last_of(point, key.8) == last + 1);
                        assert(chain_at_word(key, held.value().unwrap(), now, word, step.store_message_view));
                        assert(cohort_record_history(point, now, last + 1, self.inline_registration()));
                        assert(now.registered(key.10.1));
                        assert(now.matches_word(encoding, key.10.0, word));
                        assert(now.budget_matches(encoding, word, step.store_message_view));
                        assert(now.seen(step.store_message_view));
                        assert(now.inline_tip.is_some() ==> now.inline_tip ==
                            Some((ledger.value().marks[selector_last].word as u32, frozen_tip)));
                        assert(cohort_valid(key, (point, ((held, started), records))));

                    } else {
                        initial_order = None;
                        let observed = replaced.unwrap_err();
                        assert(before.hist().contains_timestamp(step.load_timestamp));
                        assert(before.hist().value(step.load_timestamp) == observed);
                        assert(observed != UNINITIALIZED);
                        ready = self.stamp_log.borrow().observe_cohort(started.value().unwrap(), &started);
                    }
                    contents = (((tagged, ((design, ledger), stored)), (point, ((held, started), records))), actors);
                }
            });
            result
        }};
        proof_with! { |= Tracked((ready, Ghost(initial_order))) }
        result
    }

    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches readiness to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(trace): Tracked<ChainWalk>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(frozen): Ghost<u64>, Ghost(walk_view): Ghost<ThreadView> -> ready: Tracked<CohortReady>
        requires
            self.wf(), self.observes(frozen, stamp, walk_view), tag(frozen) == COHORT,
            old(vs)@.contains(walk_view),
            trace.from_links(links, frozen as u32, walk_view), trace.length_result(links.len(), None),
            describes_links(self.directory(), links), links.len() == self.capacity() < END,
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links.len(),
        ensures
            final(vs)@.contains(old(vs)@),
            ready@.instance_id() == self.history_id(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn confirm_failed_walk(&self) {
        proof_decl! { let tracked ready; }
        let observed = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((tagged, ((design, ledger), mut stored)), (mut point, mut held)), actors) = contents;
                let ghost before = point;
                let (word, Ghost(step)) = self.cohort.fetch_or(0, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                observed = word;
                proof {
                    assert(word | 0u64 == word) by (bit_vector);
                    assert(before.hist().contains_timestamp(step.load_timestamp));
                    assert(before.hist().value(step.load_timestamp) == word);
                    if word == UNINITIALIZED {
                        let tracked _chain = self.take_frozen_chain(&mut stored, &ledger, &stamp, &trace,
                            tagged, generations(design.1), links, frozen, walk_view, None);
                        assert(false);
                    }
                    let ghost preceding = held;
                    let tracked _messages = advance_cohort(self.record_roots.borrow(), self.invariant@.constant(),
                        before, &point, &mut held, preceding, word, word, step);
                    ready = self.stamp_log.borrow().observe_cohort(held.0.1.value().unwrap(), &held.0.1);
                    contents = (((tagged, ((design, ledger), stored)), (point, held)), actors);
                }
            });
            observed
        }};
        assert_ne!(observed, UNINITIALIZED);
        proof_with! { |= Tracked(ready) }
        ()
    }

    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches readiness to the unit return"
    )]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Ghost(links_ns): Ghost<int> -> ready: Tracked<CohortReady>
        requires
            self.wf(), self.observes(frozen, stamp, old(vs)@), tag(frozen) == COHORT,
            encoding.wf(), encoding.capacity() == self.capacity(), self.capacity() < END,
            describes_links(self.directory(), links@), links@.len() == self.capacity(),
            forall|slot: nat| #[trigger] self.directory().dom().contains(slot) ==> slot < links@.len(),
            forall|i: int| 0 <= i < links@.len() ==> {
                let link = #[trigger] links@[i];
                link.wf() && link.namespace() == links_ns
            },
        ensures
            final(vs)@.contains(old(vs)@),
            ready@.instance_id() == self.history_id(),
    )]
    pub(in crate::pool::banked_lifo) fn prepare_cohort(
        &self,
        encoding: &Encoding,
        links: &[NextLink],
        frozen: u64,
    ) {
        proof_decl! { let ghost prior = vs@; let tracked existing; }
        let current = {
            proof_with! { Tracked(&mut *vs) => Tracked(existing) }
            self.read_cohort()
        };
        if current != UNINITIALIZED {
            proof_decl! { let tracked ready = existing.tracked_unwrap(); }
            return {
                proof_with! { |= Tracked(ready) }
                ()
            };
        }
        let slot = low_index(frozen);
        proof_decl! { let ghost walk_view = vs@; let tracked trace; let ghost length; }
        proof! { stamp.element().1.preserve_links(prior, walk_view); }
        let initial = if slot == END {
            proof! {
                trace = ChainWalk::start(slot, links@, walk_view);
                length = 0u32;
            }
            let empty = encoding.bound(0);
            encoding.pack(0, empty)
        } else {
            proof_decl! { let tracked walked; }
            let (traversed, terminal) = {
                proof_with! { Tracked(&mut *vs), Ghost(links_ns), Ghost(walk_view) => Tracked(walked) }
                NextLink::chain_length(links, slot, links.len())
            };
            let count = if terminal == END {
                Some(traversed)
            } else {
                None
            };
            let Some(count) = count else {
                proof_decl! { let tracked ready; }
                proof_with! {
                    Tracked(&mut *vs), Tracked(stamp), Tracked(walked), Ghost(links@),
                    Ghost(frozen), Ghost(walk_view) => Tracked(ready)
                }
                self.confirm_failed_walk();
                return {
                    proof_with! { |= Tracked(ready) }
                    ()
                };
            };
            proof! { trace = walked; length = count; }
            encoding.pack(count, FIRST_EPOCH)
        };
        proof_decl! { let tracked created; }
        let _ = {
            proof_with! {
                Tracked(&mut *vs), Tracked(stamp), Tracked(trace), Ghost(links@),
                Ghost(frozen), Ghost(walk_view), Ghost(length), Ghost(*encoding) => Tracked(created)
            }
            self.initialize_cohort(initial)
        };
        proof_decl! { let tracked ready = created.0; }
        proof_with! { |= Tracked(ready) }
        ()
    }
}
