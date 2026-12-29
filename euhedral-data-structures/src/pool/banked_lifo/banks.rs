// verus: proven
//! Guarded fast-head access and rollover.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(super) use proof::verus::{counts, intervals, readers, selectors, turns};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

use super::fast::FastHead;
use super::gate::BankReader;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::link::valid_successor;
#[cfg(verus_keep_ghost)]
use super::tagged::{bank_of, in_range, tag};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{ChainEdit, ChainEditResult, OwnedChain, owns_write, top};
#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::{Closure, SwitchAttempt, all_settled, push_settled, within_call};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{LinkOwner, SeenLink, TaggedPop};
#[cfg(verus_keep_ghost)]
use super::trusted::slot_actors::{HeadActors, RosterAccess, RosterInvariant, actors_accounted};
#[cfg(verus_keep_ghost)]
use super::trusted::tagged_actors::{
    SlotActors, TaggedActorEdit, TaggedActorEffect, reserved, returning,
};
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{DependentRead, LatestSample, MarkObservation, TaggedMutation};
#[cfg(verus_keep_ghost)]
use super::trusted::{ActorPhase, create_open_invariant_credit};
use super::word::{CLOSED, COHORT, END, FROZEN, MAX_READERS, low_index};

verus! {

broadcast use group_thread_view_axioms;

impl FastHead {
    pub(super) open spec fn uses_link(&self, link: &NextLink, index: u32) -> bool {
        &&& link.wf()
        &&& link.capacity() == self.capacity()
        &&& self.tagged.directory().dom().contains(index as nat)
        &&& self.tagged.directory()[index as nat] == (link.loc(), link.history_id())
    }

    pub(super) open spec fn uses_links(&self, links: Seq<NextLink>, ns: int) -> bool {
        &&& links.len() == self.capacity()
        &&& forall|i: int| 0 <= i < links.len() ==> {
            let link = #[trigger] links[i];
            &&& link.wf()
            &&& link.namespace() == ns
            &&& link.capacity() == self.capacity()
            &&& self.tagged.directory().dom().contains(i as nat)
            &&& self.tagged.directory()[i as nat] == (link.loc(), link.history_id())
        }
    }
}

} // verus!

#[verus_verify]
impl FastHead {
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(prior): Ghost<readers::Prefix>, Ghost(earlier): Ghost<counts::Failures>,
            Tracked(ledger): Tracked<&mut counts::Ledger>, Tracked(previous): Tracked<Option<MarkObservation>>,
            Tracked(counter): Tracked<&mut turns::Counter>
            -> receipt: Tracked<(MarkObservation, Ghost<Seq<SwitchAttempt>>, Ghost<readers::Readers>, Ghost<counts::Failures>)>
        requires
            old(counter).source() == Some(self.tagged.actor_registration().0),
            old(counter).visits() == old(counter).switches.len() + prior.len() + old(ledger).closed,
            old(counter).switches.len() + prior.len() + old(ledger).closed <= turns::floor(previous),
            previous.is_some() ==> self.tagged.selected(previous.unwrap().element().1.word, previous.unwrap(), old(vs)@),
            old(ledger).explains(earlier), old(ledger).covers((prior, None)),
            self.failures(earlier), counts::seen(earlier, old(vs)@),
            self.wf(), self.reader_prefix(prior), readers::observed(self.tagged.loc(), old(vs)@, readers::minimum(prior)),
        ensures
            final(counter).source() == Some(self.tagged.actor_registration().0),
            final(counter).visits() == final(counter).switches.len() + final(ledger).visits + final(ledger).closed,
            final(counter).switches == old(counter).switches + receipt@.1@,
            final(counter).misses == old(counter).misses,
            turns::floor(previous) + receipt@.1@.len() + receipt@.2@.0.len() + final(ledger).closed
                <= turns::rank(receipt@.0.element().1) + prior.len() + old(ledger).closed,
            final(ledger).explains(receipt@.3@), final(ledger).covers(receipt@.2@),
            self.failures(receipt@.3@), counts::seen(receipt@.3@, final(vs)@),
            self.readers(receipt@.2@), receipt@.2@.1.is_some() == out.is_ok(),
            readers::minimum(receipt@.2@.0) <= receipt@.0.element().0,
            prior.is_prefix_of(receipt@.2@.0), counts::retained_prefix(earlier, receipt@.3@),
            final(vs)@.contains(old(vs)@),
            all_settled(receipt@.1@, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc()),
            within_call(receipt@.1@, old(vs)@, final(vs)@),
            match out {
                Ok((word, reader)) => self.ready_for_pop(&reader, word, receipt@.0)
                    && self.tagged.selected(word, receipt@.0, final(vs)@)
                    && self.tagged.observes(word, receipt@.0, final(vs)@),
                Err(word) => in_range(word, self.capacity()) && tag(word) == COHORT
                    && self.tagged.observes(word, receipt@.0, final(vs)@),
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn guard_current(&self) -> Result<(u64, BankReader<'_>), u64> {
        proof_decl! {
            let ghost initial = vs@;
            let tracked earlier_mark = if previous.is_some() { Some(previous.tracked_borrow()) } else { None };
            let tracked loaded;
        }
        let mut expected = {
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(earlier_mark) => Tracked(loaded) }
            self.tagged.load()
        };
        proof_decl! {
            let ghost mut losses = earlier;
            let ghost mut prefix = prior;
            readers::later(self.tagged.loc(), initial, readers::minimum(prior), loaded.0@.0, loaded.1.element().0);
            let tracked mut selector = loaded.1;
            let ghost mut selector_view = vs@;
            self.initial_sample(selector, selector_view);
            let ghost mut acquired: counts::Anchor = None;
            let ghost mut attempts = Seq::<SwitchAttempt>::empty();
            let ghost mut helps = 0nat;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.wf(), in_range(expected, self.capacity()),
                initial == old(vs)@, vs@.contains(initial), vs@.contains(selector_view),
                all_settled(attempts, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc()),
                within_call(attempts, initial, vs@),
                self.tagged.observes(expected, selector, selector_view),
                self.tagged.selected(expected, selector, selector_view),
                self.reader_prefix(prefix), prior.is_prefix_of(prefix), counts::retained_prefix(earlier, losses),
                readers::minimum(prefix) <= selector.element().0,
                counter.source() == Some(self.tagged.actor_registration().0),
                counter.visits() == counter.switches.len() + prefix.len() + ledger.closed,
                counter.switches == old(counter).switches + attempts, counter.misses == old(counter).misses,
                helps == attempts.len(),
                old(counter).switches.len() + prior.len() + old(ledger).closed <= turns::floor(previous),
                turns::floor(previous) + helps + prefix.len() + ledger.closed
                    <= turns::rank(selector.element().1) + prior.len() + old(ledger).closed,
                self.sampled(selector, acquired, selector_view), self.failures(losses), counts::seen(losses, vs@), ledger.explains(losses), ledger.covers((prefix, None)),
        ))]
        'attempt: loop {
            proof! {
                turns::pending((self.tagged.loc(), self.tagged.history_id()), selector.element().1,
                    counter.switches.len() + prefix.len() + ledger.closed);
            }
            proof! { assert((expected >> 32) <= u32::MAX as u64) by (bit_vector); }
            let current_tag = (expected >> 32) as u32;
            if current_tag == COHORT {
                proof! { selector.element().1.preserve_links(selector_view, vs@); }
                return {
                    proof_with! { |= Tracked((selector, Ghost(attempts), Ghost((prefix, None)), Ghost(losses))) }
                    Err(expected)
                };
            }
            proof_decl! {
                let tracked (mut fees, catalog) = counter.enter(&self.tagged, &selector, create_open_invariant_credit());
            }
            if current_tag == FROZEN {
                proof! { self.tagged.carry_selection(expected, selector, selector_view, vs@); }
                proof_decl! { let tracked switch; let ghost from = expected; let ghost called = vs@; }
                proof_with! { Tracked(&mut *vs), Tracked(&selector), Tracked(fees) => Tracked(switch) }
                self.change_bank(expected);
                proof! {
                    counter.helped(from, false, called, vs@, switch);
                    let attempt = SwitchAttempt { from, direct: false, invoked: called, returned: vs@, switch };
                    push_settled(attempts, attempt, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc(), initial, vs@);
                    helps = helps + 1;
                    attempts = attempts.push(attempt);
                }
                proof_decl! { let ghost before_sample = vs@; let ghost original = expected; let tracked observed; }
                expected = {
                    proof_with! { Tracked(&mut *vs), Tracked(Some(switch.reached.tracked_borrow())), Tracked(&mut None), Tracked(None) => Tracked(observed) }
                    self.tagged.sample()
                };
                proof! {
                    self.refresh_selection(original, selector, selector_view, readers::minimum(prefix),
                        before_sample, vs@, observed);
                    selector = observed.stamp;
                    selector_view = vs@;
                    acquired = Some((observed, before_sample));
                }
                continue;
            }
            let bank = current_tag & 1;
            proof! { assert(bank < 2) by (bit_vector) requires bank == current_tag & 1,; }
            proof! { assert(bank == 0 || bank == 1); }
            let gate = &self.banks[bank as usize];
            proof! { assert(gate.head_identity().2 == bank); }
            proof_decl! { let tracked mut observed; let ghost read_from = vs@; }
            let mut state = {
                proof_with! { Tracked(&mut *vs), Tracked(None) => Tracked(observed) }
                gate.load()
            };
            proof_decl! {
                let tracked mut fee = fees.split(1);
                let ghost first = observed.at();
                let ghost mut failures = 0nat;
                self.resume_counts(bank as int, losses, read_from, observed);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    initial == old(vs)@,
                    vs@.contains(initial),
                    all_settled(attempts, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc()),
                    within_call(attempts, initial, vs@),
                    in_range(expected, self.capacity()),
                    current_tag == tag(expected) && current_tag < FROZEN,
                    bank == current_tag & 1,
                    bank < 2,
                    *gate == self.banks[bank as int],
                    observed.witnessed(gate.count_id(), gate.loc()),
                    observed.view == vs@, observed.count() == state,
                    first + failures <= observed.at(),
                    counts::follows(losses[bank as int], observed),
                    read_from.contains(selector_view),
                    observed.point.get_timestamp(read_from).is_some() ==>
                        observed.point.get_timestamp(read_from).unwrap() <= observed.at(),
                    self.tagged.observes(expected, selector, selector_view),
                    self.tagged.selected(expected, selector, selector_view),
                    self.reader_prefix(prefix), prior.is_prefix_of(prefix), counts::retained_prefix(earlier, losses),
                    readers::minimum(prefix) <= selector.element().0,
                    counter.source() == Some(self.tagged.actor_registration().0),
                    counter.visits() == counter.switches.len() + prefix.len() + ledger.closed + 1,
                    catalog.id() == self.tagged.actor_registration().0, catalog.capacity() == self.capacity(),
                    fee.instance_id() == catalog.id(), fee.count() == 1,
                    counter.switches == old(counter).switches + attempts, counter.misses == old(counter).misses,
                    helps == attempts.len(),
                    old(counter).switches.len() + prior.len() + old(ledger).closed <= turns::floor(previous),
                    turns::floor(previous) + helps + prefix.len() + ledger.closed
                        <= turns::rank(selector.element().1) + prior.len() + old(ledger).closed,
                    self.sampled(selector, acquired, selector_view), self.failures(losses), counts::seen(losses, vs@), ledger.explains(losses), ledger.covers((prefix, None)),
                    vs@.contains(selector_view),
            ))]
            loop {
                if state & CLOSED != 0 {
                    proof_decl! {
                        let tracked seal = gate.closed_read(&observed, ledger, create_open_invariant_credit());
                        let ghost start = selector.element().1.opening;
                        if start.is_some() && start.unwrap().0.loc() == gate.loc() {
                            start.unwrap().0.get_timestamp_loc(observed.point, selector_view);
                            observed.point.get_timestamp_monotonic(read_from, selector_view);
                            assert(start.unwrap().1 <= observed.at());
                        }
                        self.tagged.carry_selection(expected, selector, selector_view, vs@);
                        if let Some((anchor, _)) = acquired {
                            reveal(FastHead::sampled);
                            observed.point.get_timestamp_monotonic(read_from, selector_view);
                            observed.closed_after_activation(anchor.before.hist(), selector_view);
                        }
                    }
                    proof_decl! { let ghost before_sample = vs@; let ghost original = expected; let tracked observed; }
                    expected = {
                        proof_with! { Tracked(&mut *vs), Tracked(Some(&selector)), Tracked(&mut None), Tracked(Some(seal)) => Tracked(observed) }
                        self.tagged.sample()
                    };
                    proof! {
                        self.refresh_selection(original, selector, selector_view, readers::minimum(prefix),
                            before_sample, vs@, observed);
                        selector = observed.stamp;
                        selector_view = vs@;
                        acquired = Some((observed, before_sample));
                    }
                    continue 'attempt;
                }
                if state == MAX_READERS {
                    proof! { self.tagged.carry_selection(expected, selector, selector_view, vs@); }
                    proof_decl! { let tracked switch; let ghost from = expected; let ghost called = vs@; }
                    proof_with! { Tracked(&mut *vs), Tracked(&selector) => Tracked(switch) }
                    self.use_fallback(expected);
                    proof! {
                        counter.helped(from, true, called, vs@, switch);
                        let attempt = SwitchAttempt { from, direct: true, invoked: called, returned: vs@, switch };
                        push_settled(attempts, attempt, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc(), initial, vs@);
                        helps = helps + 1;
                        attempts = attempts.push(attempt);
                    }
                    proof_decl! { let ghost before_sample = vs@; let ghost original = expected; let tracked observed; }
                    expected = {
                        proof_with! { Tracked(&mut *vs), Tracked(Some(switch.reached.tracked_borrow())), Tracked(&mut None), Tracked(None) => Tracked(observed) }
                        self.tagged.sample()
                    };
                    proof! {
                        self.refresh_selection(original, selector, selector_view, readers::minimum(prefix),
                            before_sample, vs@, observed);
                        selector = observed.stamp;
                        selector_view = vs@;
                        acquired = Some((observed, before_sample));
                    }
                    continue 'attempt;
                }
                proof! {
                    assert(state < MAX_READERS) by (bit_vector)
                        requires state & 0x8000_0000_0000_0000u64 == 0,
                            state != 0x7fff_ffff_ffff_ffffu64,;
                }
                proof_decl! { let tracked refusal; let ghost before_ledger = *ledger; }
                let attempt = {
                    proof_with! { Tracked(&mut *vs), Tracked(&observed), Tracked(None), Tracked(None), Tracked(&mut *ledger),
                    Tracked(Some(&catalog)), Tracked(Some(fee)) => Tracked(refusal) }
                    gate.try_enter(state)
                };
                match attempt {
                    Ok(reader) => {
                        proof_decl! {
                            let ghost active = (prefix, refusal.2@);
                            assert(ledger.covers(active));
                            assert(self.readers(active)) by {
                                reveal(FastHead::took_reader);
                                assert(bank == 0 || bank == 1);
                            }
                        }
                        // The first load chose a bank. This load chooses the head to dereference.
                        proof_decl! {
                            let tracked stamp;
                            self.tagged.carry_selection(expected, selector, selector_view, vs@);
                        }
                        let fresh = {
                            proof_with! { Tracked(&mut *vs), Tracked(&selector) => Tracked(stamp) }
                            self.load_for_reader(&reader)
                        };
                        proof! { assert((fresh >> 32) <= u32::MAX as u64) by (bit_vector); }
                        let fresh_tag = (fresh >> 32) as u32;
                        if fresh_tag < FROZEN && fresh_tag & 1 == bank {
                            proof! { assert(self.ready_for_pop(&reader, fresh, stamp)); }
                            return {
                                proof_with! { |= Tracked((stamp, Ghost(attempts), Ghost(active), Ghost(losses))) }
                                Ok((fresh, reader))
                            };
                        }
                        proof! {
                            assert(fresh != expected);
                            assert(selector.element().0 < stamp.element().0);
                            self.tagged.selected_stamp(fresh, stamp, vs@);
                            ledger.retry((selector.element().0, expected), (stamp.element().0, fresh), None);
                            let next = self.reader_changed(active, selector, (stamp.element().0, fresh), vs@, None);
                            assert(prior.is_prefix_of(next));
                            prefix = next;
                        }
                        proof_decl! { let ghost releasing = vs@; let tracked departed; }
                        proof_with! { Tracked(&mut *vs) => Tracked(departed) }
                        reader.release();
                        proof! {
                            readers::carry(self.tagged.loc(), releasing, vs@, readers::minimum(prefix));
                            self.tagged.carry_selection(fresh, stamp, releasing, vs@);
                        }
                        proof_decl! { let ghost before_sample = vs@; let tracked observed; }
                        expected = {
                            proof_with! { Tracked(&mut *vs), Tracked(Some(&stamp)), Tracked(&mut None), Tracked(None) => Tracked(observed) }
                            self.tagged.sample()
                        };
                        proof! {
                            self.refresh_floor(readers::minimum(prefix), before_sample, vs@, observed);
                            assert(self.sampled(observed.stamp, Some((observed, before_sample)), vs@)) by { reveal(FastHead::sampled); }
                            selector = observed.stamp;
                            selector_view = vs@;
                            acquired = Some((observed, before_sample));
                        }
                        continue 'attempt;
                    }
                    Err(actual) => {
                        proof! {
                            let tracked later = refusal.1.tracked_unwrap();
                            later.count_retry_bound(observed, first, failures);
                            observed.point.get_timestamp_loc(later.point, read_from);
                            observed.point.get_timestamp_monotonic(read_from, selector_view);
                            self.tagged.selected_stamp(expected, selector, selector_view);
                            let event = (observed, later, refusal.0.unwrap(), selector, acquired, selector_view);
                            assert(self.probe(bank as int, event)) by {
                                reveal(FastHead::probe);
                                self.count_departures(bank as int, event);
                            }
                            losses = self.record_loss(bank as int, losses, event, earlier,
                                before_ledger, *ledger, (prefix, None), attempts);
                            fee = refusal.3.tracked_unwrap();
                            self.budget(bank as int, losses);
                            observed = later;
                            failures = failures + 1;
                        }
                        state = actual;
                    }
                }
            }
        }
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Ghost(links_ns): Ghost<int>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>, Tracked(ledger): Tracked<&mut counts::Ledger>,
            Tracked(counter): Tracked<&mut turns::Counter>
            -> outcome: Tracked<(Option<TaggedPop>, Option<LatestSample>, Option<MarkObservation>, Option<SlotActors>, Ghost<counts::ReaderHistory>)>
        requires old(counter).source() == Some(self.tagged.actor_registration().0), old(counter).visits() == 0,
            old(counter).switches.len() == 0, old(counter).misses.len() == 0,
            old(ledger).closed == 0, old(ledger).explains(counts::empty()), old(ledger).covers((Seq::empty(), None)),
            self.wf(), self.uses_roster(*authority),
            old(access).valid(), old(access).id() == self.tagged.actor_registration().0,
            self.uses_links(links@, links_ns),
        ensures
            (final(counter).switches, final(counter).misses) == (outcome@.4@.attempts, Seq::<turns::Miss>::empty()),
            outcome@.4@.ledger == *final(ledger),
            ({
                let last = if outcome@.0.is_some() { outcome@.0.unwrap().mutation.published.element().1 }
                    else if outcome@.1.is_some() { outcome@.1.unwrap().stamp.element().1 }
                    else { outcome@.2.unwrap().element().1 };
                &&& selectors::authentic(last, self.tagged.loc())
                &&& outcome@.4@.attempts.len() + outcome@.4@.entries.0.len() + outcome@.4@.ledger.closed <= turns::rank(last)
            }),
            final(ledger).explains(outcome@.4@.losses),
            self.retained(outcome@.4@, old(vs)@, final(vs)@, out.is_ok()),
            final(vs)@.contains(old(vs)@),
            match out {
                Ok(Some(slot)) => {
                    &&& old(access).private() ==> old(access).count(self.tagged.actor_registration().1) > 0
                    &&& old(access).advanced(*final(access), self.tagged.actor_registration().1, -1int)
                    &&& old(access).scoped() ==> final(access).observation().prior[self.tagged.actor_registration().1][0] == slot
                    &&& outcome@.0.is_some()
                    &&& outcome@.3.is_some() && returning(self.tagged.actor_registration().0, slot, outcome@.3.unwrap())
                    &&& outcome@.1.is_none()
                    &&& outcome@.2.is_none()
                    &&& slot < self.capacity()
                    &&& outcome@.0.unwrap().slot == slot
                    &&& {
                        let pop = outcome@.0.unwrap();
                        &&& pop.mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, final(vs)@)
                        &&& pop.mutation.previous.element().1.word as u32 == slot
                        &&& pop.mutation.published.element().1.word as u32 == pop.seen.receipt.element().1
                    }
                    &&& valid_successor(outcome@.0.unwrap().seen.receipt.element().1, self.capacity())
                    &&& outcome@.0.unwrap().seen.point.loc() == links@[slot as int].loc()
                    &&& outcome@.0.unwrap().seen.receipt.instance_id() == links@[slot as int].history_id()
                    &&& outcome@.0.unwrap().seen.witnessed()
                    &&& outcome@.0.unwrap().effect.owner.is_some()
                    &&& {
                        let owner = outcome@.0.unwrap().effect.owner.unwrap();
                        let seen = outcome@.0.unwrap().seen;
                        &&& owns_write(self.tagged.directory(), slot as nat, owner, final(vs)@)
                        &&& owner.attached_to(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, final(vs)@)
                        &&& owner.publication().id == links@[slot as int].history_id()
                        &&& owner.publication().point.loc() == links@[slot as int].loc()
                        &&& owner.write.value().at == seen.load.timestamp
                        &&& owner.write.value().successor == seen.receipt.element().1
                    }
                },
                Ok(None) => {
                    let empty = outcome@.1.unwrap();
                    let word = empty.stamp.element().1.word;
                    &&& old(access).after_empty(*final(access), self.tagged.actor_registration().1)
                    &&& outcome@.0.is_none() && outcome@.3.is_none()
                    &&& outcome@.1.is_some()
                    &&& outcome@.2.is_none()
                    &&& word as u32 == END
                    &&& tag(word) < FROZEN
                    &&& selectors::authentic(empty.stamp.element().1, self.tagged.loc())
                        &&& empty.during(self.tagged.loc(), self.tagged.history_id(), word, old(vs)@, final(vs)@)
                },
                Err(cohort) => {
                    &&& *final(access) == *old(access)
                    &&& outcome@.0.is_none() && outcome@.3.is_none()
                    &&& outcome@.1.is_none()
                    &&& outcome@.2.is_some()
                    &&& in_range(cohort, self.capacity())
                    &&& tag(cohort) == COHORT
                    &&& self.tagged.observes(cohort, outcome@.2.unwrap(), final(vs)@)
                },
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace(), links_ns, authority.namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn pop_tagged(&self, links: &[NextLink]) -> Result<Option<u32>, u64> {
        proof_decl! {
            let ghost initial = vs@;
            let ghost mut prefix: readers::Prefix = Seq::empty();
            self.empty_prefix();
            self.no_losses();
            let ghost mut losses = counts::empty();
            let ghost mut switches = Seq::<SwitchAttempt>::empty();
            assert(counter.switches =~= switches);
            let tracked mut cursor: Option<MarkObservation> = None;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.switches(switches, initial, vs@),
                counter.source() == Some(self.tagged.actor_registration().0),
                counter.visits() == counter.switches.len() + prefix.len() + ledger.closed,
                counter.switches == switches, counter.misses.len() == 0,
                switches.len() + prefix.len() + ledger.closed <= turns::floor(cursor),
                cursor.is_some() ==> self.tagged.selected(cursor.unwrap().element().1.word, cursor.unwrap(), vs@),
                self.failures(losses), counts::seen(losses, vs@), ledger.explains(losses), ledger.covers((prefix, None)),
                self.wf(), self.reader_prefix(prefix), readers::observed(self.tagged.loc(), vs@, readers::minimum(prefix)),
                initial == old(vs)@,
                vs@.contains(initial),
                self.uses_links(links@, links_ns), self.uses_roster(*authority),
                *access == *old(access),
                access.valid(), access.id() == self.tagged.actor_registration().0,
        ))]
        loop {
            proof_decl! { let tracked guarded; let ghost entered = vs@; }
            let current = {
                proof_with! { Tracked(&mut *vs), Ghost(prefix), Ghost(losses), Tracked(&mut *ledger), Tracked(cursor), Tracked(&mut *counter) => Tracked(guarded) }
                self.guard_current()
            };
            proof_decl! {
                let tracked (admission, attempts, row, counts) = guarded;
                losses = counts@;
                self.append_switches(switches, attempts@, initial, entered, vs@);
                switches = switches + attempts@;
                let ghost history = ledger.report(row@, losses, switches);
            }
            let (word, reader) = match current {
                Ok(current) => current,
                Err(cohort) => {
                    return {
                        proof_with! { |= Tracked((None, None, Some(admission), None, Ghost(history))) }
                        Err(cohort)
                    };
                }
            };
            proof! {
                let bank = tag(word) & 1;
                assert(bank < 2) by (bit_vector) requires bank == tag(word) & 1,;
                assert(reader.namespace() == self.banks[0].namespace() || reader.namespace() == self.banks[1].namespace());
            }
            let slot = low_index(word);
            if slot == END {
                proof_decl! {
                    let ghost before = vs@;
                    let tracked mut probe = Some(access.take_out());
                    let tracked sample;
                }
                let confirmed = {
                    proof_with! { Tracked(&mut *vs), Tracked(Some(&admission)), Tracked(&mut probe), Tracked(None) => Tracked(sample) }
                    self.tagged.sample()
                };
                proof! { access.put_back(probe.tracked_unwrap()); }
                proof_decl! { let ghost after = vs@; }
                proof_decl! { let tracked departed; }
                proof_with! { Tracked(&mut *vs) => Tracked(departed) }
                reader.release();
                if confirmed == word {
                    proof! {
                        sample.bound_to_invocation(self.tagged.loc(), self.tagged.history_id(), confirmed,
                            initial, before, after, vs@);
                    }
                    return {
                        proof_with! { |= Tracked((None, Some(sample), None, None, Ghost(history))) }
                        Ok(None)
                    };
                }
                proof! {
                    assert(admission.element().0 < sample.update.load_timestamp);
                    self.tagged.selected_stamp(confirmed, sample.stamp, after);
                    self.tagged.carry_selection(confirmed, sample.stamp, after, vs@);
                    cursor = Some(sample.stamp);
                    ledger.retry((admission.element().0, word), (sample.stamp.element().0, confirmed), None);
                    prefix = self.reader_changed(row@, admission, (sample.stamp.element().0, confirmed), after, None);
                    readers::carry(self.tagged.loc(), after, vs@, readers::minimum(prefix));
                }
                continue;
            }
            let link = &links[slot as usize];
            proof_decl! {
                let tracked observed;
                let ghost read_view = vs@;
            }
            let next = {
                proof_with! { Tracked(&mut *vs) => Tracked(observed) }
                link.load()
            };
            proof_decl! {
                let tracked stamp = admission;
                self.tagged.carry_selection(word, stamp, read_view, vs@);
                let tracked copied = observed.duplicate();
                let tracked changed_at;
            }
            proof! {
                let publication = stamp.element().1.successor.unwrap();
                publication.point.get_timestamp_loc(observed.point, read_view);
            }
            proof_decl! { let ghost before_change = vs@; }
            let changed = {
                proof_with! { Tracked(&mut *vs), Tracked(stamp), Tracked(copied), Ghost(read_view), Tracked(authority), Tracked(&mut *access) => Tracked(changed_at) }
                self.replace_guarded(&reader, word, next)
            };
            proof_decl! { let ghost after_change = vs@; }
            proof_decl! { let tracked departed; }
            proof_with! { Tracked(&mut *vs) => Tracked(departed) }
            reader.release();
            if changed {
                proof_decl! {
                    let tracked effect = changed_at.1;
                    let ghost owner = effect.owner.unwrap();
                    let tracked mutation = changed_at.0.tracked_unwrap();
                    mutation.extend(self.tagged.loc(), self.tagged.history_id(), before_change, after_change, initial, vs@);
                    owner.publication().preserve(mutation.event.store_message_view, vs@);
                    owner.preserve_attachment(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, mutation.event.store_message_view, vs@);
                    let tracked replaced = Some(TaggedPop { slot, mutation, seen: observed, effect });
                    let tracked granted = changed_at.2.single;
                }
                return {
                    proof_with! { |= Tracked((replaced, None, None, granted, Ghost(history))) }
                    Ok(Some(slot))
                };
            }
            proof! {
                let (actual, loss) = changed_at.4@.unwrap();
                self.tagged.carry_selection(actual.1, changed_at.5, after_change, vs@);
                cursor = Some(changed_at.5);
                ledger.retry((stamp.element().0, word), actual, Some(loss));
                prefix = self.reader_changed(row@, stamp, actual, after_change, Some(loss));
                readers::carry(self.tagged.loc(), after_change, vs@, readers::minimum(prefix));
            }
        }
    }

    #[verus_spec(changed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<MarkObservation>,
            Tracked(seen): Tracked<SeenLink>, Ghost(read_view): Ghost<ThreadView>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> result: Tracked<(Option<TaggedMutation>, ChainEditResult, TaggedActorEffect, Option<Closure>, Ghost<Option<readers::Miss>>, MarkObservation)>
        requires
            self.wf(), self.uses_roster(*authority), self.ready_for_pop(_reader, expected, stamp),
            self.tagged.selected(expected, stamp, old(vs)@),
            old(access).valid(), old(access).id() == self.tagged.actor_registration().0,
            slot == END || slot < self.capacity(),
            ChainEdit::Pop(seen, read_view).valid(self.tagged.directory(), old(vs)@, expected as u32, slot,
                stamp.element().1.successor),
        ensures
            self.tagged.selected(result@.5.element().1.word, result@.5, final(vs)@),
            turns::rank(stamp.element().1) < turns::rank(result@.5.element().1),
            selectors::authentic(result@.5.element().1, self.tagged.loc()),
            changed ==> result@.5 == result@.0.unwrap().published,
            !changed ==> result@.5.element().1.word == result@.4@.unwrap().0.1
                && result@.5.element().0 == result@.4@.unwrap().0.0,
            final(vs)@.contains(old(vs)@),
            changed == result@.0.is_some(),
            !changed ==> {
                let (actual, loss) = result@.4@.unwrap();
                &&& loss.entered == old(vs)@ && loss.exited == final(vs)@
                &&& loss.observed(self.tagged.loc(), (stamp.element().0, expected), actual)
                &&& result@.4@.is_some() && actual.1 != expected
                &&& stamp.element().0 < actual.0
                &&& readers::observed(self.tagged.loc(), final(vs)@, actual.0)
            },
            !changed ==> *final(access) == *old(access),
            changed ==> {
                let mutation = result@.0.unwrap();
                &&& old(access).private() ==> old(access).count(self.tagged.actor_registration().1) > 0
                &&& old(access).advanced(*final(access), self.tagged.actor_registration().1, -1int)
                &&& old(access).scoped() ==> final(access).observation().prior[self.tagged.actor_registration().1][0] == expected as u32
                &&& mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, final(vs)@)
                &&& mutation.previous.element().1 == stamp.element().1
                &&& mutation.published.element().1.word as u32 == slot
            },
            result@.3.is_some() == (changed && tag(expected) >= FROZEN - 2),
            result@.3.is_some() ==> result@.3.unwrap().during(
                self.banks[(tag(expected) & 1) as int].loc(), old(vs)@, final(vs)@),
            result@.3.is_some() ==> result@.0.unwrap().published.element().1.retirement
                == Some((tag(expected) & 1, result@.3.unwrap().generation)),
            result@.2.single.is_some() == changed, result@.2.batch.is_none(),
            changed ==> returning(self.tagged.actor_registration().0, expected as u32, result@.2.single.unwrap()),
            result@.1.describes(ChainEdit::Pop(seen, read_view), changed, expected as u32,
                self.tagged.directory(), if changed { result@.0.unwrap().event.store_message_view } else { final(vs)@ }),
            changed ==> result@.1.owner.unwrap().attached_to(
                self.tagged.attachment(), expected as u32 as nat, self.tagged.actor_registration().1,
                result@.0.unwrap().event.store_message_view),
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace(), authority.namespace()]
        no_unwind
    )]
    pub(super) fn replace_guarded(
        &self,
        _reader: &BankReader<'_>,
        expected: u64,
        slot: u32,
    ) -> bool {
        proof_decl! {
            let tracked selected = stamp.clone();
            let tracked dependency = DependentRead { lease: _reader.lease(), observation: stamp };
            let tracked edit = ChainEdit::Pop(seen, read_view);
            let tracked token = access.take_out();
            let tracked actor_edit = TaggedActorEdit { authority: Some(authority), incoming: None, access: Some(token) };
            let tracked advanced;
        }
        proof! {
            let bank = tag(expected) & 1;
            assert(bank < 2) by (bit_vector) requires bank == tag(expected) & 1,;
            assert(bank_of(self.tagged.banks(), expected) == dependency.lease.instance_id());
        }
        let changed = {
            proof_with! { Tracked(vs), Tracked(Some(dependency)), Tracked(edit), Tracked(actor_edit), Tracked(&selected) => Tracked(advanced) }
            self.advance(expected, slot)
        };
        proof_decl! {
            let tracked (opt_mut, chain_res, actor_eff, closure, lost, reached) = advanced;
            let tracked TaggedActorEffect { single, batch, access: returned_access } = actor_eff;
            access.put_back(returned_access.tracked_unwrap());
            let tracked result = (opt_mut, chain_res, TaggedActorEffect { single, batch, access: None }, closure, lost, reached);
        }
        proof_with! { |= Tracked(result) }
        changed
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(earlier): Tracked<Option<MarkObservation>>,
            Tracked(counter): Tracked<&mut turns::Counter>
            -> receipt: Tracked<(MarkObservation, Ghost<Seq<SwitchAttempt>>)>
        requires self.wf(),
            old(counter).source() == Some(self.tagged.actor_registration().0),
            old(counter).visits() == old(counter).switches.len() + old(counter).misses.len(),
            old(counter).switches.len() + old(counter).misses.len() <= turns::floor(earlier),
            earlier.is_some() ==> self.tagged.selected(earlier.unwrap().element().1.word, earlier.unwrap(), old(vs)@),
        ensures
            final(counter).source() == Some(self.tagged.actor_registration().0),
            final(counter).visits() == final(counter).switches.len() + final(counter).misses.len() + if out.is_ok() { 1nat } else { 0nat },
            final(counter).switches == old(counter).switches + receipt@.1@,
            final(counter).misses == old(counter).misses,
            final(vs)@.contains(old(vs)@),
            turns::floor(earlier) + receipt@.1@.len() <= turns::rank(receipt@.0.element().1),
            all_settled(receipt@.1@, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc()),
            within_call(receipt@.1@, old(vs)@, final(vs)@),
            match out {
                Ok(word) => tag(word) < FROZEN && in_range(word, self.capacity()),
                Err(word) => tag(word) == COHORT && in_range(word, self.capacity()),
            },
            self.tagged.selected(if out.is_ok() { out.unwrap() } else { out.unwrap_err() }, receipt@.0, final(vs)@),
            self.tagged.observes(if out.is_ok() { out.unwrap() } else { out.unwrap_err() }, receipt@.0, final(vs)@),
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    fn current_tagged(&self) -> Result<u64, u64> {
        proof_decl! {
            let ghost initial = vs@;
            let tracked prior = if earlier.is_some() { Some(earlier.tracked_borrow()) } else { None };
            let tracked loaded;
        }
        let mut word = {
            proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(prior) => Tracked(loaded) }
            self.tagged.load()
        };
        proof_decl! {
            let tracked mut selector = loaded.1;
            let ghost mut helps = 0nat;
            let ghost mut attempts = Seq::<SwitchAttempt>::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                initial == old(vs)@,
                counter.source() == Some(self.tagged.actor_registration().0),
                counter.visits() == counter.switches.len() + counter.misses.len(),
                vs@.contains(initial),
                all_settled(attempts, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc()),
                within_call(attempts, initial, vs@),
                counter.switches == old(counter).switches + attempts, counter.misses == old(counter).misses,
                helps == attempts.len(),
                old(counter).switches.len() + old(counter).misses.len() <= turns::floor(earlier),
                turns::floor(earlier) + helps <= turns::rank(selector.element().1),
                in_range(word, self.capacity()), self.tagged.observes(word, selector, vs@),
                self.tagged.selected(word, selector, vs@),
        ))]
        loop {
            proof! {
                turns::pending((self.tagged.loc(), self.tagged.history_id()), selector.element().1,
                    counter.switches.len() + counter.misses.len());
                assert((word >> 32) <= u32::MAX as u64) by (bit_vector);
            }
            let tag = (word >> 32) as u32;
            if tag == COHORT {
                return {
                    proof_with! { |= Tracked((selector, Ghost(attempts))) }
                    Err(word)
                };
            }
            proof_decl! { let tracked (fees, _) = counter.enter(&self.tagged, &selector, create_open_invariant_credit()); }
            if tag != FROZEN {
                return {
                    proof_with! { |= Tracked((selector, Ghost(attempts))) }
                    Ok(word)
                };
            }
            proof_decl! { let tracked switch; let ghost from = word; let ghost called = vs@; }
            proof_with! { Tracked(&mut *vs), Tracked(&selector), Tracked(fees) => Tracked(switch) }
            self.change_bank(word);
            proof! {
                counter.helped(from, false, called, vs@, switch);
                let attempt = SwitchAttempt { from, direct: false, invoked: called, returned: vs@, switch };
                push_settled(attempts, attempt, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc(), initial, vs@);
                attempts = attempts.push(attempt);
                helps = helps + 1;
            }
            proof_decl! { let tracked sample; }
            word = {
                proof_with! { Tracked(&mut *vs), Tracked(Some(switch.reached.tracked_borrow())), Tracked(&mut None), Tracked(None) => Tracked(sample) }
                self.tagged.sample()
            };
            proof! { selector = sample.stamp; }
        }
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(input_owner): Tracked<LinkOwner>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(input_actors): Tracked<SlotActors>, Tracked(access): Tracked<&mut RosterAccess>,
            Tracked(counter): Tracked<&mut turns::Counter>
            -> returned: Tracked<(Option<LinkOwner>, Option<MarkObservation>, Option<TaggedMutation>, Option<SlotActors>, Ghost<turns::Trace>)>
        requires old(counter).source() == Some(self.tagged.actor_registration().0), old(counter).visits() == 0,
            old(counter).switches.len() == 0, old(counter).misses.len() == 0,
            self.wf(), self.uses_roster(*authority),
            old(access).valid(), old(access).id() == self.tagged.actor_registration().0,
            reserved(self.tagged.actor_registration().0, slot, input_actors),
            slot < self.capacity(),
            self.uses_link(node, slot),
            node.current_write_seen(input_owner, old(vs)@),
            input_owner.attached_to(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, old(vs)@),
        ensures
            (final(counter).switches, final(counter).misses) == returned@.4@,
            final(vs)@.contains(old(vs)@),
            self.path(returned@.4@, old(vs)@, final(vs)@,
                turns::rank(if out.is_err() { returned@.1.unwrap().element().1 } else { returned@.2.unwrap().published.element().1 })),
            out.is_err() == returned@.0.is_some(),
            out.is_err() == returned@.1.is_some(),
            out.is_ok() == returned@.2.is_some(),
            returned@.3 == if out.is_err() { Some(input_actors) } else { None },
            match out {
                Ok(()) => {
                    let mutation = returned@.2.unwrap();
                    let publication = mutation.published.element().1.successor.unwrap();
                    &&& old(access).advanced(*final(access), self.tagged.actor_registration().1, 1int)
                    &&& old(access).installed(*final(access), self.tagged.actor_registration().1, slot)
                    &&& mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, final(vs)@)
                    &&& mutation.published.element().1.word as u32 == slot
                    &&& mutation.published.element().1.successor.is_some()
                    &&& publication.id == node.history_id()
                    &&& publication.point.loc() == node.loc()
                    &&& publication.write.successor == mutation.previous.element().1.word as u32
                    &&& publication.write.at > input_owner.write.value().at
                },
                Err(word) => {
                    &&& *final(access) == *old(access)
                    &&& tag(word) == COHORT
                    &&& in_range(word, self.capacity())
                    &&& self.tagged.observes(word, returned@.1.unwrap(), final(vs)@)
                    &&& node.current_write_seen(returned@.0.unwrap(), final(vs)@)
                    &&& returned@.0.unwrap().attached_to(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, final(vs)@)
                },
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace(), node.namespace(), authority.namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn push_tagged(&self, node: &NextLink, slot: u32) -> Result<(), u64> {
        proof_decl! {
            let ghost initial = vs@;
            let ghost initial_write = input_owner.write.value().at;
            let tracked mut owner = input_owner;
            let tracked mut actors = input_actors;
        }
        proof_decl! {
            let tracked mut cursor: Option<MarkObservation> = None;
            let ghost mut route = self.begin(initial);
            assert(counter.switches =~= route.0 && counter.misses =~= route.1);
            let ghost mut retries = 0nat;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(), self.uses_roster(*authority), actors == input_actors,
                *access == *old(access),
                access.valid(), access.id() == self.tagged.actor_registration().0,
                reserved(self.tagged.actor_registration().0, slot, actors),
                self.path(route, initial, vs@, turns::floor(cursor)),
                counter.source() == Some(self.tagged.actor_registration().0), counter.visits() == counter.switches.len() + counter.misses.len(),
                retries == route.1.len(), counter.switches == route.0, counter.misses == route.1,
                cursor.is_some() ==> self.tagged.selected(cursor.unwrap().element().1.word, cursor.unwrap(), vs@),
                initial == old(vs)@,
                vs@.contains(initial),
                slot < self.capacity(),
                self.uses_link(node, slot),
                node.current_write_seen(owner, vs@),
                owner.attached_to(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, vs@),
                initial_write == input_owner.write.value().at,
                owner.write.value().at >= initial_write,
        ))]
        loop {
            proof_decl! { let ghost earlier = vs@; }
            proof_decl! {
                self.prefix_work(route, initial, vs@, turns::floor(cursor));
                let tracked current_receipt;
                let ghost entering = vs@;
            }
            let current = {
                proof_with! { Tracked(&mut *vs), Tracked(cursor), Tracked(&mut *counter) => Tracked(current_receipt) }
                self.current_tagged()
            };
            proof_decl! {
                let tracked (receipt, Ghost(helps)) = current_receipt;
                route = self.visit(route, helps, initial, entering, vs@, turns::floor(cursor), receipt);
                let ghost selecting = vs@;
            }
            proof! {
                owner.publication().preserve(earlier, vs@);
                owner.preserve_attachment(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, earlier, vs@);
            }
            let word = match current {
                Ok(word) => word,
                Err(cohort) => {
                    proof_decl! { let tracked remaining = Some(owner); }
                    return {
                        proof_with! { |= Tracked((remaining, Some(receipt), None, Some(actors), Ghost(route))) }
                        Err(cohort)
                    };
                }
            };
            proof_decl! { let ghost selected_at = vs@; }
            let predecessor = low_index(word);
            proof_decl! { let ghost _write; }
            proof_with! { Tracked(&mut *vs), Tracked(&mut owner) => Ghost(_write) }
            node.store(predecessor);
            proof_decl! {
                let ghost last_write_view = vs@;
                self.tagged.carry_selection(word, receipt, selected_at, vs@);
                let ghost written = owner.publication();
                let tracked edit = ChainEdit::Push(owner);
                let tracked token = access.take_out();
                let tracked actor_edit = TaggedActorEdit { authority: Some(authority), incoming: Some(actors), access: Some(token) };
                let tracked edited;
            }
            let placed = {
                proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(edit), Tracked(actor_edit), Tracked(&receipt) => Tracked(edited) }
                self.advance(word, slot)
            };
            proof_decl! {
                let tracked (opt_mut, chain_res, actor_eff, _closure, Ghost(miss), reached) = edited;
                let tracked TaggedActorEffect { single: eff_single, batch: _, access: eff_access } = actor_eff;
                access.put_back(eff_access.tracked_unwrap());
            }
            if placed {
                proof_decl! { let tracked mutation = opt_mut.tracked_unwrap(); }
                proof! {
                    mutation.extend(self.tagged.loc(), self.tagged.history_id(), last_write_view, vs@, initial, vs@);
                    self.finish_path(route, initial, selecting, vs@, receipt.element().1, mutation.published.element().1);
                    assert(mutation.published.element().1.successor == Some(written));
                    assert(mutation.published.element().1.word as u32 == slot);
                    assert(written.id == node.history_id());
                    assert(written.point.loc() == node.loc());
                    assert(written.write.successor == mutation.previous.element().1.word as u32);
                    assert(written.write.at > input_owner.write.value().at);
                    assert(mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, vs@));
                }
                return {
                    proof_with! { |= Tracked((None, None, Some(mutation), None, Ghost(route))) }
                    Ok(())
                };
            }
            proof! {
                owner = chain_res.owner.tracked_unwrap();
                actors = eff_single.tracked_unwrap();
                owner.publication().preserve(last_write_view, vs@);
                owner.preserve_attachment(self.tagged.attachment(), slot as nat, self.tagged.actor_registration().1, last_write_view, vs@);
            }
            proof! {
                counter.missed(receipt, reached, Some(miss.unwrap().1), None);
                let event = (receipt, reached, Some(miss.unwrap().1), None);
                self.tagged.selected_stamp(reached.element().1.word, reached, vs@);
                assert(self.mismatch(event)) by { reveal(FastHead::mismatch); }
                route = self.retry_path(route, initial, selecting, vs@, event);
                retries = retries + 1;
                cursor = Some(reached);
            }
        }
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(authority): Tracked<&RosterInvariant>, Tracked(access): Tracked<&mut RosterAccess>,
            Tracked(counter): Tracked<&mut turns::Counter>
            -> outcome: Tracked<(Option<OwnedChain>, Option<LatestSample>, Option<MarkObservation>, Option<TaggedMutation>, Option<HeadActors>, Ghost<turns::Trace>)>
        requires old(counter).source() == Some(self.tagged.actor_registration().0), old(counter).visits() == 0,
            old(counter).switches.len() == 0, old(counter).misses.len() == 0, self.wf(), self.uses_roster(*authority),
            old(access).valid(), old(access).id() == self.tagged.actor_registration().0,
        ensures
            (final(counter).switches, final(counter).misses) == outcome@.5@,
            final(vs)@.contains(old(vs)@),
            self.path(outcome@.5@, old(vs)@, final(vs)@,
                turns::rank(if out.is_err() { outcome@.2.unwrap().element().1 }
                    else if outcome@.1.is_some() { outcome@.1.unwrap().stamp.element().1 }
                    else { outcome@.3.unwrap().published.element().1 })),
            match out {
                Ok(slot) => {
                    &&& (slot < self.capacity() || slot == END)
                    &&& outcome@.0.is_some() == (slot != END)
                    &&& outcome@.1.is_some() == (slot == END)
                    &&& outcome@.2.is_none()
                    &&& outcome@.3.is_some() == (slot != END)
                    &&& outcome@.4.is_some() == (slot != END)
                    &&& outcome@.0.is_some() ==> {
                        let chain = outcome@.0.unwrap();
                        let mutation = outcome@.3.unwrap();
                        &&& old(access).private() ==> old(access).order(self.tagged.actor_registration().1) == chain.order
                        &&& old(access).scoped() ==> final(access).observation().prior[self.tagged.actor_registration().1] == chain.order
                        &&& old(access).private() ==> old(access).count(self.tagged.actor_registration().1) == chain.order.len()
                        &&& old(access).advanced(*final(access), self.tagged.actor_registration().1, -(chain.order.len() as int))
                        &&& chain.valid(self.tagged.directory(), final(vs)@)
                        &&& chain.attached(self.tagged.attachment(), self.tagged.actor_registration().1, final(vs)@)
                        &&& top(chain.order) == slot
                        &&& outcome@.4.unwrap().dom().len() == chain.order.len()
                        &&& actors_accounted(self.tagged.actor_registration().0, self.capacity(),
                            ActorPhase::Detached(self.tagged.actor_registration().1, self.tagged.history_id(), mutation.event.load_timestamp + 1),
                            outcome@.4.unwrap())
                        &&& mutation.during(self.tagged.loc(), self.tagged.history_id(), old(vs)@, final(vs)@)
                        &&& mutation.previous.element().1.word as u32 == slot
                        &&& mutation.published.element().1.word as u32 == END
                    }
                    &&& outcome@.1.is_some() ==> {
                        let empty = outcome@.1.unwrap();
                        let word = empty.stamp.element().1.word;
                        &&& old(access).after_empty(*final(access), self.tagged.actor_registration().1)
                        &&& word as u32 == END
                        &&& tag(word) < FROZEN
                        &&& selectors::authentic(empty.stamp.element().1, self.tagged.loc())
                        &&& empty.during(self.tagged.loc(), self.tagged.history_id(), word, old(vs)@, final(vs)@)
                    }
                },
                Err(word) => {
                    &&& *final(access) == *old(access)
                    &&& outcome@.0.is_none()
                    &&& outcome@.1.is_none()
                    &&& outcome@.2.is_some()
                    &&& outcome@.3.is_none() && outcome@.4.is_none()
                    &&& tag(word) == COHORT
                    &&& in_range(word, self.capacity())
                    &&& self.tagged.observes(word, outcome@.2.unwrap(), final(vs)@)
                },
            },
        opens_invariants [self.tagged.namespace(), self.banks[0].namespace(), self.banks[1].namespace(), authority.namespace()]
        no_unwind
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn detach_tagged(&self) -> Result<u32, u64> {
        proof_decl! { let ghost initial = vs@; }
        proof_decl! {
            let tracked mut cursor: Option<MarkObservation> = None;
            let ghost mut route = self.begin(initial);
            assert(counter.switches =~= route.0 && counter.misses =~= route.1);
            let ghost mut retries = 0nat;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.wf(), self.uses_roster(*authority), *access == *old(access),
                access.valid(), access.id() == self.tagged.actor_registration().0,
                self.path(route, initial, vs@, turns::floor(cursor)),
                counter.source() == Some(self.tagged.actor_registration().0), counter.visits() == counter.switches.len() + counter.misses.len(),
                retries == route.1.len(), counter.switches == route.0, counter.misses == route.1,
                cursor.is_some() ==> self.tagged.selected(cursor.unwrap().element().1.word, cursor.unwrap(), vs@),
                initial == old(vs)@, vs@.contains(initial),
        ))]
        loop {
            proof_decl! {
                self.prefix_work(route, initial, vs@, turns::floor(cursor));
                let tracked current_receipt;
                let ghost entering = vs@;
            }
            let current = {
                proof_with! { Tracked(&mut *vs), Tracked(cursor), Tracked(&mut *counter) => Tracked(current_receipt) }
                self.current_tagged()
            };
            proof_decl! {
                let tracked (receipt, Ghost(helps)) = current_receipt;
                route = self.visit(route, helps, initial, entering, vs@, turns::floor(cursor), receipt);
                let ghost selecting = vs@;
            }
            let word = match current {
                Ok(word) => word,
                Err(cohort) => {
                    return {
                        proof_with! { |= Tracked((None, None, Some(receipt), None, None, Ghost(route))) }
                        Err(cohort)
                    };
                }
            };
            let slot = low_index(word);
            if slot == END {
                proof_decl! {
                    let ghost before = vs@;
                    let tracked mut probe = Some(access.take_out());
                    let tracked sample;
                }
                let confirmed = {
                    proof_with! { Tracked(&mut *vs), Tracked(Some(&receipt)), Tracked(&mut probe), Tracked(None) => Tracked(sample) }
                    self.tagged.sample()
                };
                proof! { access.put_back(probe.tracked_unwrap()); }
                if confirmed == word {
                    proof! {
                        self.finish_path(route, initial, selecting, vs@, receipt.element().1, sample.stamp.element().1);
                        sample.bound_to_invocation(self.tagged.loc(), self.tagged.history_id(), confirmed,
                            initial, before, vs@, vs@);
                    }
                    return {
                        proof_with! { |= Tracked((None, Some(sample), None, None, None, Ghost(route))) }
                        Ok(END)
                    };
                }
                proof! {
                    counter.missed(receipt, sample.stamp, None, Some((sample, before, vs@)));
                    let event = (receipt, sample.stamp, None, Some((sample, before, vs@)));
                    assert(self.mismatch(event)) by { reveal(FastHead::mismatch); }
                    route = self.retry_path(route, initial, selecting, vs@, event);
                    retries = retries + 1;
                    cursor = Some(sample.stamp);
                }
                continue;
            }
            proof_decl! {
                let tracked edited;
                let ghost prior = vs@;
                let tracked token = access.take_out();
                let tracked actor_edit = TaggedActorEdit { authority: Some(authority), incoming: None, access: Some(token) };
            }
            let detached = {
                proof_with! { Tracked(&mut *vs), Tracked(None), Tracked(ChainEdit::Detach), Tracked(actor_edit), Tracked(&receipt) => Tracked(edited) }
                self.advance(word, END)
            };
            proof_decl! {
                let tracked (opt_mut, chain_res, actor_eff, _closure, Ghost(miss), reached) = edited;
                let tracked TaggedActorEffect { single: _, batch: eff_batch, access: eff_access } = actor_eff;
                access.put_back(eff_access.tracked_unwrap());
            }
            if detached {
                proof_decl! {
                    let tracked chain = chain_res.chain.tracked_unwrap();
                    let tracked removed = Some(chain);
                    let tracked detached_actors = eff_batch;
                    let tracked mutation = opt_mut.tracked_unwrap();
                }
                proof! {
                    mutation.extend(self.tagged.loc(), self.tagged.history_id(), prior, vs@, initial, vs@);
                    self.finish_path(route, initial, selecting, vs@, receipt.element().1, mutation.published.element().1);
                    removed.unwrap().preserve_view(self.tagged.directory(), mutation.event.store_message_view, vs@);
                    removed.unwrap().preserve_attached(self.tagged.attachment(), self.tagged.actor_registration().1, mutation.event.store_message_view, vs@);
                }
                return {
                    proof_with! { |= Tracked((removed, None, None, Some(mutation), detached_actors, Ghost(route))) }
                    Ok(slot)
                };
            }
            proof! {
                counter.missed(receipt, reached, Some(miss.unwrap().1), None);
                let event = (receipt, reached, Some(miss.unwrap().1), None);
                self.tagged.selected_stamp(reached.element().1.word, reached, vs@);
                assert(self.mismatch(event)) by { reveal(FastHead::mismatch); }
                route = self.retry_path(route, initial, selecting, vs@, event);
                retries = retries + 1;
                cursor = Some(reached);
            }
        }
    }
}
