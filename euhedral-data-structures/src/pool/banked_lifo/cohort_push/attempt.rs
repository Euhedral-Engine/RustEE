// verus: proven
//! A push attempt from the first census through revalidation and retry or publication.

#[cfg(verus_keep_ghost)]
use super::super::cohort_admission::progress::{Flights, retries};
#[cfg(verus_keep_ghost)]
use super::super::dispatch::SlotCustody;
#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::EpochRegistration;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::carries_raw_single;
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::{CohortPin, CohortSample, registered_epoch};
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::CohortReady;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, MarkObservation, RosterInvariant};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{RawActorRight, SlotActor};
#[cfg(verus_keep_ghost)]
use super::super::word::COHORT;
#[cfg(verus_keep_ghost)]
use super::super::word::UNINITIALIZED;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::{PushAttempt, PushHistory};
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(pushed =>
        with Tracked(cursor): Tracked<&mut super::super::trusted::slot_actors::RecordCounter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Tracked(input): Tracked<SlotCustody>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>, Tracked(prefix): Tracked<&Flights>,
            Ghost(attempts): Ghost<PushHistory<'a>>
            -> receipt: Tracked<PushAttempt<'a>>
        requires
            old(cursor).valid(self.slot_actor_id()), old(cursor).used() <= prefix.0.len(),
            old(cursor).visits() <= retries(*prefix),
            self.ordered_prefix(head, *prefix),
            attempts.len() == retries(*prefix),
            super::super::pin::growth::records(self, super::super::pin::growth::pending(attempts)),
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *roster),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.storage_ready(*ready), self.quota_layout(self.capacity()),
            cohort.instance_id() == head.fast.tagged.history_id(),
            tag(mark.element().1.word) == COHORT, head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.initial_epoch.initial_seen(old(view)@),
            self.holds_slot(slot, input, ActorPhase::Reserved(slot), old(view)@),
            input.0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
            slot < self.links@.len(), *node == self.links@[slot as int],
        ensures
            final(cursor).visits() == old(cursor).visits() + 1,
            final(cursor).valid(self.slot_actor_id()), final(cursor).index() == old(cursor).index(),
            !pushed ==> final(cursor).used() <= old(cursor).used() + if receipt@.delay.unwrap().0.is_some() { 1nat } else { 0nat },
            final(view)@.contains(old(view)@),
            if pushed {
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, 1int)
                &&& old(access).installed(*final(access), head.fast.tagged.actor_registration().1, slot)
            } else {
                *final(access) == *old(access)
            },
            receipt@.history.0 == *prefix,
            self.bounds_delays(head, receipt@.history, retries(*prefix)),
            receipt@.delay.is_some() == !pushed,
            !pushed ==> self.charged(head, *prefix, receipt@.delay.unwrap()),
            receipt@.witnessed(self, head, slot, input, old(view)@, final(view)@, pushed),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof records the counter borrowed by a raw pin"
    )]
    pub(in crate::pool::banked_lifo) fn try_push_cohort<'a>(
        &'a self,
        head: &LifoHead,
        node: &NextLink,
        slot: u32,
    ) -> bool {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_link(self, slot, link_ns);
            self.record_allocation_range(*ready);
            reveal(BankedLifo::reserved_candidate);
            let ghost entered = view@;
            let tracked initial;
            let tracked accounting = self.funded_delays(head, prefix, super::super::trusted::create_open_invariant_credit(),
                super::super::trusted::create_open_invariant_credit());
            let tracked (pin_grant, birth) = self.visit_prefix(cursor, prefix, &accounting.1);
            let ghost (log, counts) = accounting.0@;
            let ghost history = (*prefix, log);
        }
        let (expected, available, id) = {
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(roster), Tracked(&input.1),
            Ghost(slot), Ghost(link_ns), Tracked(prefix) => Tracked(initial) }
            self.sample_push(head)
        };
        proof_decl! {
            let ghost sampled = view@;
            let ghost pair = (available, id);
            let tracked floor = initial.census.tracked_borrow().record_snapshot();
            input.0.point.get_timestamp_monotonic(sampled, entered);
            input.0.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), entered, sampled);
            assert(id == self.encoding.empty_id() ==> available == 0);
        }
        if expected == self.empty() {
            proof_decl! {
                let tracked calls = self.slot_actor_catalog();
                let tracked (mut grant, mut epoch) = cursor.pay(calls, &accounting.1);
                let ghost active = super::super::cohort_admission::proof::verus::execution::start_push(
                    *self, *head, history, entered, super::super::pin::growth::pending(attempts));
                let tracked result;
            }
            let pushed = {
                proof_with! { Tracked(birth), Tracked(&mut epoch), Tracked(&mut grant), Tracked(&mut *view), Tracked(ready), Tracked(roster), Tracked(input),
                Tracked(&initial.stored), Tracked(Some(floor)), Ghost(link_ns), Tracked(access),
                Ghost(active) => Tracked(result) }
                self.try_first_push(head, node, slot, expected)
            };
            proof! { cursor.settle(calls, grant, epoch); }
            proof_decl! {
                let tracked delay = if pushed {
                    None
                } else {
                    reveal(BankedLifo::first_push_result);
                    if result.miss.is_some() {
                        Some(self.scan_delay(head, *prefix, &initial.stored, result.miss.tracked_borrow(),
                            initial.after, result.census, result.allocation.sweep.unwrap()))
                    } else {
                        let comparison = result.settlement.unwrap();
                        ThreadView::contains_trans(result.last_scan, result.reserved, sampled);
                        ThreadView::contains_trans(result.before_release, result.last_scan, sampled);
                        ThreadView::contains_trans(result.compared_from, result.before_release, sampled);
                        Some(self.compare_delay(head, *prefix, &initial, result.failed.tracked_borrow(),
                            comparison.comparison.before, sampled, result.compared_from, comparison.compared,
                            Some((result.allocation.claim.unwrap().revision, result.epoch_revision,
                                (input.1.instance_id(), input.1.key()), Some((result.retries, result.reserved, result.last_scan))))))
                    }
                };
                let tracked attempt = PushAttempt {
                    initial, history, counts, delay, sampled, pair, pin: None, checked: sampled, first: Some(result),
                    clear: None, extension: None, retry: result.retry,
                };
            }
            return {
                proof_with! { |= Tracked(attempt) }
                pushed
            };
        }
        proof_decl! {
            mark.element().1.preserve_links(entered, sampled);
            head.initial_epoch.forward_initial(entered, sampled);
            let tracked (owner, actor, raw) = input;
            let tracked validated;
        }
        let pinned = {
            proof_with! { Tracked(pin_grant), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(&initial), Tracked(&actor),
            Tracked(raw), Tracked(mark), Ghost(slot), Ghost(available), Ghost(link_ns) => Tracked(validated) }
            self.pin_for_push(head, expected, id)
        };
        proof_decl! {
            let ghost checked = view@;
            let ghost pin = Some(validated);
            validated.selector_read(self, initial, pair, actor, sampled, checked);
            owner.point.get_timestamp_monotonic(checked, sampled);
            owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), sampled, checked);
        }
        if !pinned {
            proof_decl! {
                let tracked delay = if validated.zero.is_some() {
                    let tracked zero = validated.zero.tracked_borrow();
                    self.selector_delay(head, *prefix, &initial.stored, &zero.later, zero.root)
                } else {
                    let tracked read = validated.sample.tracked_borrow();
                    let (entered, returned) = validated.sampled.unwrap();
                    self.compare_delay(head, *prefix, &initial, &read.message, read.before, sampled, entered, returned, None)
                };
                let tracked attempt = PushAttempt {
                    initial, history, counts, delay: Some(delay), sampled, pair, pin, checked, first: None, clear: None, extension: None,
                    retry: Some((owner, actor, validated.idle.tracked_unwrap())),
                };
            }
            return {
                proof_with! { |= Tracked(attempt) }
                false
            };
        }
        if available == 0 {
            proof_decl! { let tracked cleared; }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(validated), Tracked(actor),
            Tracked(None), Ghost(Some(slot)), Ghost(link_ns) => Tracked(cleared) }
            self.clear_pinned(head, expected, id);
            proof_decl! {
                owner.point.get_timestamp_monotonic(view@, checked);
                owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), checked, view@);
                let tracked root = &cleared.effects.root;
                ThreadView::contains_trans(root.entered, cleared.effects.settlement.finished(), checked);
                ThreadView::contains_trans(root.entered, checked, sampled);
                let tracked delay = if root.cas.roots.is_some() {
                    let tracked replacement = &root.cas.roots.tracked_borrow().1;
                    initial.after.get_timestamp_monotonic(root.entered, sampled);
                    initial.after.get_timestamp_loc(root.cas.before, root.entered);
                    if replacement.value().word == expected {
                        self.encoding.same_word((available, id), (0, self.encoding.empty_id()));
                    }
                    self.selector_delay(head, *prefix, &initial.stored, replacement, root.cas.before)
                } else {
                    self.compare_delay(head, *prefix, &initial, root.cas.failed.tracked_borrow(),
                        root.cas.before, sampled, root.entered, root.compared, None)
                };
                let tracked attempt = PushAttempt {
                    initial, history, counts, delay: Some(delay), sampled, pair, pin, checked, first: None, clear: Some(cleared), extension: None,
                    retry: Some((owner, cleared.actors.0, cleared.actors.1)),
                };
            }
            return {
                proof_with! { |= Tracked(attempt) }
                false
            };
        }
        proof_decl! {
            let tracked calls = self.slot_actor_catalog();
            let tracked (mut grant, epoch) = cursor.pay(calls, &accounting.1);
            let tracked result;
            let tracked observed = validated.sample.tracked_borrow().message.clone();
            let ghost read = validated.sample.unwrap();
            let ghost pin_entered = validated.sampled.unwrap().0;
            initial.after.get_timestamp_monotonic(pin_entered, sampled);
            initial.after.get_timestamp_loc(read.before, pin_entered);
            assert(initial.stored.key() <= observed.key());
        }
        let pushed = {
            proof_with! { Tracked(birth), Tracked(&mut grant), Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(roster), Tracked(validated),
            Tracked(owner), Tracked(actor), Tracked(floor), Ghost(link_ns), Tracked(access) => Tracked(result) }
            self.try_extend_push(head, node, slot, expected, available, id)
        };
        proof! { cursor.settle(calls, grant, epoch); }
        proof_decl! {
            let tracked delay = if pushed {
                None
            } else {
                reveal(BankedLifo::extended_push_result);
                if result.miss.is_some() {
                    Some(self.scan_delay(head, *prefix, &observed, result.miss.tracked_borrow(),
                        initial.after, result.census, result.allocation.sweep.unwrap()))
                } else {
                    let comparison = result.settlement.unwrap();
                    ThreadView::contains_trans(result.paid, checked, sampled);
                    ThreadView::contains_trans(result.reserved, result.paid, sampled);
                    ThreadView::contains_trans(result.compared_from, result.reserved, sampled);
                    Some(self.compare_delay(head, *prefix, &initial, result.failed.tracked_borrow(),
                        comparison.comparison.before, sampled, result.compared_from, comparison.compared,
                        Some((result.allocation.claim.unwrap().revision, None, (actor.instance_id(), actor.key()), None))))
                }
            };
            let tracked attempt = PushAttempt {
                initial, history, counts, delay, sampled, pair, pin, checked, first: None, clear: None, extension: Some(result), retry: result.retry,
            };
        }
        proof_with! { |= Tracked(attempt) }
        pushed
    }

    #[inline(always)]
    #[verus_spec(pinned =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(initial): Tracked<&CohortSample>,
            Tracked(actor): Tracked<&SlotActor>, Tracked(raw): Tracked<RawActorRight>,
            Tracked(mark): Tracked<&MarkObservation>, Ghost(slot): Ghost<u32>, Ghost(available): Ghost<u32>, Ghost(link_ns): Ghost<int>
            -> outcome: Tracked<CohortPin<'a>>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), self.storage_ready(*ready),
            cohort.instance_id() == head.fast.tagged.history_id(),
            tag(mark.element().1.word) == COHORT, head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.initial_epoch.initial_seen(old(view)@),
            self.encoding.valid(available, id), self.encoding.word(available, id) == expected, expected != UNINITIALIZED,
            available < self.capacity(), id != self.encoding.empty_id(),
            actor.instance_id() == self.slot_actor_id(), actor.value() == ActorPhase::Reserved(slot),
            raw.instance_id() == self.slot_actor_id(), raw.key() == actor.key(), raw.value().is_none(),
            initial.message.instance_id() == head.fast.tagged.record_log_id(),
            initial.before.loc() == head.fast.tagged.cohort_loc(),
            initial.stored.instance_id() == head.fast.tagged.record_log_id(), initial.stored.value().word == expected,
            id != FIRST_EPOCH ==> {
                &&& self.record_at(id) && initial.stored.value().identity.is_some()
                &&& initial.stored.value().publication.is_some()
                &&& initial.stored.value().publication.unwrap().binding.key == self.records@[id as int].key()
                &&& old(view)@.contains(initial.stored.value().publication.unwrap().view)
                &&& self.records@[id as int].ref_count().namespace() != head.fast.tagged.namespace()
            },
        ensures
            final(view)@.contains(old(view)@),
            outcome@.push_validation(self, *initial, (available, id), *actor, old(view)@, final(view)@),
            pinned == (outcome@.sample.is_some() && outcome@.sample.unwrap().message.value().word == expected),
            !pinned ==> {
                let idle = outcome@.idle.unwrap();
                &&& outcome@.idle.is_some() && idle.instance_id() == actor.instance_id()
                &&& idle.key() == actor.key() && idle.value().is_none()
            },
            pinned && available == 0 ==> self.pinned_clear_input(head, expected, id, ready, mark, outcome@,
                *actor, None, Some(slot), link_ns, final(view)@),
            pinned && available > 0 ==> {
                let observed = outcome@.sample.unwrap().message;
                &&& self.extension_settlement_input(id, ready, outcome@, *actor, slot, available, final(view)@)
                &&& head.fast.tagged.observes(mark.element().1.word, *mark, final(view)@)
                &&& head.initial_epoch.initial_seen(final(view)@)
                &&& observed.instance_id() == head.fast.tagged.record_log_id()
                &&& final(view)@.contains(observed.value().view)
                &&& observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id))
                &&& observed.value().publication.is_some() ==> {
                    let publication = observed.value().publication.unwrap();
                    &&& registered_epoch(publication, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& EpochRegistration::described_by(publication)
                }
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the revalidated record borrows the pool"
    )]
    fn pin_for_push<'a>(&'a self, head: &LifoHead, expected: u64, id: usize) -> bool {
        proof_decl! {
            reveal(CohortPin::push_validation);
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_inline_namespaces();
            self.record_allocation_range(*ready);
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked validated;
        }
        proof_decl! { let tracked mut recorded = super::super::pin::growth::PopJournal::new(self); }
        let pinned = {
            proof_with! { Tracked(rise), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(initial), Tracked(None), Tracked(actor),
            Tracked(raw), Ghost(link_ns), Ghost(available), Tracked(&mut recorded) => Tracked(validated) }
            self.pin(head, expected, id)
        };
        proof! {
            let checked = view@;
            let pair = (available, id);
            if validated.raw.is_some() {
                self.project_record_at(id);
            }
            if validated.raw.is_some() && validated.raw.unwrap().units.is_some() {
                carries_raw_single(validated.raw.unwrap().units.unwrap().token.multiset(), Some(actor.key()));
            }
            if pinned {
                mark.element().1.preserve_links(entered, checked);
                head.initial_epoch.forward_initial(entered, checked);
                let root = validated.sample.unwrap().message.value();
                root.decode(self.encoding, self.free_records.start_id(), pair);
                root.decode_tip(self.encoding, (self.link_directory(), self.capacity()), pair);
                root.decode_closure(self.encoding, head.fast.tagged.inline_registration(), pair);
                if id != FIRST_EPOCH {
                    self.project_record_at(id);
                    self.record_startup_namespaces(*ready, id);
                    let units = validated.pin.unwrap().units.unwrap();
                    let epoch = units.publication.value().epoch;
                    if epoch.birth.is_some() {
                        self.epoch_allocation_entry(*ready, epoch.index());
                    }
                }
                if root.debt.is_some() {
                    let debt = root.debt.unwrap();
                    debt.project_install();
                    if debt.units.is_some() {
                        let previous = debt.units.unwrap().publication.value();
                        let index = previous.binding.key.index;
                        self.free_records.registered_key(index);
                        self.project_record_at(index);
                        if previous.epoch.birth.is_some() {
                            self.confirm_counted_epoch_at(*ready, previous.epoch);
                        } else {
                            self.permanent_epoch_at(previous.epoch);
                        }
                    }
                }
            }
        }
        proof_with! { |= Tracked(validated) }
        pinned
    }
}
