// verus: proven
//! One admission attempt and one retry step for cohort removal.

#[cfg(verus_keep_ghost)]
use super::super::cohort_admission::progress::Flights;
#[cfg(verus_keep_ghost)]
use super::super::dispatch::SlotCustody;
#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::pin::growth::{self, PopJournal};
#[cfg(verus_keep_ghost)]
use super::super::tagged::{TaggedHead, cohort_encoding, tag};
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::root_epoch;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingPred, RecordSupport, UnitRow};
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::EpochLifetime;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::EpochAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::{carries_raw, carries_raw_single};
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::CohortPin;
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::{CohortReady, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{ActorPhase, BankedReady, RosterInvariant};
#[cfg(verus_keep_ghost)]
use super::super::word::COHORT;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::proof::{AdmitOutcome, CohortEmptySample, PopUpdate, RetainedPop, RetryOutcome};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) enum AdmitStep {
    Empty,
    Retry,
    Removed(u32),
    Retained(usize),
}

pub(super) enum RetryStep {
    Retry,
    Detached,
    Removed(u32),
}

impl BankedLifo {
    pub(in crate::pool::banked_lifo) open spec fn cohort_pop_ready(
        &self, head: &LifoHead, ready: BankedReady, cohort: CohortReady,
        mark: MarkObservation, roster: RosterInvariant, link_ns: int, view: ThreadView,
    ) -> bool {
        &&& head.uses(self, link_ns)
        &&& head.record_operations_ready(self, ready)
        &&& head.census_ready(self, roster)
        &&& self.storage_ready(ready)
        &&& cohort.instance_id() == head.fast.tagged.history_id()
        &&& tag(mark.element().1.word) == COHORT
        &&& head.fast.tagged.observes(mark.element().1.word, mark, view)
        &&& head.initial_epoch.initial_seen(view)
    }

    pub(in crate::pool::banked_lifo) proof fn carry_cohort_pop_ready(
        &self, head: &LifoHead, ready: BankedReady, cohort: CohortReady,
        mark: MarkObservation, roster: RosterInvariant, link_ns: int,
        earlier: ThreadView, later: ThreadView,
    )
        requires
            self.cohort_pop_ready(head, ready, cohort, mark, roster, link_ns, earlier),
            later.contains(earlier),
        ensures
            self.cohort_pop_ready(head, ready, cohort, mark, roster, link_ns, later),
    {
        mark.element().1.preserve_links(earlier, later);
        head.initial_epoch.forward_initial(earlier, later);
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_verify(rlimit(25))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(step =>
        with Tracked(cursor): Tracked<&mut super::super::trusted::slot_actors::RecordCounter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>, Tracked(pins): Tracked<&mut PopJournal>
            -> outcome: Tracked<AdmitOutcome<'a>>
        requires
            old(cursor).valid(self.slot_actor_id()), old(cursor).used() == 0, old(cursor).visits() == 0,
            old(pins).matches(self, old(pins).rows),
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
        ensures
            final(cursor).valid(self.slot_actor_id()), final(cursor).index() == old(cursor).index(),
            final(cursor).used() <= 1, step == AdmitStep::Retry ==> final(cursor).used() == 0,
            final(cursor).visits() <= 1, step == AdmitStep::Retry ==> final(cursor).visits() == 0,
            final(view)@.contains(old(view)@),
            match step {
                AdmitStep::Empty => {
                    &&& *final(pins) == *old(pins)
                    &&& old(access).after_empty(*final(access), head.fast.tagged.actor_registration().1)
                    &&& outcome@.empty.is_some()
                    &&& outcome@.removed.is_none()
                    &&& outcome@.retained.is_none()
                    &&& outcome@.empty.unwrap().witnessed(self, head, old(view)@, final(view)@)
                },
                AdmitStep::Retry => {
                    &&& *final(pins) == *old(pins)
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                    &&& outcome@.loss.is_some()
                    &&& head.evidence_of_change(outcome@.loss.unwrap(), old(view)@, final(view)@)
                    &&& *final(access) == *old(access)
                    &&& outcome@.empty.is_none() && outcome@.removed.is_none() && outcome@.retained.is_none()
                },
                AdmitStep::Removed(slot) => {
                    &&& outcome@.update.unwrap().winner(outcome@.trial, false)
                    &&& outcome@.update.unwrap().capture() == (false, final(pins).rows)
                    &&& final(pins).matches(self, old(pins).rows.push(outcome@.trial))
                    &&& outcome@.candidate.is_some() && self.reserved_candidate(outcome@.candidate.unwrap())
                    &&& outcome@.update.unwrap().comparison().is_some()
                    &&& outcome@.admission_cas.is_some()
                    &&& super::super::cohort_admission::proof::verus::system::successful(
                        head.fast.tagged.record_log_id(), outcome@.admission_cas.unwrap())
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                    &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -1int)
                    &&& outcome@.empty.is_none()
                    &&& outcome@.removed.is_some()
                    &&& outcome@.update.is_some()
                    &&& outcome@.update.unwrap().witnessed(self, head, slot, outcome@.removed.unwrap(), old(view)@, final(view)@)
                    &&& outcome@.retained.is_none()
                    &&& self.holds_slot(slot, outcome@.removed.unwrap(), ActorPhase::Returning(slot), final(view)@)
                    &&& outcome@.removed.unwrap().0.attached_to(
                        self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
                },
                AdmitStep::Retained(epoch_id) => {
                    &&& final(pins).matches(self, old(pins).rows.push(outcome@.trial))
                    &&& outcome@.candidate.is_some() ==> self.reserved_candidate(outcome@.candidate.unwrap())
                    &&& outcome@.admission_cas.is_some()
                    &&& super::super::cohort_admission::proof::verus::system::successful(
                        head.fast.tagged.record_log_id(), outcome@.admission_cas.unwrap())
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) > 0
                    &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -1int)
                    &&& outcome@.empty.is_none()
                    &&& outcome@.removed.is_none()
                    &&& outcome@.retained.is_some()
                    &&& outcome@.retained.unwrap().valid(self, head, epoch_id, final(view)@)
                },
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof returns a borrowed counted epoch in the retained state"
    )]
    pub(super) fn try_admit_pop<'a>(&'a self, head: &LifoHead) -> AdmitStep {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_inline_namespaces();
            self.record_allocation_range(*ready);
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked mut probe = Some(access.take_out());
            let tracked initial;
        }
        let expected = {
            proof_with! { Tracked(&mut *view), Tracked(cohort), Tracked(None), Tracked(None), Ghost((0u32, 0usize)), Tracked(None), Tracked(&mut probe), Tracked(None) => Tracked(initial) }
            head.fast.tagged.current()
        };
        let (available, id) = self.encoding.unpack(expected);
        proof! {
            reveal(TaggedHead::sampled_access);
            assert(cohort_encoding(head.fast.tagged.capacity()).word(available, id) == expected);
            access.put_back(probe.tracked_unwrap());
        }
        if available == 0 {
            return {
                proof_decl! {
                    assert(cohort_encoding(head.fast.tagged.capacity()).word(0, id) == expected);
                    let tracked empty = CohortEmptySample { sample: initial, id, entered, exited: view@ };
                    let tracked outcome = AdmitOutcome { trial: (None, None), admission_cas: None, candidate: None, loss: None, empty: Some(empty), removed: None, update: None, retained: None };
                }
                proof_with! { |= Tracked(outcome) }
                AdmitStep::Empty
            };
        }
        let claimed_word = self.encoding.pack(available - 1, id);
        proof_decl! { let ghost checked = view@; let tracked admission; }
        let claimed = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Ghost((available, id)), Tracked(roster), Tracked(access) => Tracked(admission) }
            self.claim_pop(head, expected, claimed_word)
        };
        if !claimed {
            return {
                proof_decl! {
                    let tracked loss = head.lost_admission(&initial, &admission.0, entered, checked, view@);
                    let tracked outcome = AdmitOutcome { trial: (None, None), admission_cas: None, candidate: None, loss: Some(loss), empty: None, removed: None, update: None, retained: None };
                }
                proof_with! { |= Tracked(outcome) }
                AdmitStep::Retry
            };
        }
        proof_decl! {
            let ghost claimed_at = view@;
            mark.element().1.preserve_links(entered, claimed_at);
            head.initial_epoch.forward_initial(entered, claimed_at);
            let ghost admission_cas = Some((admission.0, checked, claimed_at));
            let tracked (cas, pop_opt, actors_opt, direct_opt) = admission;
            let tracked (_observed, following) = cas.roots.tracked_unwrap();
            let tracked prior_debt = cas.prior_debt;
            let tracked (mut ticket, handle_in) = pop_opt.tracked_unwrap();
            let tracked (mut actor, mut idle) = actors_opt.tracked_unwrap();
            let tracked direct = direct_opt.tracked_unwrap();
            let ghost selected = root_epoch(head.fast.tagged.inline_registration(), following.value().publication);
            if id != FIRST_EPOCH {
                self.project_record_at(id);
                self.record_startup_namespaces(*ready, id);
                let ghost pub_val = following.value().publication.unwrap();
                if pub_val.epoch.birth.is_some() {
                    self.confirm_counted_epoch_at(*ready, pub_val.epoch);
                } else {
                    self.permanent_epoch_at(pub_val.epoch);
                }
                let ghost units = handle_in.value().record().unwrap();
                assert(units.acquired(self.records@[id as int].ref_count(), claimed_at, 1));
            }
            let tracked (support_opt, handle_keep) = if id != FIRST_EPOCH {
                (Some(RecordSupport { raw: None, member: Some(handle_in) }), None)
            } else { (None, Some(handle_in)) };
            let tracked read_epoch;
        }
        let epoch_id = {
            proof_decl! {
                let tracked support_ref = if id != FIRST_EPOCH { Some(support_opt.tracked_borrow()) } else { None };
            }
            proof_with! { Tracked(&mut *view), Tracked(support_ref), Ghost(1u64) => Tracked(read_epoch) }
            self.record_epoch(id)
        };
        proof_decl! {
            let tracked mut handle = if id != FIRST_EPOCH {
                support_opt.tracked_unwrap().member.tracked_unwrap()
            } else {
                handle_keep.tracked_unwrap()
            };
            let ghost after_epoch = view@;
            mark.element().1.preserve_links(claimed_at, after_epoch);
            head.initial_epoch.forward_initial(claimed_at, after_epoch);
            let ghost key = handle.key();
            if id != FIRST_EPOCH {
                let ghost pub_val = following.value().publication.unwrap();
                if epoch_id != FIRST_EPOCH {
                    self.confirm_counted_epoch_at(*ready, pub_val.epoch);
                    self.epoch_allocation_entry(*ready, epoch_id);
                    self.project_counted_epoch(epoch_id, pub_val.epoch);
                } else {
                    self.permanent_epoch_at(pub_val.epoch);
                    self.project_epoch_identity(epoch_id, pub_val.epoch);
                }
                handle.value().record().unwrap().forward(self.records@[id as int].ref_count(), claimed_at, after_epoch, 1);
                if prior_debt.is_some() {
                    let ghost debt = prior_debt.unwrap().value();
                    debt.project_install();
                    if debt.units.is_some() {
                        let ghost prior = debt.units.unwrap().publication.value();
                        let ghost p_idx = prior.binding.key.index;
                        self.free_records.registered_key(p_idx);
                        self.project_record_at(p_idx);
                        if prior.epoch.birth.is_some() {
                            self.confirm_counted_epoch_at(*ready, prior.epoch);
                        } else {
                            self.permanent_epoch_at(prior.epoch);
                        }
                    }
                }
            } else {
                self.permanent_epoch_at(selected.identity);
                self.project_epoch_identity(FIRST_EPOCH, selected.identity);
            }
            let tracked commit = if prior_debt.is_some() { Some(prior_debt.tracked_borrow()) } else { None };
        }
        proof! {
            if id != FIRST_EPOCH {
                let tracked credit = create_open_invariant_credit();
                let tracked backing = self.allocator_backing();
                let tracked records = ready.borrow_records();
                open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked units = BackingPred::member_record(&registered, &handle);
                    units.publication.value().binding.matches_directory(&self.free_records, id, &units.registry, records);
                });
            }
        }
        proof_decl! { let ghost mut candidate = None; let ghost mut trial = (None, None); }
        if available == 1 {
            proof_decl! { let tracked cleared; }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(&following),
            Tracked((ticket, handle)), Tracked((actor, idle)), Tracked(commit), Ghost(link_ns) => Tracked(cleared) }
            self.clear_admitted_pop(head, claimed_word, id);
            proof_decl! {
                let tracked ((ret_ticket, ret_handle), (ret_actor, ret_idle), _, _, _, _) = cleared;
                pins.append(self, trial);
                ticket = ret_ticket;
                handle = ret_handle;
                actor = ret_actor;
                idle = ret_idle;
            }
        } else {
            proof_decl! {
                let tracked observed = self.slot_actor_catalog().inspect().1.get();
                let tracked (_, birth) = cursor.visit(self.slot_actor_catalog(), &observed);
                let tracked mut grant = cursor.immediate(self.slot_actor_catalog());
                let tracked counter = read_epoch.1;
                ActorPhase::holds_own_member(key);
                let tracked removal;
            }
            let removed = {
                proof_with! { Tracked(birth), Tracked(&mut grant), Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(&following),
                Tracked((ticket, handle)), Tracked(None), Tracked(counter), Tracked(commit),
                Ghost(None), Tracked(actor), Tracked(roster), Ghost(link_ns), Tracked(None), Tracked(&mut *pins) => Tracked(removal) }
                self.remove_pinned(head, claimed_word, available - 1, id, epoch_id)
            };
            proof! {
                trial = (removal.proposed, None);
                pins.append(self, (removal.proposed, None));
                if removal.allocation.claim.is_some() {
                    candidate = Some((removal.allocation.claim.unwrap().revision, None,
                        (actor.instance_id(), actor.key()), None));
                    assert(self.reserved_candidate(candidate.unwrap()));
                }
            }
            if let Some(top) = removed {
                proof_decl! {
                    let tracked credit = create_open_invariant_credit();
                    let tracked backing = self.allocator_backing();
                    let tracked catalog = self.slot_actor_catalog();
                    let tracked settled = removal.settled.tracked_unwrap();
                    let tracked enrolled = removal.actor.tracked_unwrap();
                    let tracked moved;
                }
                proof! {
                    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                        BackingPred::opened(backing.constant(), &registered);
                        moved = BackingPred::checkout_enrolled(&mut registered, catalog, enrolled, &settled, key, top, Some(direct));
                    });
                }
                proof_decl! {
                    let ghost update = PopUpdate::Root(removal.comparison.unwrap(),
                        removal.compared.unwrap().0, removal.compared.unwrap().1, false, pins.rows);
                    update.confirm(trial, false, following.value());
                    let tracked custody = (removal.owner.tracked_unwrap(), moved, idle);
                    let tracked outcome = AdmitOutcome { trial, admission_cas, candidate, loss: None, empty: None, removed: Some(custody), update: Some(update), retained: None };
                }
                return {
                    proof_with! { |= Tracked(outcome) }
                    AdmitStep::Removed(top)
                };
            }
            proof_decl! {
                let tracked ((ret_ticket, ret_handle), _) = removal.retry.tracked_unwrap();
                ticket = ret_ticket;
                handle = ret_handle;
                actor = removal.actor.tracked_unwrap();
            }
        }
        proof_decl! {
            let ghost before_retain = view@;
            head.initial_epoch.forward_initial(after_epoch, before_retain);
            let tracked (retained_pop) = {
                let tracked mut charge_opt = None;
                let tracked mut direct_keep = None;
                let tracked mut inline_opt = None;
                let tracked epochs_ref = ready.borrow_epochs();
                let tracked epochs_opt = if epoch_id != FIRST_EPOCH { Some(epochs_ref) } else { None };
                if epoch_id != FIRST_EPOCH {
                    let tracked charge = self.take_epoch_charge(ready, direct, create_open_invariant_credit());
                    self.confirm_direct_pop_charge(*ready, epoch_id, handle.key().epoch, Some(charge));
                    charge_opt = Some(charge);
                } else {
                    self.confirm_direct_pop_charge(*ready, FIRST_EPOCH, handle.key().epoch, None);
                    inline_opt = Some(EpochLifetime::inline(&head.initial_epoch, before_retain));
                    direct_keep = Some(direct);
                    if id != FIRST_EPOCH {
                        let ghost permanent = head.initial_epoch.inline_publication(before_retain);
                        assert(permanent.reset == head.fast.tagged.inline_registration().inline_reset.unwrap());
                    }
                }
                (charge_opt, direct_keep, inline_opt, epochs_opt)
            };
            let tracked (charge_opt, direct_keep, inline_opt, epochs_opt) = retained_pop;
            let tracked inline_ref = if epoch_id == FIRST_EPOCH { Some(inline_opt.tracked_borrow()) } else { None };
            let tracked retained;
        }
        proof_with! { Tracked(&mut *view), Tracked(inline_ref), Tracked(handle), Tracked(charge_opt), Tracked(epochs_opt) => Tracked(retained) }
        self.retain_epoch_from_record(id, epoch_id);
        proof_decl! {
            let tracked (mut lifetime, units_opt, departing_handle, epoch_cell) = retained;
            let ghost retained_at = view@;
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
            let tracked (row_opt, direct_handle) = if id != FIRST_EPOCH {
                (Some(UnitRow { release: None, departing: Some(departing_handle) }), None)
            } else { (None, Some(departing_handle)) };
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(units_opt), Tracked(records), Tracked(epochs),
        Ghost(None), Tracked(None), Tracked(None), Tracked(row_opt), Tracked(None) => Tracked(released) }
        self.release_record(id, 1);
        proof_decl! {
            let tracked final_handle = if id != FIRST_EPOCH {
                released.7.tracked_unwrap().direct.tracked_unwrap()
            } else {
                direct_handle.tracked_unwrap()
            };
            lifetime.forward(retained_at, view@);
            head.initial_epoch.forward_initial(before_retain, view@);
            ActorPhase::holds_own_member(final_handle.key());
            let tracked direct_actor = self.uncount_released(actor, &final_handle, create_open_invariant_credit());
            self.project_epoch_identity(epoch_id, lifetime.identity());
            let tracked state = RetainedPop {
                lifetime, pop: (ticket, final_handle), actors: (direct_actor, idle),
                direct: direct_keep, floor: following, epoch_cell,
            };
        }
        proof! {
            if epoch_id == FIRST_EPOCH {
                let tracked perm = EpochAccess::Permanent;
                head.initial_epoch.reset_cursor_loc(&perm, view@,
                    create_open_invariant_credit(), create_open_invariant_credit());
                let ghost permanent = head.initial_epoch.inline_publication(view@);
                assert(permanent.reset == head.fast.tagged.inline_registration().inline_reset.unwrap());
            } else {
                let tracked cell = *state.epoch_cell.tracked_borrow();
                self.project_counted_epoch(epoch_id, state.lifetime.identity());
                let tracked pin = state.lifetime.borrow_pin(view@);
                cell.project_counted_reset(pin);
                let tracked access = EpochAccess::Counted(pin);
                cell.reset_cursor_loc(&access, view@,
                    create_open_invariant_credit(), create_open_invariant_credit());
            }
            assert(state.valid(self, head, epoch_id, view@));
        }
        proof_decl! {
            let tracked outcome = AdmitOutcome { trial, admission_cas, candidate, loss: None, empty: None, removed: None, update: None, retained: Some(state) };
        }
        proof_with! { |= Tracked(outcome) }
        AdmitStep::Retained(epoch_id)
    }

    #[inline(always)]
    #[verus_verify(rlimit(50))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(step =>
        with Tracked(cursor): Tracked<&mut super::super::trusted::slot_actors::RecordCounter>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Tracked(state): Tracked<RetainedPop<'a>>,
            Ghost(link_ns): Ghost<int>, Tracked(prefix): Tracked<&Flights>, Tracked(pins): Tracked<&mut PopJournal>
            -> outcome: Tracked<RetryOutcome<'a>>
        requires
            old(cursor).valid(self.slot_actor_id()), old(cursor).used() <= prefix.0.len() + 1,
            old(cursor).visits() <= super::super::cohort_admission::progress::retries(*prefix) + 1,
            old(pins).matches(self, old(pins).rows),
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            state.valid(self, head, epoch_id, old(view)@), self.ordered_prefix(head, *prefix),
        ensures
            final(cursor).visits() == old(cursor).visits() + 1,
            final(cursor).valid(self.slot_actor_id()), final(cursor).index() == old(cursor).index(),
            final(view)@.contains(old(view)@),
            final(pins).matches(self, old(pins).rows.push(outcome@.trial)),
            match step {
                RetryStep::Retry => {
                    &&& outcome@.delay.is_some() && self.charged(head, *prefix, outcome@.delay.unwrap())
                    &&& final(cursor).used() <= old(cursor).used() + if outcome@.delay.unwrap().0.is_some() { 1nat } else { 0nat }
                    &&& outcome@.removed.is_none()
                    &&& outcome@.retained.is_some()
                    &&& outcome@.retained.unwrap().valid(self, head, epoch_id, final(view)@)
                },
                RetryStep::Detached => {
                    &&& outcome@.removed.is_none()
                    &&& outcome@.retained.is_some()
                    &&& outcome@.retained.unwrap().valid(self, head, epoch_id, final(view)@)
                    &&& outcome@.retained.unwrap().cursor_visible(final(view)@)
                },
                RetryStep::Removed(slot) => {
                    &&& outcome@.update.unwrap().winner(outcome@.trial, true)
                    &&& outcome@.update.unwrap().capture() == (true, final(pins).rows)
                    &&& outcome@.candidate.is_some() && self.reserved_candidate(outcome@.candidate.unwrap())
                    &&& outcome@.update.unwrap().comparison().is_some()
                    &&& outcome@.removed.is_some()
                    &&& outcome@.update.is_some()
                    &&& outcome@.update.unwrap().witnessed(self, head, slot, outcome@.removed.unwrap(), old(view)@, final(view)@)
                    &&& outcome@.retained.is_none()
                    &&& self.holds_slot(slot, outcome@.removed.unwrap(), ActorPhase::Returning(slot), final(view)@)
                    &&& outcome@.removed.unwrap().0.attached_to(
                        self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
                },
            },
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof threads a borrowed counted epoch across retries"
    )]
    pub(super) fn try_retry_pop<'a>(&'a self, head: &LifoHead, epoch_id: usize) -> RetryStep {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_inline_namespaces();
            self.record_allocation_range(*ready);
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked accounting = self.retained_prefix(head, prefix, super::super::trusted::create_open_invariant_credit(),
                super::super::trusted::create_open_invariant_credit());
            let tracked (pin_grant, birth) = self.visit_prefix(cursor, prefix, &accounting.1);
            let tracked previous = self.previous_delay(head, prefix);
            let tracked RetainedPop { mut lifetime, pop, actors, direct, floor, epoch_cell } = state;
            let tracked (actor, idle) = actors;
            let tracked initial;
        }
        let expected = {
            proof_with! { Tracked(&mut *view), Tracked(cohort), Tracked(Some(&floor)), Tracked(None), Ghost((0u32, 0usize)), Tracked(None), Tracked(&mut None), Tracked(previous.0) => Tracked(initial) }
            head.fast.tagged.current()
        };
        let (available, id) = self.encoding.unpack(expected);
        if expected == self.empty() {
            proof_decl! {
                self.encoding.same_word((available, id), (0u32, self.encoding.empty_id()));
                initial.message.value().decode(self.encoding, self.free_records.start_id(), (0u32, self.encoding.empty_id()));
                assert(initial.message.value().rooted_epoch(head.fast.tagged.inline_registration()).is_none());
                assert(initial.departed.is_some());
                let tracked next = RetainedPop { lifetime, pop, actors: (actor, idle), direct, floor, epoch_cell };
                state.after_read(next, self, head, epoch_id, entered, view@);
                let ghost trial = (None, None);
                pins.append(self, trial);
                let tracked outcome = RetryOutcome { trial, candidate: None, delay: None, removed: None, update: None, retained: Some(next) };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                RetryStep::Detached
            };
        }
        proof_decl! {
            let ghost sampled_at = view@;
            initial.message.value().decode(self.encoding, self.free_records.start_id(), (available, id));
            if id != FIRST_EPOCH {
                self.project_record_at(id);
                self.record_startup_namespaces(*ready, id);
            }
            let tracked confirmed;
        }
        let pinned = {
            proof_with! { Tracked(pin_grant), Tracked(&mut *view), Tracked(ready), Tracked(cohort), Tracked(&initial),
            Tracked(Some(&floor)), Tracked(&actor), Tracked(idle), Ghost(link_ns), Ghost(available), Tracked(&mut *pins) => Tracked(confirmed) }
            self.pin(head, expected, id)
        };
        proof_decl! {
            // The journal takes the physical pin. Its checked projection
            // is returned separately through the retry outcome.
            let ghost actual = pins.pending.1;
            let ghost seen = growth::observation(id, confirmed.raw);
        }
        if !pinned {
            proof_decl! {
                let tracked delay = if confirmed.zero.is_some() {
                    let tracked zero = confirmed.zero.tracked_borrow();
                    self.selector_delay(head, *prefix, &initial.stored, &zero.later, zero.root)
                } else {
                    let tracked read = confirmed.sample.tracked_borrow();
                    let (before, after) = confirmed.sampled.unwrap();
                    self.compare_delay(head, *prefix, &initial, &read.message, read.before, sampled_at, before, after, None)
                };
                let tracked next = RetainedPop { lifetime, pop, actors: (actor, confirmed.idle.tracked_unwrap()), direct, floor, epoch_cell };
                state.after_read(next, self, head, epoch_id, entered, view@);
                let ghost trial = (None, seen);
                pins.append(self, (None, actual));
                let tracked outcome = RetryOutcome { trial, candidate: None, delay: Some(delay), removed: None, update: None, retained: Some(next) };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                RetryStep::Retry
            };
        }
        proof_decl! {
            let ghost pinned_at = view@;
            let ghost read = confirmed.sample.unwrap();
            let ghost (entered_pin, returned_pin) = confirmed.sampled.unwrap();
            initial.before_validation(read.before, sampled_at, entered_pin, returned_pin, read.message.key());
            let tracked CohortPin { mut pin, sample, sampled, idle: pin_idle, raw: pin_raw, released: pin_released, zero: pin_zero } = confirmed;
            let tracked mut raw_support_opt = if id != FIRST_EPOCH {
                let tracked mut raw_pin = pin.tracked_unwrap();
                let tracked units = raw_pin.units;
                raw_pin.units = None;
                pin = Some(raw_pin);
                Some(RecordSupport { raw: units, member: None })
            } else { None };
            let tracked read_epoch;
        }
        let found = {
            proof_decl! {
                let tracked support_ref = if id != FIRST_EPOCH { Some(raw_support_opt.tracked_borrow()) } else { None };
            }
            proof_with! { Tracked(&mut *view), Tracked(support_ref), Ghost(1u64) => Tracked(read_epoch) }
            self.record_epoch(id)
        };
        proof_decl! {
            let ghost after_epoch = view@;
            let tracked mut raw_units_opt = if id != FIRST_EPOCH {
                raw_support_opt.tracked_unwrap().raw
            } else { None };
            let tracked records = ready.borrow_records();
            let tracked epochs = ready.borrow_epochs();
        }
        if found != epoch_id {
            proof_decl! {
                let tracked sample_val = sample.tracked_unwrap();
                let ghost inline = head.fast.tagged.inline_registration();
                let ghost floor_epoch = floor.value().rooted_epoch(inline).unwrap();
                sample_val.message.value().decode(self.encoding, self.free_records.start_id(), (available, id));
                self.project_epoch_identity(epoch_id, lifetime.identity());
                if id == FIRST_EPOCH {
                    self.permanent_epoch_at(inline.identity);
                    self.project_epoch_identity(FIRST_EPOCH, inline.identity);
                }
                assert(sample_val.message.value().rooted_epoch(inline).is_some());
                assert(sample_val.message.value().rooted_epoch(inline).unwrap().identity.index() == found);
                assert(floor_epoch.identity.index() == epoch_id);
                assert(sample_val.departed.is_some());
                floor_epoch.forward_cursor(sampled.unwrap().1, after_epoch);
                let ghost raw_actor = if id != FIRST_EPOCH { Some(actor.key()) } else { None };
                if id != FIRST_EPOCH {
                    let tracked units = raw_units_opt.tracked_borrow();
                    units.forward(self.records@[id as int].ref_count(), pinned_at, after_epoch, 1);
                    let ghost ep = units.publication.value().epoch;
                    if ep.birth.is_some() {
                        self.confirm_counted_epoch_at(*ready, ep);
                    } else {
                        self.permanent_epoch_at(ep);
                    }
                    carries_raw_single(units.token.multiset(), raw_actor);
                }
                let tracked released;
            }
            proof_with! { Tracked(&mut *view), Tracked(raw_units_opt), Tracked(records), Tracked(epochs),
            Ghost(raw_actor), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released) }
            self.release_record(id, 1);
            proof_decl! {
                let tracked returned_idle = if id == FIRST_EPOCH { pin_idle.tracked_unwrap() } else { released.1.tracked_unwrap() };
                floor_epoch.forward_cursor(after_epoch, view@);
                let tracked next = RetainedPop { lifetime, pop, actors: (actor, returned_idle), direct, floor, epoch_cell };
                state.after_read(next, self, head, epoch_id, entered, view@);
                let ghost trial = (None, seen);
                pins.append(self, (None, actual));
                let tracked outcome = RetryOutcome { trial, candidate: None, delay: None, removed: None, update: None, retained: Some(next) };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                RetryStep::Detached
            };
        }
        proof_decl! {
            lifetime.forward(entered, after_epoch);
            mark.element().1.preserve_links(entered, after_epoch);
            head.initial_epoch.forward_initial(entered, after_epoch);
            let tracked sample_val = sample.tracked_unwrap();
            sample_val.message.value().decode(self.encoding, self.free_records.start_id(), (available, id));
            sample_val.message.value().decode_tip(self.encoding, (self.link_directory(), self.capacity()), (available, id));
            sample_val.message.value().decode_closure(self.encoding, head.fast.tagged.inline_registration(), (available, id));
            if id != FIRST_EPOCH {
                let tracked units = raw_units_opt.tracked_borrow();
                units.forward(self.records@[id as int].ref_count(), pinned_at, after_epoch, 1);
                carries_raw_single(units.token.multiset(), Some(actor.key()));
                units.publication.value().binding.matches_directory(&self.free_records, id, &units.registry, records);
                self.published_epoch_at(ready, units);
                if epoch_id != FIRST_EPOCH {
                    self.epoch_allocation_entry(*ready, epoch_id);
                    self.project_counted_epoch(epoch_id, units.publication.value().epoch);
                    let tracked cell = *epoch_cell.tracked_borrow();
                    let tracked count = *read_epoch.1.tracked_borrow();
                    cell.agree_retained_record_epoch(count, units, &lifetime,
                        after_epoch, 1, create_open_invariant_credit(), create_open_invariant_credit());
                } else {
                    self.permanent_epoch_at(units.publication.value().epoch);
                }
            }
            if sample_val.debt.is_some() {
                let ghost debt = sample_val.debt.unwrap().value();
                debt.project_install();
                if debt.units.is_some() {
                    let ghost prior = debt.units.unwrap().publication.value();
                    let ghost p_idx = prior.binding.key.index;
                    self.free_records.registered_key(p_idx);
                    self.project_record_at(p_idx);
                    if prior.epoch.birth.is_some() {
                        self.confirm_counted_epoch_at(*ready, prior.epoch);
                    } else {
                        self.permanent_epoch_at(prior.epoch);
                    }
                }
            }
        }
        if available == 0 {
            proof_decl! {
                if id != FIRST_EPOCH {
                    let tracked mut raw_pin = pin.tracked_unwrap();
                    raw_pin.units = raw_units_opt;
                    pin = Some(raw_pin);
                }
                let tracked restored_pin = CohortPin {
                    pin, sample: Some(sample_val), sampled, idle: pin_idle,
                    raw: pin_raw, released: pin_released, zero: pin_zero,
                };
                let tracked cleared;
            }
            proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(restored_pin),
            Tracked(actor), Tracked(Some((pop, lifetime))), Ghost(None), Ghost(link_ns) => Tracked(cleared) }
            self.clear_pinned(head, expected, id);
            proof_decl! {
                let tracked (ret_pop, ret_lifetime) = cleared.retry.tracked_unwrap();
                head.initial_epoch.forward_initial(after_epoch, view@);
                let tracked next = RetainedPop {
                    lifetime: ret_lifetime, pop: ret_pop, actors: cleared.actors, direct, floor, epoch_cell,
                };
                let ghost trial = (None, seen);
                pins.append(self, (None, actual));
                let tracked outcome = RetryOutcome { trial, candidate: None, delay: None, removed: None, update: None, retained: Some(next) };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                RetryStep::Detached
            };
        }
        proof_decl! {
            let tracked (mut grant, epoch_grant) = cursor.pay(self.slot_actor_catalog(), &accounting.1);
            let tracked commit = if sample_val.debt.is_some() { Some(sample_val.debt.tracked_borrow()) } else { None };
            let tracked counter = read_epoch.1;
            let ghost raw_actor = if id != FIRST_EPOCH { Some(actor.key()) } else { None };
            let ghost key = pop.1.key();
            ActorPhase::holds_own_member(key);
            let tracked removal;
        }
        let removed = {
            proof_with! { Tracked(birth), Tracked(&mut grant), Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(&sample_val.message),
            Tracked(pop), Tracked(raw_units_opt), Tracked(counter), Tracked(commit),
            Ghost(raw_actor), Tracked(actor), Tracked(roster), Ghost(link_ns), Tracked(previous.1), Tracked(&mut *pins) => Tracked(removal) }
            self.remove_pinned(head, expected, available, id, epoch_id)
        };
        proof! { cursor.settle(self.slot_actor_catalog(), grant, epoch_grant); }
        if let Some(top) = removed {
            proof_decl! {
                let ghost candidate = Some((removal.allocation.claim.unwrap().revision, None,
                    (actor.instance_id(), actor.key()), None));
                let ghost removed_at = view@;
                let tracked owner = removal.owner.tracked_unwrap();
                let tracked direct_actor = removal.actor.tracked_unwrap();
                let tracked returned_idle = if id == FIRST_EPOCH {
                    pin_idle.tracked_unwrap()
                } else {
                    removal.raw_permit.tracked_unwrap()
                };
                lifetime.forward(after_epoch, removed_at);
                if epoch_id != FIRST_EPOCH {
                    let tracked prior = lifetime.replace_permit(removal.epoch_permit, removed_at);
                    assert(prior.is_none());
                }
                let tracked released_epoch;
            }
            proof_with! { Tracked(&mut *view), Tracked(lifetime), Tracked(epochs) => Tracked(released_epoch) }
            self.release_epoch(epoch_id);
            proof_decl! {
                let tracked right = if epoch_id == FIRST_EPOCH {
                    direct.tracked_unwrap()
                } else {
                    let tracked charge = released_epoch.tracked_unwrap().into_charge();
                    self.restore_epoch_charge(ready, charge, direct_actor.key(), create_open_invariant_credit())
                };
                let tracked catalog = self.slot_actor_catalog();
                catalog.expose(&direct_actor);
                assert(top < catalog.capacity());
                let tracked returning = catalog.checkout(direct_actor.key(), key, top, direct_actor, right);
                owner.point.get_timestamp_monotonic(view@, removed_at);
                owner.preserve_attachment(self.attachment(), top as nat, head.actor_ordinal(), removed_at, view@);
                let ghost trial = (removal.proposed, seen);
                pins.append(self, (removal.proposed, actual));
                let ghost update = PopUpdate::Root(removal.comparison.unwrap(),
                    removal.compared.unwrap().0, removal.compared.unwrap().1, true, pins.rows);
                update.confirm(trial, true, read.message.value());
                let tracked outcome = RetryOutcome { trial, candidate, delay: None, removed: Some((owner, returning, returned_idle)), update: Some(update), retained: None };
            }
            return {
                proof_with! { |= Tracked(outcome) }
                RetryStep::Removed(top)
            };
        }
        proof_decl! {
            let ghost after_remove = view@;
            let tracked delay = if removal.miss.is_some() {
                self.scan_delay(head, *prefix, &sample_val.message, removal.miss.tracked_borrow(),
                    initial.after, removal.census, removal.allocation.sweep.unwrap())
            } else {
                let tracked cas = removal.comparison.tracked_borrow();
                let (before, after) = removal.compared.unwrap();
                ThreadView::contains_trans(after_epoch, pinned_at, sampled_at);
                ThreadView::contains_trans(before, after_epoch, sampled_at);
                self.compare_delay(head, *prefix, &initial, cas.failed.tracked_borrow(),
                    cas.before, sampled_at, before, after, Some((removal.allocation.claim.unwrap().revision, None,
                        (actor.instance_id(), actor.key()), None)))
            };
            let tracked (retry_pop, retry_units) = removal.retry.tracked_unwrap();
            let tracked retry_actor = removal.actor.tracked_unwrap();
            if id != FIRST_EPOCH {
                let tracked units = retry_units.tracked_borrow();
                let ghost ep = units.publication.value().epoch;
                if ep.birth.is_some() {
                    self.confirm_counted_epoch_at(*ready, ep);
                } else {
                    self.permanent_epoch_at(ep);
                }
                carries_raw(units.token.multiset(), raw_actor);
            }
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(retry_units), Tracked(records), Tracked(epochs),
        Ghost(raw_actor), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released) }
        self.release_record(id, 1);
        proof_decl! {
            let tracked returned_idle = if id == FIRST_EPOCH { pin_idle.tracked_unwrap() } else { released.1.tracked_unwrap() };
            lifetime.forward(after_epoch, view@);
            head.initial_epoch.forward_initial(after_epoch, view@);
            let tracked next = RetainedPop {
                lifetime, pop: retry_pop, actors: (retry_actor, returned_idle), direct, floor, epoch_cell,
            };
            let ghost trial = (removal.proposed, seen);
            pins.append(self, (removal.proposed, actual));
            let tracked outcome = RetryOutcome { trial, candidate: None, delay: Some(delay), removed: None, update: None, retained: Some(next) };
        }
        proof_with! { |= Tracked(outcome) }
        RetryStep::Retry
    }
}
