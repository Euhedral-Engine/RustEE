// verus: proven
//! One attempt of cohort drain: claim the root budget, clear the closed root, seal the cursor, and detach the suffix.

#[cfg(verus_keep_ghost)]
use super::super::cohort_remove::CohortEmptySample;
#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::tagged::{TaggedHead, cohort_encoding};
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::root_epoch;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{BackingPred, RecordSupport};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::top;
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::{CursorUser, EpochAccess};
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::{CohortReady, MarkObservation};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{BankedReady, RosterInvariant};
use super::super::word::cursor;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::proof::{DetachAttempt, checkout_drain_actors, returning_actors};
use core::sync::atomic::Ordering::AcqRel;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::range_set_properties;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) enum DetachStep {
    Empty,
    Retry,
    Detached(u32),
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_verify(rlimit(30))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(step =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(cohort): Tracked<&CohortReady>, Tracked(mark): Tracked<&MarkObservation>,
            Tracked(roster): Tracked<&RosterInvariant>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> outcome: Tracked<DetachAttempt>
        requires
            self.cohort_pop_ready(head, *ready, *cohort, *mark, *roster, link_ns, old(view)@),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
        ensures
            final(view)@.contains(old(view)@),
            match step {
                DetachStep::Empty => {
                    &&& *final(access) == *old(access)
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == 0
                    &&& outcome@.empty.is_some()
                    &&& outcome@.chain.is_none()
                    &&& outcome@.actors.is_none()
                    &&& outcome@.empty.unwrap().witnessed(self, head, old(view)@, final(view)@)
                },
                DetachStep::Retry => {
                    &&& outcome@.loss.is_some()
                    &&& head.evidence_of_change(outcome@.loss.unwrap(), old(view)@, final(view)@)
                    &&& *final(access) == *old(access)
                    &&& outcome@.empty.is_none()
                    &&& outcome@.chain.is_none()
                    &&& outcome@.actors.is_none()
                },
                DetachStep::Detached(first) => {
                    &&& outcome@.admission_cas.is_some()
                    &&& super::super::cohort_admission::proof::verus::system::successful(
                        head.fast.tagged.record_log_id(), outcome@.admission_cas.unwrap())
                    &&& old(access).private() ==> old(access).order(head.fast.tagged.actor_registration().1) == outcome@.chain.unwrap().order
                    &&& old(access).scoped() ==> final(access).observation().prior[head.fast.tagged.actor_registration().1] == outcome@.chain.unwrap().order
                    &&& old(access).private() ==> old(access).count(head.fast.tagged.actor_registration().1) == outcome@.chain.unwrap().order.len()
                    &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, -(outcome@.chain.unwrap().order.len() as int))
                    &&& outcome@.empty.is_none()
                    &&& outcome@.chain.is_some()
                    &&& outcome@.actors.is_some()
                    &&& {
                        let chain = outcome@.chain.unwrap();
                        &&& chain.order.len() > 0
                        &&& chain.order.len() <= self.capacity()
                        &&& top(chain.order) == first
                        &&& first < self.capacity()
                        &&& chain.valid(self.link_directory(), final(view)@)
                        &&& chain.attached(self.attachment(), head.actor_ordinal(), final(view)@)
                        &&& returning_actors(chain.order, outcome@.actors.unwrap(), self.slot_actor_id())
                    }
                },
            },
    )]
    pub(super) fn try_detach_cohort(&self, head: &LifoHead) -> DetachStep {
        proof_decl! {
            head.project_cohort(self, link_ns);
            head.project_actor_ordinal();
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_inline_namespaces();
            head.project_links(self, link_ns);
            self.record_allocation_range(*ready);
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked mut probe = if access.private() { Some(access.take_out()) } else { None };
            let tracked initial;
        }
        let expected = {
            proof_with! { Tracked(&mut *view), Tracked(cohort), Tracked(None), Tracked(None), Ghost((0u32, 0usize)), Tracked(None), Tracked(&mut probe), Tracked(None) => Tracked(initial) }
            head.fast.tagged.current()
        };
        let (available, id) = self.encoding.unpack(expected);
        proof! {
            reveal(TaggedHead::sampled_access);
            if probe.is_some() {
                assert(cohort_encoding(head.fast.tagged.capacity()).word(available, id) == expected);
                access.put_back(probe.tracked_unwrap());
            }
        }
        if available == 0 {
            return {
                proof_decl! {
                    assert(cohort_encoding(head.fast.tagged.capacity()).word(0, id) == expected);
                    let tracked empty = CohortEmptySample { sample: initial, id, entered, exited: view@ };
                    let tracked outcome = DetachAttempt { admission_cas: None, loss: None, empty: Some(empty), chain: None, actors: None };
                }
                proof_with! { |= Tracked(outcome) }
                DetachStep::Empty
            };
        }
        // Take the availability budget as a drain pin. The admitted pops own the
        // prefix and consume at most that prefix while the cut is being installed.
        let closed = self.encoding.pack(0, id);
        proof_decl! { let ghost checked = view@; let tracked claimed_receipt; }
        let claimed = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Ghost((available, id)), Tracked(roster), Tracked(access) => Tracked(claimed_receipt) }
            self.claim_drain(head, expected, closed)
        };
        if !claimed {
            return {
                proof_decl! {
                    let tracked loss = head.lost_admission(&initial, &claimed_receipt.0, entered, checked, view@);
                    let tracked outcome = DetachAttempt { admission_cas: None, loss: Some(loss), empty: None, chain: None, actors: None };
                }
                proof_with! { |= Tracked(outcome) }
                DetachStep::Retry
            };
        }
        proof_decl! {
            let ghost claimed_at = view@;
            mark.element().1.preserve_links(entered, claimed_at);
            head.initial_epoch.forward_initial(entered, claimed_at);
            let ghost admission_cas = Some((claimed_receipt.0, checked, claimed_at));
            let tracked (cas, drain_opt, actors_opt) = claimed_receipt;
            let tracked (_previous, following) = cas.roots.tracked_unwrap();
            let tracked prior_debt = cas.prior_debt;
            let tracked drain = drain_opt.tracked_unwrap();
            let tracked actors = actors_opt.tracked_unwrap();
            let ghost drain_key = drain.1.key();
            let ghost origin = following.value().closure.unwrap().epoch;
            if id != FIRST_EPOCH {
                self.project_record_at(id);
                self.record_startup_namespaces(*ready, id);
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
            }
            if origin.identity.birth.is_some() {
                self.confirm_counted_epoch_at(*ready, origin.identity);
                self.epoch_allocation_entry(*ready, origin.identity.index());
            } else {
                self.permanent_epoch_at(origin.identity);
            }
            if id != FIRST_EPOCH {
                let tracked credit = create_open_invariant_credit();
                let tracked backing = self.allocator_backing();
                let tracked records = ready.borrow_records();
                open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                    BackingPred::opened(backing.constant(), &registered);
                    let tracked units = BackingPred::member_record(&registered, &drain.1);
                    units.publication.value().binding.matches_directory(&self.free_records, id, &units.registry, records);
                });
            }
            range_set_properties(0nat, self.capacity() as nat);
            assert(actors.dom().subset_of(Set::<nat>::range(0, self.capacity() as nat))) by {
                assert forall|actor_id: nat| #[trigger] actors.dom().contains(actor_id) implies
                    Set::<nat>::range(0, self.capacity() as nat).contains(actor_id) by {}
            };
            assert(!actors.dom().is_empty());
            assert(actors.dom().contains(actors.dom().choose()));
            let tracked commit_ref = match &prior_debt {
                Some(debt) => Some(debt),
                None => None,
            };
            let tracked cleared;
        }
        proof_with! {
            Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(&following),
            Tracked(drain), Tracked(actors), Tracked(commit_ref), Ghost(link_ns) => Tracked(cleared)
        }
        self.clear_admitted_drain(head, closed, id);
        proof_decl! {
            let ghost cleared_at = view@;
            let tracked (drain, actors, _adopted, _root, Ghost(reset), _settlement, _) = cleared;
            let tracked (entitlement, member) = drain;
            let tracked (support_opt, member_keep) = if id != FIRST_EPOCH {
                (Some(RecordSupport { raw: None, member: Some(member) }), None)
            } else {
                (None, Some(member))
            };
            let tracked epoch_read;
        }
        let epoch_id = {
            proof_decl! {
                let tracked live = match &support_opt {
                    Some(support) => Some(support),
                    None => None,
                };
            }
            proof_with! { Tracked(&mut *view), Tracked(live), Ghost(available as u64) => Tracked(epoch_read) }
            self.record_epoch(id)
        };
        let epoch = self.epoch(head, epoch_id);
        proof_decl! {
            let ghost after_epoch = view@;
            if id != FIRST_EPOCH {
                self.project_record_at(id);
            }
            if epoch_id != FIRST_EPOCH {
                self.confirm_counted_epoch_at(*ready, origin.identity);
                self.epoch_allocation_entry(*ready, epoch_id);
                self.project_counted_epoch(epoch_id, origin.identity);
            } else {
                self.permanent_epoch_at(origin.identity);
                self.project_epoch_identity(epoch_id, origin.identity);
            }
            let tracked backing = self.allocator_backing();
            let tracked cursor_access = if epoch_id == FIRST_EPOCH {
                epoch.forward_initial(entered, after_epoch);
                EpochAccess::Permanent
            } else {
                let tracked count = *epoch_read.1.tracked_borrow();
                let tracked support = support_opt.tracked_borrow();
                support.snapshot().unwrap().forward(count, cleared_at, after_epoch, available as u64);
                EpochAccess::Record(count, support, backing, available as u64)
            };
            epoch.project_record_access(cursor_access, after_epoch);
            assert(epoch.access_reset(cursor_access) == reset);
            epoch.keep_cursor_publication(cursor_access, cleared_at, after_epoch);
            let tracked user = CursorUser::Drain(&entitlement);
            let tracked fetched;
        }
        let current = {
            proof_with! { Tracked(&mut *view), Tracked(&cursor_access), Tracked(&user) => Tracked(fetched) }
            epoch.fetch_or_cursor(u64::from(available) << 32, AcqRel)
        };
        let sealed = cursor(current as u32, available);
        proof_decl! {
            let ghost after_fetch = view@;
            let tracked (_, observed) = fetched;
            let ghost mask: u64 = (available as u64) << 32;
            let ghost obs_word: u64 = observed.word;
            assert(mask != 0) by (bit_vector)
                requires available > 0, mask == (available as u64) << 32,;
            assert(obs_word == sealed) by (bit_vector)
                requires
                    available > 0,
                    mask == (available as u64) << 32,
                    obs_word == current | mask,
                    ((obs_word >> 32) as u32) == ((mask >> 32) as u32),
                    sealed == (((available as u64) << 32) | ((current as u32) as u64)),
                ;
            assert((sealed >> 32) as u32 == available) by (bit_vector)
                requires sealed == (((available as u64) << 32) | ((current as u32) as u64)),;
            assert(following.value().rooted_epoch(head.fast.tagged.inline_registration()) == Some(origin));
            head.fast.tagged.confirm_adopted_binding(
                &following, &observed.binding, create_open_invariant_credit(),
            );
            let tracked member_for_drain = if id != FIRST_EPOCH {
                support_opt.tracked_unwrap().member.tracked_unwrap()
            } else {
                member_keep.tracked_unwrap()
            };
            let ghost handle_snap = member_for_drain;
            let tracked drain_for_finish = (entitlement, member_for_drain);
            let tracked drain_access = if epoch_id == FIRST_EPOCH {
                epoch.forward_initial(after_epoch, after_fetch);
                EpochAccess::Permanent
            } else {
                let tracked count = *epoch_read.1.tracked_borrow();
                handle_snap.value().record().unwrap().forward(count, cleared_at, after_fetch, available as u64);
                EpochAccess::DrainRecord { count, backing, handle: handle_snap, amount: available as u64 }
            };
            epoch.project_record_access(drain_access, after_fetch);
            assert(epoch.access_reset(drain_access) == epoch.access_reset(cursor_access));
            assert(epoch.access_identity(drain_access) == epoch.access_identity(cursor_access));
            assert(epoch.can_access(drain_access, after_fetch));
            assert(epoch.cursor_published(drain_access, after_fetch));
            assert(observed.ready(epoch, drain_access, after_fetch));
            if id != FIRST_EPOCH {
                drain_for_finish.1.value().record().unwrap().forward(
                    self.records@[id as int].ref_count(), cleared_at, after_fetch, available as u64,
                );
            }
            let tracked finished;
        }
        let first = {
            proof_with! {
                Tracked(&mut *view), Tracked(ready), Tracked(&drain_access), Tracked(&observed),
                Tracked(drain_for_finish), Ghost(link_ns) => Tracked(finished)
            }
            self.finish_drain(epoch, id, sealed, available)
        };
        proof_decl! {
            let tracked (chain, settled, suffix_info) = finished;
            let ghost (_installed, suffix_view) = suffix_info@;
            chain.preserve_view(self.link_directory(), suffix_view, view@);
            chain.preserve_attached(self.attachment(), head.actor_ordinal(), suffix_view, view@);
            chain.bound_to_directory(self.link_directory(), view@, self.capacity());
            let tracked catalog = self.slot_actor_catalog();
            let tracked returned_actors = checkout_drain_actors(
                create_open_invariant_credit(), backing, catalog, &settled, drain_key, chain.order, actors,
            );
            let tracked outcome = DetachAttempt { admission_cas, loss: None,
                empty: None,
                chain: Some(chain),
                actors: Some(returned_actors),
            };
        }
        proof_with! { |= Tracked(outcome) }
        DetachStep::Detached(first)
    }
}
