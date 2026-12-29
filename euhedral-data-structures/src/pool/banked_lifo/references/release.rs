// verus: proven
//! Releasing reference-count units and issuing evidence for a predecessor checkout.

use super::ReferenceCount;
#[cfg(verus_keep_ghost)]
use super::pin_limit;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::backings::{
    BackingInvariant, BackingPred, CountDebit, DebitToken, UnitRow,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::refs_history::{
    advance_traffic, apply_ref_update, preserve_history_bound,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::refs_model::{
    CleanBirth, EscrowRight, RawRetainer, RecordDecrement, RecordLease, ReferenceUnits,
    ZeroReferenceCount, carries_raw, raw_unit, release_debt_cover,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::rejected_records::{
    RejectedHandoff, covers_handoff, project_live_raw_lanes, update_rejected_lanes,
};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::slot_actors::RawLane;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::{
    RawActorRight, SlotActorCatalog, lemma_multiset_empty_len, wrapping_sub,
};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::multiset::group_multiset_axioms;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::{
    DebtCountRelease, MemberDecrement, PredecessorPayment,
};

verus! {

broadcast use {group_view_history, group_thread_view_axioms, group_multiset_axioms};

pub(in crate::pool::banked_lifo) open spec fn count_release_units(
    ordinary: Option<ReferenceUnits>, checkout: Option<PredecessorPayment>,
) -> ReferenceUnits {
    if checkout.is_some() { checkout.unwrap().snapshot() } else { ordinary.unwrap() }
}

} // verus!

#[verus_verify]
impl ReferenceCount {
    #[inline]
    #[verus_spec(before =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ordinary): Tracked<Option<ReferenceUnits>>, Tracked(backing): Tracked<&BackingInvariant>,
            Tracked(raw): Tracked<Option<&SlotActorCatalog>>, Ghost(actor): Ghost<Option<nat>>,
            Tracked(unspent): Tracked<Option<EscrowRight>>, Tracked(checkout): Tracked<Option<PredecessorPayment>>,
            Tracked(member): Tracked<Option<&UnitRow>>
            -> receipt: Tracked<(Option<(ZeroReferenceCount, RecordLease)>, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>,
                Option<RawActorRight>, Ghost<Option<RawRetainer>>, Option<RejectedHandoff>, Option<DebtCountRelease>, Option<CleanBirth>, Option<MemberDecrement>, Option<DebitToken>)>
        requires self.wf(),
            ordinary.is_some() != checkout.is_some(),
            member.is_some() ==> actor.is_none() && ordinary.is_some() && member.unwrap().included_in(ordinary.unwrap()),
            {
                let held = count_release_units(ordinary, checkout);
                &&& held.acquired(self, old(vs)@, amount)
                &&& carries_raw(held.token.multiset(), actor)
            },
            checkout.is_some() ==> checkout.unwrap().owns_original() && actor.is_none() && unspent.is_none(),
            raw.is_some() == actor.is_some(),
            unspent.is_some() ==> {
                &&& actor.is_none()
                &&& {
                    let held = count_release_units(ordinary, checkout);
                    unspent.unwrap().instance_id() == self.id() && unspent.unwrap().key() == held.birth
                        && held.publication.value().initial_references() == amount
                }
            },
            raw.is_some() ==> (raw.unwrap().id(), raw.unwrap().capacity()) == self.slot_catalog(),
            backing.namespace() != self.namespace(),
            backing.constant() == (self.key().budget.0, self.backing_id(), self.slot_catalog().0),
        ensures ({
            let (prior, after, event) = receipt@.1@;
            let held = count_release_units(ordinary, checkout);
            &&& receipt@.8.is_some() == (before > amount)
            &&& receipt@.8.is_some() ==> {
                let issued = receipt@.8.unwrap();
                &&& issued.instance_id() == self.backing_id()
                &&& issued.element() == CountDebit::for_release((held.publication.instance_id(), held.birth), amount, actor, member)
                &&& issued.element().amount() + (if actor.is_some() { 1nat } else { 0nat }) == amount
            }
            &&& receipt@.7.is_some() == member.is_some()
            &&& member.is_some() ==> {
                let row = *member.unwrap();
                let sealed = receipt@.7.unwrap();
                let zero = if receipt@.0.is_some() { Some(receipt@.0.unwrap().0.receipt) } else { None };
                let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                &&& sealed.covers(row.key(), row.unit().unwrap(), row.departing.is_some())
                &&& sealed.decrement() == (RecordDecrement { subject, zero, before, prior, after, event, view: final(vs)@ })
            }
            &&& receipt@.5.is_some() == checkout.is_some()
            &&& receipt@.5.is_some() ==> {
                let count = receipt@.5.unwrap();
                let zero = if receipt@.0.is_some() { Some(receipt@.0.unwrap().0.receipt) } else { None };
                let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                &&& count.units() == checkout.unwrap().snapshot()
                &&& count.actor() == checkout.unwrap().actor()
                &&& count.instance_id() == checkout.unwrap().instance_id() && count.key() == checkout.unwrap().key()
                &&& count.entered() == old(vs)@ && count.amount() == amount
                &&& count.decrement() == (RecordDecrement { subject, zero, before, prior, after, event, view: final(vs)@ })
            }
            &&& final(vs)@.contains(old(vs)@)
            &&& amount <= before
            &&& prior.loc() == self.loc() && after.loc() == self.loc()
            &&& prior.hist().contains_timestamp(held.birth)
            &&& prior.hist().thread_view(held.birth) == held.publication.value().view
            &&& held.birth <= event.load_timestamp
            &&& prior.hist().is_max_timestamp(event.load_timestamp)
            &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
            &&& event.success_order == Ordering::AcqRel
            &&& event.failure_order.is_none() && event.weak.is_none()
            &&& update_success(prior, after, old(vs)@, final(vs)@, before,
                (before - amount) as u64, Ordering::AcqRel, event)
            &&& receipt@.2.is_some() == (actor.is_some()
                && !(receipt@.0.is_some() && receipt@.0.unwrap().0.rejected_birth().is_some()))
            &&& receipt@.2.is_some() ==> {
                let permit = receipt@.2.unwrap();
                &&& permit.instance_id() == self.slot_catalog().0 && permit.key() == actor.unwrap()
                &&& permit.value() == if receipt@.0.is_some() {
                    Some(RawLane::of(held.publication.value().binding, held.birth))
                } else { None }
            }
            &&& receipt@.6.is_some() == (receipt@.2.is_some() && receipt@.0.is_some())
            &&& receipt@.6.is_some() ==> {
                let clean = receipt@.6.unwrap();
                &&& clean.well_formed() && clean.birth() == held.birth
                &&& RawLane::of(held.publication.value().binding, held.birth).origin == (clean.model.id(), held.birth)
            }
            &&& receipt@.3@.is_some() == (unspent.is_some() && before > amount)
            &&& receipt@.4.is_some() == receipt@.3@.is_some()
            &&& receipt@.3@.is_some() ==> {
                let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                let dec = RecordDecrement { subject, zero: None, before, prior, after, event, view: final(vs)@ };
                &&& receipt@.3@.unwrap().witnessed(dec, self.slot_catalog(), amount)
                &&& covers_handoff(receipt@.4.unwrap(), self.backing_id(), dec, receipt@.3@.unwrap())
            }
            &&& receipt@.0.is_some() == (before == amount)
            &&& receipt@.0.is_some() ==> {
                let (zero, lease) = receipt@.0.unwrap();
                &&& zero.ready(self, final(vs)@)
                &&& zero.point == after
                &&& zero.receipt.value().0 == event.load_timestamp + 1
                &&& zero.receipt.value().1 == event.store_message_view
                &&& zero.receipt.value().2.is_some() == zero.retiring.is_some()
                &&& zero.retiring.is_some() ==> {
                    let row = zero.retiring.unwrap();
                    &&& row.instance_id() == self.backing_id()
                    &&& row.value().catalog == self.slot_catalog().0
                    &&& row.key() == (self.id(), held.birth)
                    &&& row.value().birth == held.birth
                    &&& row.value().raw.is_none() && row.value().binding == lease.binding()
                    &&& actor.is_some() && row.value().retiring_actor == actor
                    &&& zero.receipt.value().2 == Some((held.birth, lease.binding(), actor.unwrap()))
                }
                &&& lease.binding() == held.publication.value().binding
                &&& zero.can_return(lease.binding().occupation, Some(self.backing_id()))
                &&& lease.writer_matches()
                &&& lease.registered()
                &&& lease.fields().seen(final(vs)@)
                &&& lease.fields().same_publication(held.publication.value().fields)
                &&& lease.epoch_identity() == held.publication.value().epoch
                &&& lease.owns_epoch(final(vs)@)
                &&& lease.epoch().unwrap().reset() == held.publication.value().epoch_reset
                &&& lease.epoch().unwrap().backing() == held.publication.value().epoch_backing
                &&& lease.epoch().unwrap().idle()
            }
        }),
        opens_invariants [self.namespace(), backing.namespace()]
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn release(&self, amount: u64) -> u64 {
        proof_decl! {
            let tracked zero;
            let ghost evidence;
            let tracked returned;
            let ghost retained;
            let tracked handoff;
            let tracked count_release;
            let tracked member_release;
            let tracked charge;
            let tracked clean;
            let tracked (held, payment) = if checkout.is_some() {
                let tracked (units, obligation) = checkout.tracked_unwrap().release_parts();
                (units, Some(obligation))
            } else {
                (ordinary.tracked_unwrap(), None)
            };
        }
        let value = verus_exec_expr! {{
            let value;
            open_atomic_invariant!(backing.inner() => registered => {
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked (mut point, (mut state, (mut writes, (mut rejected, (account, prior_payments))))) = contents;
                    let ghost before = point;
                    let ghost caller = vs@;
                    let (word, Ghost(event)) = self.atomic.fetch_sub_wrapping(amount, Ordering::AcqRel, Tracked(vs), Tracked(&mut point));
                    value = word;
                    proof {
                        let old_region = state.value().region;
                        assert(held.token.multiset().count(held.token.multiset().choose()) > 0);
                        self.model.borrow().live_refs(held.token.multiset(), held.birth, &state, &held.token);
                        assert(old_region.first == held.birth);
                        self.model.borrow().current_publication(held.birth, held.publication.value(), &state, &held.publication);
                        assert(before.hist().contains_timestamp(held.birth));
                        held.point.get_timestamp_loc(before, caller);
                        let read = event.load_timestamp;
                        assert(read >= old_region.first);
                        assert(before.hist().contains_timestamp(read));
                        assert(before.hist().value(read) == word);
                        assert(word != 0);
                        assert(read == old_region.last) by {
                            if read < old_region.last {
                                assert(before.hist().contains_timestamp(read + 1));
                            }
                        }
                        assert(word >= amount);
                        assert(event.load_message_view.contains(state.value().start_view));
                        let next = wrapping_sub(word, amount);
                        assert(next == word - amount) by (bit_vector) requires word >= amount, next == (word - amount) as u64,;
                        let region = apply_ref_update(before, point, old_region, word, next, event);
                        let tracked paid = advance_traffic(before, point, old_region.last, region.last, event.load_timestamp + 1,
                            next, event.store_message_view, self.slot_catalog(), prior_payments, None);
                        preserve_history_bound(before, point, event.load_timestamp + 1, next, event.store_message_view,
                            pin_limit(self.slot_catalog().1));
                        self.log.borrow().append(event.load_timestamp + 1, next, event.store_message_view, &mut writes);
                        let old_model = state.value();
                        BackingPred::project_rejected_census(registered);
                        let census = BackingPred::rejected_census(registered);
                        let key = (self.id(), held.birth);
                        let lane = RawLane::of(held.publication.value().binding, held.birth);
                        self.model.borrow().coverage_not_future(&state);
                        if rejected.is_none() {
                            registered.0.no_live_rejected_row(&registered.1.0, self.model.borrow(), &state);
                        }
                        if unspent.is_some() {
                            let tracked right = unspent.tracked_borrow();
                            self.model.borrow().observe_unspent_escrow(held.birth, &state, right);
                            assert(old_model.birth_count == amount);
                            assert(!old_model.escrowed);
                            assert(word > amount ==> !old_model.raw.dom().is_empty());
                        }

                        let debt = old_model.lease.unwrap().fields().debt;
                        let held_units = held.token.multiset();
                        self.model.borrow().observe_raw_pins(&state);
                        if actor.is_some() {
                            let raw = raw_unit(held_units, actor.unwrap());
                            assert(held_units.count(raw) == 1);
                            assert(old_model.units.count(raw) > 0);
                            assert(old_model.raw.dom().contains(actor.unwrap()));
                        }
                        let left = old_model.units.sub(held_units);
                        release_debt_cover(debt, old_model.units, held_units, event.load_message_view, caller,
                            event.store_message_view, held.birth);
                        let tracked mut charged;
                        if word == amount {
                            let old_lease = state.value().lease.unwrap();
                            let published_fields = held.publication.value().fields;
                            assert(held_units.add(left) =~= old_model.units);
                            assert(left.len() == 0);
                            lemma_multiset_empty_len(left);
                            if old_model.rejected {
                                self.model.borrow().observe_rejected_raw(&state);
                                let actor_key = old_model.raw.dom().choose();
                                let pin = old_model.raw_units[actor_key];
                                assert(held_units =~= old_model.units);
                                assert(held_units.count(pin) == 1);
                                assert(actor == Some(actor_key));
                            }
                            assert(debt.seen(event.store_message_view));
                            let published_view = state.value().start_view;
                            let tracked (Tracked(receipt), Tracked(mut lease), Tracked(right), Tracked(retired)) = self.model.borrow().release_last(
                                held.token.multiset(), region, event.store_message_view, actor, &mut state, held.token,
                            );
                            charged = if actor.is_some() {
                                let tracked mut right = right;
                                Some(right.tracked_remove(actor.unwrap()))
                            } else { None };
                            clean = if actor.is_some() && !old_model.rejected {
                                Some(CleanBirth { model: self.model.borrow().clone(), token: retired })
                            } else { None };
                            assert(lease == old_lease);
                            debt.forward(event.store_message_view, vs@);
                            published_fields.forward(published_view, vs@);
                            lease.forward_epoch(published_view, vs@);
                            assert(lease.fields().seen(vs@));
                            if lease.epoch_identity().birth.is_some() {
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked active = lease.replace_epoch_permit(None, vs@).tracked_unwrap();
                                let tracked idle = BackingPred::free_record(&mut registered, active,
                                    self.model.borrow(), &state, self.key(), held.birth);
                                let tracked _ = lease.replace_epoch_permit(Some(idle), vs@);
                            }
                            let tracked retiring = if rejected.is_some() {
                                let tracked row = rejected.tracked_unwrap();
                                let tracked update = self.model.borrow().register_coverage_update(&mut state);
                                let tracked final_right = charged.tracked_take();
                                registered.1.1.0.0.observed_raw_lane(final_right.key(), Some(lane), &final_right, &registered.1.1.1.0);
                                Some(registered.0.apply_coverage(&mut registered.1.0, row, update, Some(final_right)))
                            } else { None };
                            rejected = None;
                            zero = Some((ZeroReferenceCount::from_count(receipt, point, retiring), lease));
                        } else {
                            let tracked right = self.model.borrow().release_some(
                                held.token.multiset(), region, actor, &mut state, held.token);
                            charged = if actor.is_some() {
                                let tracked mut right = right;
                                Some(right.tracked_remove(actor.unwrap()))
                            } else { None };
                            zero = None;
                            clean = None;
                        }
                        let prior_raw = BackingPred::raw_accounts(registered);
                        returned = if charged.is_some() {
                            let tracked right = charged.tracked_unwrap();
                            assert(right == old_model.raw[actor.unwrap()]);
                            let tracked catalog = raw.tracked_unwrap();
                            catalog.observed_raw_lane(actor.unwrap(), Some(lane), &right, &registered.1.1.1.0);
                            if word == amount {
                                Some(right)
                            } else {
                                Some(catalog.finish_raw_pin(actor.unwrap(), lane, right, &mut registered.1.1.1.0))
                            }
                        } else {
                            None
                        };
                        if unspent.is_some() && word > amount {
                            assert(state.value().raw == old_model.raw);
                            let tracked birth = self.model.borrow().reject(held.birth, &mut state, unspent.tracked_unwrap());
                            let tracked (row, receipt) = registered.0.hand_off(&mut registered.1.0, birth, self.model.borrow(), &state);
                            rejected = Some(row);
                            handoff = Some(receipt);
                            assert(state.value().raw == old_model.raw);
                            let raw_actor = state.value().raw.dom().choose();
                            let subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                            let decrement = RecordDecrement { subject, zero: None, before: word, prior: before, after: point,
                                event, view: vs@ };
                            retained = Some(RawRetainer::capture(self.model.borrow(), &state, raw_actor, decrement, amount));
                        } else {
                            retained = None;
                            handoff = None;
                            if rejected.is_some() {
                                let tracked row = rejected.tracked_unwrap();
                                self.model.borrow().observe_rejected_raw(&state);
                                let tracked update = self.model.borrow().register_coverage_update(&mut state);
                                rejected = Some(registered.0.apply_coverage(&mut registered.1.0, row, update, None));
                            }
                        }
                        if rejected.is_some() {
                            let actors = state.value().raw_units.dom();
                            self.model.borrow().observe_rejected_raw(&state);
                            project_live_raw_lanes(&registered.1.1.0.0, &registered.1.1.1.0, self.model.borrow(), &state, actors);
                        }
                        let cleared = if returned.is_some() && word != amount { actor } else { None };
                        let next_census = BackingPred::rejected_census(registered);
                        assert(next_census.0.remove(key) =~= census.0.remove(key));
                        if cleared.is_some() {
                            let id = cleared.unwrap();
                            assert(next_census.1.remove(id) =~= census.1.remove(id));
                        }
                        update_rejected_lanes(census, next_census, key, cleared);
                        let tracked account = if word == amount {
                            charge = None;
                            None
                        } else {
                            let tracked prior = account.tracked_unwrap();
                            registered.0.current_account(prior.key(), prior.value(), &registered.1.1.1.1.0, &prior);
                            let debit = CountDebit::for_release(prior.value().publication, amount, actor, member);
                            if member.is_some() {
                                let assigned = member.unwrap().unit().unwrap().token.multiset();
                                let available = held.token.multiset();
                                assert(assigned.add(available.sub(assigned)) =~= available);
                            }
                            assert(debit.amount() + (if actor.is_some() { 1nat } else { 0nat }) == amount);
                            let tracked (Tracked(changed), Tracked(issued)) = registered.0.count_changed(
                                prior.key(), prior.value(), super::RecordAccount::of(self.id(), state.value()),
                                debit, &mut registered.1.1.1.1.0, prior);
                            charge = Some(issued);
                            Some(changed)
                        };
                        member_release = if member.is_some() {
                            let ghost subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                            let ghost zero_message = if zero.is_some() { Some(zero.unwrap().0.receipt) } else { None };
                            let ghost decrement = RecordDecrement {
                                subject, zero: zero_message, before: word, prior: before, after: point, event, view: vs@,
                            };
                            Some(MemberDecrement::capture(member.tracked_unwrap(), held, decrement, self, amount, caller))
                        } else { None };
                        count_release = if payment.is_some() {
                            let tracked paying = payment.tracked_unwrap();
                            let ghost subject = ((held.publication.instance_id(), held.birth), held.publication.value());
                            let ghost zero_message = if zero.is_some() { Some(zero.unwrap().0.receipt) } else { None };
                            let ghost decrement = RecordDecrement {
                                subject, zero: zero_message, before: word, prior: before, after: point, event, view: vs@,
                            };
                            Some(DebtCountRelease::capture(paying, caller, amount, decrement))
                        } else { None };
                        evidence = (before, point, event);
                        if word != amount {
                            prior_raw.reduced(BackingPred::lane_accounts(registered), account.unwrap().key(), actor);
                            BackingPred::restore_raw(registered);
                        }
                        BackingPred::seal_rejected_census(registered);
                        contents = (point, (state, (writes, (rejected, (account, paid)))));
                    }
                });
            });
            value
        }};
        proof_with! { |= Tracked((zero, Ghost(evidence), returned, Ghost(retained), handoff, count_release, clean, member_release, charge)) }
        value
    }
}
