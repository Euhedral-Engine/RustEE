// verus: proven
//! Atomic cursor observations and pending-link removal.

#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
use super::Epoch;
#[cfg(verus_keep_ghost)]
use super::FieldsPred;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{
    BackingInvariant, BackingPred, MemberId, MemberKey, ReleasedBacking, released_for,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::owns_write;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::{
    CursorObservation, CursorUser, EpochAccess, EpochRegion, advance_epoch_word, epoch_last,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::link_model::{LinkOwner, SeenLink};
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::{BackedPop, PendingSuffix};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(user): Tracked<&CursorUser>
            -> observed: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>, CursorObservation)>
        requires
            self.wf(), self.can_access(*access, old(vs)@), !matches!(*access, EpochAccess::DrainRecord { .. }),
            self.cursor_published(*access, old(vs)@),
            user.permits(self.access_identity(*access), self.access_pending_id(*access),
                self.access_domain(*access), mask, order),
        ensures
            final(vs)@.contains(old(vs)@),
            observed@.0@.0.loc() == self.cursor_loc() && observed@.0@.1.loc() == self.cursor_loc(),
            observed@.0@.0.hist().is_max_timestamp(observed@.0@.2.load_timestamp),
            observed@.0@.1.hist().is_max_timestamp(observed@.0@.2.load_timestamp + 1),
            observed@.0@.2.success_order == order,
            observed@.0@.2.failure_order.is_none(), observed@.0@.2.weak.is_none(),
            update_success(observed@.0@.0, observed@.0@.1, old(vs)@, final(vs)@,
                result, result | mask, order, observed@.0@.2),
            observed@.1.ready(self, *access, final(vs)@), observed@.1.word == result | mask,
            mask != 0 ==> ((result | mask) >> 32) as u32 == (mask >> 32) as u32,
            observed@.1.point == observed@.0@.1, observed@.1.at() == observed@.0@.2.load_timestamp + 1,
            self.cursor_published(*access, final(vs)@),
            (observed@.1.binding.value().directory, observed@.1.binding.value().limit) == user.domain(),
        opens_invariants iset![self.namespace(), self.ref_count().namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn fetch_or_cursor(&self, mask: u64, order: Ordering) -> u64 {
        proof_decl! { let tracked observed; }
        let value = verus_exec_expr! {{
            let value;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller, backing_credit, record_credit);
                let tracked field_inv = self.fields_invariant();
                open_atomic_invariant!(field_inv.inner() => fields => {
                    let tracked (mut words, (authority, (events, (mut ledger, present)))) = fields;
                    let ghost before = words.0;
                    let (word, Ghost(event)) =
                        self.cursor.fetch_or(mask, order, Tracked(vs), Tracked(&mut words.0));
                    value = word;
                    proof {
                        authority.agree(writer);
                        assert(event.success_order == order && event.failure_order.is_none() && event.weak.is_none());
                        let reset = writer@;
                        self.keep_cursor_publication(*access, caller, vs@);
                        let at = event.load_timestamp + 1;
                        let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
                        reset.cursor.point.get_timestamp_loc(before, caller);
                        assert(before.hist().contains_timestamp(event.load_timestamp));
                        advance_epoch_word(before, words.0, region, word | mask, event);
                        assert(ledger.value().active.is_some());
                        let tracked state = events.take(ledger.value().active.unwrap(), &mut ledger);
                        state.facts(before, words.1, reset);
                        assert(state.binding.identity == self.access_identity(*access));
                        assert(Some(state.binding.pending) == self.access_pending_id(*access));
                        assert(Some((state.binding.directory, state.binding.limit)) == self.access_domain(*access));
                        let tracked state = state.apply_cursor_mask(
                            user, field_inv.constant().5, reset, before, words.0, words.1, word, mask, order, event,
                        );
                        events.put(state, &mut ledger, state);
                        fields = (words, (authority, (events, (ledger, present))));
                        let tracked sampled = FieldsPred::observe_cursor(field_inv.constant(), &fields, self, access, at, vs@);
                        observed = (Ghost((before, words.0, event)), sampled);
                    }
                });
            });
            value
        }};
        proof_with! { |= Tracked(observed) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(pop): Tracked<BackedPop>, Tracked(observed): Tracked<&CursorObservation>,
            Tracked(successor): Tracked<SeenLink>, Ghost(read_view): Ghost<ThreadView>,
            Tracked(installed): Tracked<Option<&PendingSuffix>>, Tracked(backing): Tracked<&BackingInvariant>
            -> effect: Tracked<(Option<BackedPop>, Option<LinkOwner>, Option<CursorObservation>,
                Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@), !matches!(*access, EpochAccess::DrainRecord { .. }),
            self.cursor_published(*access, old(vs)@),
            observed.ready(self, *access, read_view), observed.word == expected, old(vs)@.contains(read_view),
            pop.0.epoch() == self.access_identity(*access), Some(pop.0.instance()) == self.access_pending_id(*access),
            Some(pop.0.domain()) == self.access_domain(*access),
            pop.1.instance_id() == backing.constant().1, !pop.1.value().departing(),
            pop.1.key() == (MemberKey { epoch: pop.0.epoch(), pending: pop.0.instance(), member: MemberId::Pop(pop.0.id()) }),
            installed.is_some() == ((expected >> 32) as u32 > 0),
            installed.is_some() ==> installed.unwrap().instance_id() == observed.binding.instance_id(),
            observed.binding.value().directory.dom().contains(expected as u32 as nat),
            successor.point.loc() == observed.binding.value().directory[expected as u32 as nat].0,
            successor.receipt.instance_id() == observed.binding.value().directory[expected as u32 as nat].1,
            successor.witnessed(),
            successor.point.get_timestamp(read_view).is_some() ==>
                successor.point.get_timestamp(read_view).unwrap() <= successor.load.timestamp,
            next as u32 == successor.receipt.element().1,
            (next >> 32) as u32 == (expected >> 32) as u32,
        ensures
            final(vs)@.contains(old(vs)@), self.cursor_published(*access, final(vs)@),
            {
                let (before, after, event) = effect@.3@;
                &&& before.loc() == self.cursor_loc() && after.loc() == self.cursor_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& observed.at() <= event.load_timestamp
                &&& before.hist().contains_timestamp(observed.at())
                &&& before.hist().value(observed.at()) == expected
                &&& match result {
                    Ok(value) => {
                        &&& value == expected
                        &&& before.hist().is_max_timestamp(event.load_timestamp)
                        &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                        &&& update_success(before, after, old(vs)@, final(vs)@, expected, next, Ordering::AcqRel, event)
                        &&& effect@.0.is_none() && effect@.1.is_some() && effect@.2.is_none() && effect@.4.is_some()
                        &&& released_for(effect@.4.unwrap(), pop.1)
                        &&& effect@.1.unwrap().write.value().at == successor.load.timestamp
                        &&& effect@.1.unwrap().write.value().successor == successor.receipt.element().1
                        &&& effect@.1.unwrap().write.value().successor == next as u32
                        &&& owns_write(observed.binding.value().directory, expected as u32 as nat,
                            effect@.1.unwrap(), final(vs)@)
                        &&& effect@.1.unwrap().attached_to(observed.binding.value().attachment,
                            expected as u32 as nat, observed.binding.value().ordinal, final(vs)@)
                    },
                    Err(actual) => {
                        &&& actual != expected && before == after
                        &&& update_fail(before, after, old(vs)@, final(vs)@, actual, Ordering::Acquire, event)
                        &&& effect@.0 == Some(pop) && effect@.1.is_none() && effect@.2.is_some() && effect@.4.is_none()
                        &&& effect@.2.unwrap().ready(self, *access, final(vs)@)
                        &&& effect@.2.unwrap().word == actual
                        &&& effect@.2.unwrap().at() == event.load_timestamp
                        &&& effect@.2.unwrap().point == after
                        &&& observed.at() < effect@.2.unwrap().at()
                        &&& effect@.2.unwrap().rank() < observed.rank()
                        &&& effect@.2.unwrap().binding.value() == observed.binding.value()
                    },
                }
            },
        opens_invariants iset![self.namespace(), self.ref_count().namespace(), backing.namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn compare_cursor(
        &self,
        expected: u64,
        next: u64,
    ) -> Result<u64, u64> {
        proof_decl! { let tracked effect; }
        let value = verus_exec_expr! {{
            let value;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked writer = self.live_writer(&refs, access, caller, backing_credit, record_credit);
                open_atomic_invariant!(backing.inner() => registered => {
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let tracked (mut words, (authority, (events, (mut ledger, present)))) = fields;
                        let ghost before = words.0;
                        let (result, Ghost(event)) = self.cursor.compare_exchange(
                            expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut words.0),
                        );
                        value = result;
                        proof {
                            let reset = writer@;
                            let old = ledger.value().active.unwrap();
                            old.facts(before, words.1, reset);
                            let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
                            reset.cursor.point.get_timestamp_loc(before, caller);
                            self.keep_cursor_publication(*access, caller, vs@);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            assert(old.published <= event.load_timestamp);
                            old.read_cursor(before, words.1, reset, event.load_timestamp);
                            observed.point.get_timestamp_monotonic(caller, read_view);
                            observed.point.get_timestamp_loc(before, caller);
                            assert(observed.at() <= event.load_timestamp);
                            events.exposes_progress(old, &ledger);
                            events.agrees_cursor(reset.cursor.last, observed.at(), (expected, observed.rank()),
                                &ledger, &observed.read);
                            old.progress_at(before, words.1, reset, observed.at());
                            assert(before.hist().contains_timestamp(observed.at()));
                            assert(before.hist().value(observed.at()) == expected);
                            if result.is_ok() {
                                advance_epoch_word(before, words.0, region, next, event);
                                let tracked state = events.take(ledger.value().active.unwrap(), &mut ledger);
                                BackingPred::opened(backing.constant(), &registered);
                                let tracked (state, owned, released) = state.complete_pop(
                                    observed, pop.0, &mut registered, backing.constant().1, pop.1, successor, installed, read_view, vs@, reset,
                                    before, words.0, words.1, event, next,
                                );
                                events.put(state, &mut ledger, state);
                                fields = (words, (authority, (events, (ledger, present))));
                                effect = (None, Some(owned), None, Ghost((before, words.0, event)), Some(released));
                            } else {
                                let tracked state = events.borrow_state(ledger.value().active.unwrap(), &ledger);
                                state.pending.observe_pop(&pop.0);
                                state.pending.agree_binding(&observed.binding);
                                old.progress_across(before, words.1, reset, observed.at(), event.load_timestamp);
                                assert(observed.at() < event.load_timestamp);
                                assert(old.rank_at(event.load_timestamp) < observed.rank());
                                fields = (words, (authority, (events, (ledger, present))));
                                let tracked read = FieldsPred::observe_cursor(
                                    field_inv.constant(), &fields, self, access, event.load_timestamp, vs@,
                                );
                                effect = (Some(pop), None, Some(read), Ghost((before, words.0, event)), None);
                            }
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(effect) }
        value
    }
}
