// verus: proven
//! Transfer of a closed cohort root to the epoch cursor.

use super::super::super::epoch::Epoch;
#[cfg(verus_keep_ghost)]
use super::super::super::epoch::FieldsPred;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::active_chain::RootChain;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::epoch_word::{
    EpochAccess, EpochBinding, EpochRegion, advance_epoch_word, epoch_last,
};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::pending::PendingBinding;
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::root_records::{CohortRecords, RootClosure};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{CohortRoots, RootChainStorage};
#[cfg(verus_keep_ghost)]
use super::super::super::trusted::{EpochFieldKey, EpochFields, EpochReset};
use super::super::super::word::INIT;
#[cfg(verus_keep_ghost)]
use super::super::super::word::{UNINITIALIZED, cursor};
use super::super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::super::{CohortHeld, Key, cohort_encoding};
#[cfg(verus_keep_ghost)]
use super::verus::departure::recover_departure;
#[cfg(verus_keep_ghost)]
use super::verus::{chain_at_pair, chain_at_word, cohort_record_history, cohort_valid};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::last_of;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

proof fn closed_root(
    key: Key, chain: RootChain, state: CohortRecords, word: u64, view: ThreadView, closure: RootClosure,
)
    requires
        chain_at_word(key, chain, state, word, view), state.closure == Some(closure),
        !state.adoptions.dom().contains(closure.epoch),
    ensures
        chain.active.is_some(), chain.ready(closure.epoch, 0, view),
        chain.active.unwrap().pending.covered(key.13),
        view.contains(closure.view), closure.tip == chain.tip(),
        chain.active.unwrap().pending.cut() == Some(closure.cut),
        chain.active.unwrap().chain.valid(closure.epoch.domain.0, closure.view),
        chain.active.unwrap().chain.attached(key.16.3, key.16.1, closure.view),
{
    let encoding = cohort_encoding(key.2);
    let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
        && #[trigger] encoding.word(pair.0, pair.1) == word && chain_at_pair(key, chain, state, pair, view);
    assert(chain_at_pair(key, chain, state, pair, view));
}

spec fn closure_matches(closure: RootClosure, key: EpochFieldKey, reset: EpochReset) -> bool {
    &&& closure.epoch.identity.key == key.3
    &&& closure.epoch.identity.birth == reset.birth
    &&& closure.epoch.identity.birth.is_some() == !key.6
    &&& closure.epoch.presence == key.4 && reset.presence == key.4
    &&& closure.epoch.reset_at == reset.cursor.last
    &&& Some(closure.epoch.pending) == reset.pending
    &&& Some(closure.epoch.domain) == reset.domain
    &&& reset.live()
}

#[verifier::rlimit(15)]
proof fn finish_handoff(
    key: Key, tracked roots: &CohortRoots::Instance, tracked custody: &RootChainStorage::Instance,
    point: AtomicPointsTo<u64>, tracked held: CohortHeld,
    tracked observed: &CohortRoots::messages,
    field_key: EpochFieldKey, tracked fields: EpochFields, before: AtomicPointsTo<u64>,
    result: Result<u64, u64>, next: u64, event: UpdateData, caller: ThreadView, view: ThreadView,
) -> (tracked output: (CohortHeld, EpochFields, CohortRoots::adopted))
    requires
        cohort_valid(key, (point, held)), roots.id() == key.11,
        roots.head_tag() == (key.16.3, key.16.1), custody.id() == key.12,
        observed.instance_id() == key.11, observed.value().closure.is_some(),
        closure_matches(observed.value().closure.unwrap(), field_key, FieldsPred::writer(fields)),
        caller.contains(observed.value().closure.unwrap().view), field_key.5 == key.13,
        field_key.0 == before.loc(),
        before.get_timestamp(caller).is_some(),
        before.get_timestamp(caller).unwrap() >= FieldsPred::writer(fields).cursor.last,
        FieldsPred::inv(field_key, ((before, fields.0.1), fields.1)),
        next == observed.value().closure.unwrap().tip.0 as u64,
        if result.is_ok() {
            &&& result.unwrap() == INIT as u64
            &&& update_success(before, fields.0.0, caller, view, INIT as u64, next, Ordering::AcqRel, event)
        } else {
            &&& fields.0.0 == before
            &&& result.unwrap_err() != INIT as u64
            &&& update_fail(before, fields.0.0, caller, view, result.unwrap_err(), Ordering::Acquire, event)
        },
    ensures
        cohort_valid(key, (point, output.0)),
        // Cursor ownership moves to the epoch. The record and publication
        // charged to this class head in the actor census stay the same.
        output.0.1.value().root == held.1.value().root,
        output.0.1.value().publication() == held.1.value().publication(),
        output.0.0.1 == held.0.1,
        output.0.1.value().inline_tip == held.1.value().inline_tip,
        output.0.0.0.value().unwrap().available_order() == held.0.0.value().unwrap().available_order(),
        output.0.0.0.value().unwrap().unreserved() == held.0.0.value().unwrap().unreserved(),
        output.0.0.0.value().unwrap().order().len() <= held.0.0.value().unwrap().order().len(),
        output.0.1.value().closure == held.1.value().closure,
        FieldsPred::inv(field_key, output.1),
        output.1.0.0 == fields.0.0,
        FieldsPred::writer(output.1) == FieldsPred::writer(fields),
        output.2.instance_id() == key.11 && output.2.key() == observed.value().closure.unwrap().epoch,
        output.2.value() == FieldsPred::writer(fields).cursor.last + 1,
        if result.is_ok() {
            &&& event.load_timestamp == FieldsPred::writer(fields).cursor.last
            &&& before.hist().is_max_timestamp(event.load_timestamp)
            &&& fields.0.0.hist().is_max_timestamp(event.load_timestamp + 1)
        } else {
            event.load_timestamp >= output.2.value()
        },
        before.get_timestamp(view).is_some(),
        before.get_timestamp(view).unwrap() > FieldsPred::writer(fields).cursor.last,
{
    let tracked ((mut holder, started), mut records) = held;
    let tracked mut fields = fields;
    let closure = observed.value().closure.unwrap();
    let reset = FieldsPred::writer(fields);
    let class_word = point.hist().value(last_of(point, key.8));
    let root_view = point.hist().thread_view(last_of(point, key.8));
    roots.observed_closure(observed.key(), observed.value(), &records, observed);
    let read = if result.is_ok() { INIT as u64 } else { result.unwrap_err() };
    FieldsPred::expose_fields(field_key, ((before, fields.0.1), fields.1));
    FieldsPred::locate_init(field_key, ((before, fields.0.1), fields.1), event.load_timestamp, read);
    let tracked adopted;
    if result.is_ok() {
        let after = fields.0.0;
        let region = EpochRegion { first: reset.cursor.last, last: epoch_last(before) };
        advance_epoch_word(before, after, region, next, event);
        assert(epoch_last(before) == reset.cursor.last);
        if records.value().adoptions.dom().contains(closure.epoch) {
            let alias = records.value().adoptions[closure.epoch].1;
            let tracked prior = roots.adopted_binding(closure.epoch, alias, &records);
            FieldsPred::present_before(field_key, &fields, before, &prior.present);
            let active = FieldsPred::active(fields).unwrap();
            active.facts(before, fields.0.1, reset);
            assert(false);
        }
        let rooted = holder.value().unwrap();
        closed_root(key, rooted, records.value(), class_word, root_view, closure);
        rooted.project_unreserved(closure.epoch, 0, root_view);
        rooted.active.unwrap().chain.publish_top(closure.epoch.domain.0, root_view);
        let tracked old = custody.take(rooted, &mut holder);
        let tracked active = old.active.tracked_unwrap();
        let binding = EpochBinding {
            identity: closure.epoch.identity, pending: closure.epoch.pending, cut: closure.cut,
            directory: closure.epoch.domain.0, limit: closure.epoch.domain.1, origin: closure.view,
            attachment: key.16.3, ordinal: key.16.1,
        };
        let slot = closure.tip.0;
        assert((next >> 32) as u32 == 0) by (bit_vector) requires next == slot as u64,;
        let tracked receipt = FieldsPred::adopt(field_key, &mut fields, binding, active.chain, active.pending, before, event, next);
        let ghost prior_records = records.value();
        adopted = roots.adopt(closure.epoch, event.load_timestamp + 1, receipt, &mut records, receipt);
        let tracked updated = RootChain { dormant: None, active: None, detached: Some((closure.epoch, closure.tip)) };
        custody.put(updated, &mut holder, updated);
        assert(updated.unreserved() == rooted.unreserved());
        assert(updated.available_order() =~= rooted.available_order());
        assert(chain_at_word(key, updated, records.value(), class_word, root_view));
        assert(records.value() == (CohortRecords { adoptions: records.value().adoptions, ..prior_records }));
        let last = last_of(point, key.8);
        let encoding = cohort_encoding(key.2);
        assert(class_word != UNINITIALIZED);
        assert(cohort_record_history(point, records.value(), last, key.9));
        records.value().preserve_after_adoption(prior_records, encoding, key.10.0, class_word, root_view);
        assert(records.value().seen(root_view));
        assert(records.value().registered(key.10.1));
        assert(records.value().budget_matches(encoding, class_word, root_view));
        assert(holder.instance_id() == key.12 && holder.value() == Some(updated));
        assert(cohort_valid(key, (point, ((holder, started), records))));
        assert(before.get_timestamp(view).unwrap() > reset.cursor.last);
    } else {
        assert(FieldsPred::active(fields).is_some());
        if !records.value().adoptions.dom().contains(closure.epoch) {
            let rooted = holder.value().unwrap();
            closed_root(key, rooted, records.value(), class_word, root_view, closure);
            let tracked old = custody.take(rooted, &mut holder);
            let tracked active = old.active.tracked_borrow();
            let tracked receipt = FieldsPred::adoption_receipt(field_key, &fields);
            active.pending.agree_binding(&receipt.binding);
            assert(false);
        }
        let at = records.value().adoptions[closure.epoch].0;
        adopted = roots.acknowledge_adoption(closure.epoch, at, &records);
    }
    roots.observed_adoption(adopted.key(), adopted.value(), &records, &adopted);
    (((holder, started), records), fields, adopted)
}

impl TaggedHead {
    pub(in crate::pool::banked_lifo) proof fn confirm_adopted_binding(
        tracked &self,
        tracked floor: &CohortRoots::messages,
        tracked binding: &PendingBinding,
        tracked credit: OpenInvariantCredit,
    )
        requires
            self.wf(),
            floor.instance_id() == self.record_log_id(),
            floor.value().rooted_epoch(self.inline_registration()).is_some(),
            binding.instance_id() == floor.value().rooted_epoch(self.inline_registration()).unwrap().pending,
        ensures
            binding.value().attachment == self.attachment(),
            binding.value().ordinal == self.actor_registration().1,
        opens_invariants [self.namespace()]
    {
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => contents => {
            let tracked ((tagged, (point, ((mut holder, started), records))), actors) = contents;
            let key = self.invariant@.constant();
            let inline = key.9;
            let epoch = floor.value().rooted_epoch(inline).unwrap();
            if records.value().adoptions.dom().contains(epoch) {
                let tracked recorded = self.record_roots.borrow().adopted_binding(
                    epoch, records.value().adoptions[epoch].1, &records,
                );
                binding.agree(&recorded.binding);
            } else {
                let first = key.8;
                let last = last_of(point, first);
                let history = point.hist();
                let encoding = cohort_encoding(key.2);
                let last_word = history.value(last);
                let last_view = history.thread_view(last);
                assert(point.hist().contains_timestamp(last));
                assert(records.value().messages.dom().contains(last));
                let last_msg = records.value().messages[last];
                self.record_roots.borrow().recorded_message(floor.key(), floor.value(), &records, floor);
                assert(last_msg == records.value().snapshot(last_word, last_view));
                if last_msg.rooted_epoch(inline) == Some(epoch) {
                    if last_word == UNINITIALIZED {
                        records.value().before_initialization(encoding, key.10.0, last_view);
                        assert(false);
                    }
                    let rooted = holder.value().unwrap();
                    let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                        && #[trigger] encoding.word(pair.0, pair.1) == last_word
                        && chain_at_pair(key, rooted, records.value(), pair, last_view);
                    assert(chain_at_pair(key, rooted, records.value(), pair, last_view));
                    records.value().recover_match(encoding, key.10.0, last_word, pair);
                    assert(pair.1 != encoding.empty_id());
                    assert(rooted.active.is_some());
                    let tracked old = self.rooted_chain.borrow().take(rooted, &mut holder);
                    old.active.tracked_borrow().pending.agree_binding(binding);
                    self.rooted_chain.borrow().put(old, &mut holder, old);
                    assert(false);
                } else {
                    let tracked seen = self.record_roots.borrow().read_message(last, &records);
                    let tracked dep = recover_departure(
                        self.record_roots.borrow(), &records, floor, &seen, inline, point, first, last_view,
                    );
                    self.record_roots.borrow().observed_closure(
                        dep.closed.key(), dep.closed.value(), &records, &dep.closed,
                    );
                    assert(records.value().closure == dep.closed.value().closure);
                    assert(records.value().closure.is_some());
                    assert(records.value().closure.unwrap().epoch == epoch);
                    if last_word == UNINITIALIZED {
                        assert(false);
                    }
                    let rooted = holder.value().unwrap();
                    let pair = choose|pair: (u32, usize)| encoding.valid(pair.0, pair.1)
                        && #[trigger] encoding.word(pair.0, pair.1) == last_word
                        && chain_at_pair(key, rooted, records.value(), pair, last_view);
                    assert(chain_at_pair(key, rooted, records.value(), pair, last_view));
                    records.value().recover_match(encoding, key.10.0, last_word, pair);
                    assert(pair.1 != encoding.empty_id());
                    assert(last_msg.rooted_epoch(inline) == Some(epoch));
                    assert(false);
                }
            }
            contents = ((tagged, (point, ((holder, started), records))), actors);
        });
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(closed): Tracked<&CohortRoots::messages>
            -> receipt: Tracked<(CohortRoots::adopted, Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>)>
        requires
            self.wf(), epoch.wf(), epoch.can_access(*access, old(vs)@),
            !matches!(*access, EpochAccess::DrainRecord { .. }),
            epoch.namespace() != self.namespace(), epoch.ref_count().namespace() != self.namespace(),
            epoch.namespace() != epoch.ref_count().namespace(),
            epoch.ref_count().key().3 == self.backing_id(),
            closed.instance_id() == self.record_log_id(), closed.value().closure.is_some(),
            {
                let closure = closed.value().closure.unwrap();
                let reset = epoch.access_reset(*access);
                &&& closure.tip.0 == top_slot
                &&& closure.epoch.identity == epoch.access_identity(*access)
                &&& closure.epoch.presence == if epoch.permanent() { epoch.presence_id() } else { reset.presence }
                &&& closure.epoch.reset_at == reset.cursor.last
                &&& Some(closure.epoch.pending) == reset.pending
                &&& Some(closure.epoch.domain) == reset.domain
                &&& old(vs)@.contains(closure.view)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.0.instance_id() == self.record_log_id(),
            receipt@.0.key() == closed.value().closure.unwrap().epoch,
            receipt@.0.key().presence == epoch.presence_id(),
            epoch.access_reset(*access).presence == epoch.presence_id(),
            receipt@.0.value() == epoch.access_reset(*access).cursor.last + 1,
            epoch.cursor_published(*access, final(vs)@),
            {
                let (before, after, event) = receipt@.1@;
                &&& before.loc() == epoch.cursor_loc() && after.loc() == epoch.cursor_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& if result.is_ok() {
                    &&& result.unwrap() == INIT as u64
                    &&& event.load_timestamp + 1 == receipt@.0.value()
                    &&& before.hist().is_max_timestamp(event.load_timestamp)
                    &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                    &&& update_success(before, after, old(vs)@, final(vs)@, INIT as u64, top_slot as u64,
                        Ordering::AcqRel, event)
                } else {
                    &&& result.unwrap_err() != INIT as u64
                    &&& before == after
                    &&& event.load_timestamp >= receipt@.0.value()
                    &&& update_fail(before, after, old(vs)@, final(vs)@, result.unwrap_err(), Ordering::Acquire, event)
                }
            },
        opens_invariants iset![self.namespace(), epoch.namespace(), epoch.ref_count().namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn adopt_epoch_cursor(
        &self,
        epoch: &Epoch,
        top_slot: u32,
    ) -> Result<u64, u64> {
        let next = top_slot as u64;
        let _count = epoch.count();
        let cursor_cell = epoch.cursor_cell();
        proof_decl! { let tracked receipt; }
        let result = verus_exec_expr! {{
            let result;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count_invariant = _count.proof_invariant();
            let tracked fields_invariant = epoch.fields_invariant();
            open_atomic_invariant!(count_invariant.inner() => count_state => {
                let ghost caller = vs@;
                let tracked writer = epoch.live_writer(&count_state, access, caller, backing_credit, record_credit);
                open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                    let tracked ((tagged, (root, held)), actors) = contents;
                    open_atomic_invariant!(fields_invariant.inner() => fields => {
                        let ghost before = fields.0.0;
                        proof { FieldsPred::expose_fields(fields_invariant.constant(), fields); }
                        let (exchanged, Ghost(event)) = cursor_cell.compare_exchange(
                            INIT as u64, next, Ordering::AcqRel, Ordering::Acquire,
                            Tracked(vs), Tracked(&mut fields.0.0),
                        );
                        result = exchanged;
                        proof {
                            fields.1.0.agree(writer);
                            let reset = epoch.access_reset(*access);
                            assert(reset.presence == epoch.presence_id());
                            epoch.access_is_counted(*access, caller);
                            let physical_after = fields.0.0;
                            assert(before.loc() == epoch.cursor_loc() && physical_after.loc() == epoch.cursor_loc());
                            if exchanged.is_ok() {
                                assert(update_success(before, physical_after, caller, vs@, INIT as u64, next,
                                    Ordering::AcqRel, event));
                            } else {
                                assert(update_fail(before, physical_after, caller, vs@, exchanged.unwrap_err(), Ordering::Acquire, event));
                            }
                            reset.cursor.point.get_timestamp_loc(before, caller);
                            let tracked (updated, field_state, adopted) = finish_handoff(
                                self.invariant@.constant(), self.record_roots.borrow(), self.rooted_chain.borrow(),
                                root, held, closed, fields_invariant.constant(), fields, before, exchanged, next,
                                event, caller, vs@,
                            );
                            fields = field_state;
                            contents = ((tagged, (root, updated)), actors);
                            if exchanged.is_ok() {
                                assert(event.load_timestamp == reset.cursor.last);
                                assert(event.load_timestamp + 1 == adopted.value());
                            }
                            receipt = (adopted, Ghost((before, physical_after, event)));
                        }
                    });
                });
            });
            result
        }};
        proof_with! { |= Tracked(receipt) }
        result
    }
}
