// verus: proven
//! Raw record count acquisition before head revalidation.

use core::sync::atomic::Ordering::Relaxed;

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
use super::banks::intervals;
#[cfg(verus_keep_ghost)]
use super::references::pin_limit;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::{PinHistory, PinLoad, PinUpdate, RawRecordPin};
#[cfg(verus_keep_ghost)]
use super::trusted::refs_model::carries_raw;
#[cfg(verus_keep_ghost)]
use super::trusted::root_records::{RootPinSource, RootZeroProgress};
#[cfg(verus_keep_ghost)]
use super::trusted::{RawActorRight, SlotActor, UniqueKeyValueToken};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
pub(super) use proof::verus as growth;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(pinned =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(vs): Tracked<&mut ViewSeen>, Tracked(actor): Tracked<&SlotActor>,
            Tracked(raw): Tracked<RawActorRight>, Tracked(source): Tracked<&RootPinSource>
                -> result: Tracked<(RawRecordPin<'a>, Option<RawActorRight>, Option<RootZeroProgress>)>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            self.record_at(id), source.ready(self.records@[id as int].ref_count(), old(vs)@),
            actor.instance_id() == self.slot_actor_id(), actor.value().can_pin(),
            raw.instance_id() == self.slot_actor_id(), raw.key() == actor.key(), raw.value().is_none(),
        ensures
            final(vs)@.contains(old(vs)@), id < self.records@.len(),
            result@.0.witnessed(self.records@[id as int].ref_count(), old(vs)@, final(vs)@),
            result@.0.key.index == id && result@.0.key.registry == self.free_records.start_id(),
            result@.0.units.is_some() == pinned,
            result@.1 == if pinned { None } else { Some(raw) },
            result@.2.is_some() == !pinned,
            !pinned ==> {
                let evidence = result@.2.unwrap();
                &&& evidence.conflicts(*source.initial, result@.0.count, source.head.cohort_loc())
                &&& evidence.zero == result@.0.terminal
            },
            pinned ==> carries_raw(result@.0.units.unwrap().token.multiset(), Some(actor.key())),
            pinned ==> result@.0.units.unwrap().epoch_registered(self.free_epochs.start_id()),
        no_unwind
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the proof receipt borrows the physical record counter"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn try_pin_record<'a>(&'a self, id: usize) -> bool {
        proof_decl! {
            self.project_record_at(id);
            let tracked catalog = self.slot_actor_catalog();
            let tracked backing = self.allocator_backing();
            let ghost invoked = vs@;
            let ghost original = raw;
            let tracked mut right = raw;
            reveal(PinHistory::funded);
            let tracked mut fee = rise;
            let tracked loaded;
        }
        let refs = self.records[id].count();
        let mut count = {
            proof_with! { Tracked(&mut *vs) => Tracked(loaded) }
            refs.load(Relaxed)
        };
        proof_decl! {
            let ghost initial = PinLoad { point: loaded.0@.0, event: loaded.0@.1, count, returned: vs@ };
            let tracked mut observed = loaded.1;
            let ghost mut failures = 0nat;
            let ghost mut comparisons = Seq::empty();
            let tracked mut history = PinHistory::new(refs.history_id(), refs.loc());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.record_at(id), id < self.records@.len(), refs == self.records@[id as int].ref_count(), refs.wf(),
                refs.key().index == id && refs.key().registry == self.free_records.start_id(),
                (catalog.id(), catalog.capacity()) == refs.slot_catalog(),
                fee.instance_id() == catalog.id(), fee.count() == 1,
                backing.namespace() != refs.namespace(),
                backing.constant() == (refs.key().budget.0, refs.backing_id(), catalog.id()),
                refs.epoch_ids() == self.free_epochs.start_id(),
                actor.instance_id() == catalog.id(), actor.value().can_pin(),
                right == original, original == raw, right.instance_id() == catalog.id(),
                right.key() == actor.key(), right.value().is_none(),
                invoked == old(vs)@, vs@.contains(initial.returned),
                source.ready(refs, invoked), vs@.contains(invoked),
                initial.point.loc() == refs.loc() && initial.event.order == Relaxed,
                initial.count <= pin_limit(refs.slot_catalog().1),
                load_relaxed(initial.point, invoked, initial.returned, initial.count, initial.event.timestamp,
                    initial.event.message_view),
                observed.witnessed(refs.history_id(), refs.loc()), observed.count() == count,
                count <= pin_limit(refs.slot_catalog().1),
                initial.event.timestamp + failures <= observed.at(), vs@.contains(observed.view),
                history.valid(refs.history_id(), refs.loc()), history.windows.len() == failures,
                history.funded(refs.slot_catalog().1),
                history.losses == comparisons,
                intervals::upper(history.windows) <= observed.at(),
        ))]
        loop {
            // A read-only zero can be stale. Confirm zero in modification order.
            if count == 0 {
                proof_decl! {
                    source.forward(refs, invoked, vs@);
                    let ghost entered = vs@;
                    let tracked sampled;
                }
                count = {
                    proof_with! { Tracked(&mut *vs), Tracked(source), Tracked(&history) => Tracked(sampled) }
                    refs.sample()
                };
                proof_decl! {
                    let ghost (before, after, event) = sampled.0@;
                    let ghost step = PinUpdate { before, after, event, entered, returned: vs@ };
                    step.advances_sample(&observed, &sampled.1, refs.history_id());
                    observed = sampled.1;
                }
                if count == 0 {
                    return {
                        proof_decl! {
                            let tracked receipt = RawRecordPin {
                                count: refs, key: refs.key(), initial, history, failures, terminal: step, read: observed, units: None,
                            };
                            let tracked result = (receipt, Some(right), sampled.2);
                        }
                        proof_with! { |= Tracked(result) }
                        false
                    };
                }
            }
            proof_decl! { let ghost entered = vs@; let tracked attempted; }
            let result = {
                proof_with! { Tracked(&mut fee), Tracked(&mut *vs), Tracked(catalog), Tracked(actor), Tracked(right), Tracked(backing), Tracked(&observed), Tracked(&mut history) => Tracked(attempted) }
                refs.try_pin(count)
            };
            match result {
                Ok(_) => {
                    return {
                        proof_decl! {
                            let ghost (before, after, event) = attempted.1@;
                            observed.point.get_timestamp_monotonic(entered, observed.view);
                            observed.point.get_timestamp_loc(before, entered);
                            let ghost terminal = PinUpdate { before, after, event, entered, returned: vs@ };
                            let tracked receipt = RawRecordPin {
                                count: refs, key: refs.key(), initial, history, failures, terminal, read: attempted.2, units: attempted.0,
                            };
                            growth::incremented(receipt, invoked);
                            let tracked result = (receipt, attempted.3, None);
                        }
                        proof_with! { |= Tracked(result) }
                        true
                    };
                }
                Err(actual) => {
                    proof! {
                        refs.observe_count_change(&observed, &attempted.2, entered);
                        attempted.2.count_retry_bound(observed, initial.event.timestamp, failures);
                        assert(history.counted(attempted.1@.0.hist()));
                        let (before, after, event) = attempted.1@;
                        let loss = PinUpdate { before, after, event, entered, returned: vs@ };
                        comparisons = comparisons.push(loss);
                        failures = failures + 1;
                        let row = growth::interrupted(self, id, history, loss, failures);
                        assert(row.1.unwrap().1.losses == comparisons);
                        growth::aggregate::at_cutoff(*self, row);
                        observed = attempted.2;
                        right = attempted.3.tracked_unwrap();
                    }
                    count = actual;
                }
            }
        }
    }
}
