// verus: proven
//! Unified single-producer ticket word operations shared by bounded and growing SPSC queues.

#[cfg(verus_keep_ghost)]
mod proof;

use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{EntryCache, HeadFloor, HeadRight, ProducerPositions, cache_fields};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, writer_matches_key,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::{after_head_acquire, covers_head_message};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::GrowingWriterToken;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use proof::{
    borrow_spsc_head_word, borrow_spsc_ticket_word, commit_spsc_epoch_word,
    commit_spsc_head_sample, commit_spsc_tail_word, spsc_head_right, take_spsc_epoch_word,
    take_spsc_tail_word,
};

verus! {
broadcast use {group_view_history, group_thread_view_axioms, cache_fields};
} // verus!

#[verus_verify]
impl QueueWord {
    /// Reads the live SPSC producer's tail or epoch through one Relaxed load for both bounded and growing queues.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the slot representation is carried by the erased SPSC invariant"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<LoadData>
        requires
            self.loc() == if TAIL { shared.spsc_key().tail() } else { shared.spsc_key().epoch() },
            writer.id() == shared.spsc_key().writer(),
            !writer@.reserved,
            2 * writer@.end == writer@.tickets.positions().tail,
            old(view)@.contains(writer@.seen),
        ensures
            ({
                let tickets = writer@.tickets;
                let point = if TAIL { tickets.tail_word() } else { tickets.epoch_word() };
                let stamp = if TAIL { tickets.positions().tail_stamp } else { tickets.positions().epoch_stamp };
                let logical = if TAIL { tickets.positions().tail } else { tickets.positions().epoch };
                &&& point.loc() == self.loc()
                &&& observed@.order == Ordering::Relaxed &&& observed@.timestamp == stamp
                &&& represents(value, logical)
                &&& load_relaxed(point, old(view)@, final(view)@, value, stamp, observed@.message_view)
            }),
            final(view)@.contains(old(view)@),
            writer@.tickets.valid(), writer@.tickets.visible(final(view)@),
            2 * writer@.end <= writer@.tickets.positions().epoch,
            writer@.tickets.positions().tail <= writer@.tickets.positions().epoch,
            writer@.tickets.positions().epoch - writer@.tickets.positions().tail <= shared.spsc_key().window_size(),
            writer@.tickets.positions().window == shared.spsc_key().window_size(),
            writer@.tickets.positions().bounded == shared.is_bounded(),
            shared.is_bounded() ==> writer_matches_key(writer@, shared.constant().window),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sp_load_spsc<R: Objective, E: Objective, V, const TAIL: bool>(
        &self,
    ) -> i64 {
        proof_decl! { let ghost received; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost prior = view@;
                let tracked point = borrow_spsc_ticket_word::<R, E, V, TAIL>(
                    &spsc, shared.spsc_key(), writer, prior,
                );
                let (sample, _read) = read_credit_word!(self, view, point);
                value = sample;
                proof {
                    let ghost tickets = writer@.tickets;
                    let ghost stamp = if TAIL { tickets.positions().tail_stamp } else { tickets.positions().epoch_stamp };
                    assert(point.hist().contains_timestamp(_read@.timestamp));
                    assert(_read@.timestamp == stamp);
                    tickets.tail_word().get_timestamp_monotonic(view@, prior);
                    tickets.epoch_word().get_timestamp_monotonic(view@, prior);
                    received = _read@;
                }
            });
        }};
        proof_with! { |= Ghost(received) }
        value
    }

    /// Publishes `count >= 1` already-published SPSC slots with one Release store on the tail word.
    ///
    /// # Safety
    ///
    /// `self` must be the tail word of the queue whose sole producer role the caller owns.
    /// `value` must advance the tail by `count` published slots within current credit.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the erased SPSC invariant and store receipt vanish from native code"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(count): Ghost<nat> -> receipt: Ghost<StoreData>
        requires
            self.loc() == shared.spsc_key().tail(),
            old(writer).id() == shared.spsc_key().writer(), !old(writer)@.reserved,
            old(view)@.contains(old(writer)@.seen),
            0 < count,
            old(writer)@.end == old(writer)@.tickets.positions().tail / 2 + count,
            old(writer)@.tickets.positions().tail + 2 * count <= old(writer)@.tickets.positions().epoch,
            represents(value, old(writer)@.tickets.positions().tail + 2 * count),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                tickets: final(writer)@.tickets, seen: final(view)@, ..old(writer)@
            }),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(view)@.contains(old(view)@),
            final(writer)@.tickets.tail_word().loc() == self.loc(),
            old(writer)@.tickets.tail_word().loc() == self.loc(),
            final(writer)@.tickets.valid(),
            final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.positions() == (ProducerPositions {
                tail: old(writer)@.tickets.positions().tail + 2 * count,
                tail_stamp: receipt@.timestamp,
                ..old(writer)@.tickets.positions()
            }),
            final(writer)@.tickets.epoch_word() == old(writer)@.tickets.epoch_word(),
            old(writer)@.tickets.positions().tail_stamp < receipt@.timestamp,
            receipt@.order == Ordering::Release,
            store_release(old(writer)@.tickets.tail_word(), final(writer)@.tickets.tail_word(),
                old(view)@, final(view)@, value, receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn sp_publish_spsc_tail<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost published; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost seen = view@;
                let tracked (mut tail, ctx) = take_spsc_tail_word(
                    spsc, shared.spsc_key(), writer, seen, count,
                );
                let Ghost(write) = (self.0).store(value, Ordering::Release, Tracked(view), Tracked(&mut tail));
                proof {
                    spsc = commit_spsc_tail_word(
                        ctx, shared.spsc_key(), tail, writer, value, count, write, seen, view@,
                    );
                    published = write;
                }
            });
        }};
        proof_with! { |= Ghost(published) }
        ()
    }

    /// Acquires the consumer head to renew exhausted SPSC credit for bounded or entered growing queues.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "the SPSC invariant and head observation vanish from native code"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>,
            Tracked(wmeta): Tracked<Option<&GrowingWriterToken<R, E, V>>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<(HeadRight, HeadFloor, LoadData)>
        requires
            self.loc() == shared.spsc_key().head(),
            old(writer).id() == shared.spsc_key().writer(),
            !old(writer)@.reserved, old(writer)@.pending_refresh.is_none(),
            2 * old(writer)@.end == old(writer)@.tickets.positions().tail,
            old(writer)@.tickets.positions().epoch == old(writer)@.tickets.positions().tail,
            old(view)@.contains(old(writer)@.seen),
            !shared.is_bounded() ==> (wmeta matches Some(wm) && wm.id() == shared.growing_key().writer_meta && wm@.entered),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                pending_refresh: if observed@.1.position > old(writer)@.floor.position {
                    Some(observed@.1)
                } else { None },
                ..old(writer)@
            }),
            observed@.0.valid(), observed@.0.word().loc() == self.loc(),
            old(writer)@.floor.position <= observed@.1.position <= observed@.0.positions()[observed@.0.tip()],
            observed@.0.positions()[observed@.0.tip()] <= old(writer)@.tickets.positions().tail,
            observed@.2.order == Ordering::Acquire, observed@.1.stamp == observed@.2.timestamp,
            covers_head_message(observed@.0, observed@.1),
            represents(value, observed@.1.position),
            observed@.1.seen == final(view)@,
            load_acquire(observed@.0.word(), old(view)@, final(view)@, value,
                observed@.2.timestamp, observed@.2.message_view),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn acquire_spsc_credit_head<R: Objective, E: Objective, V>(&self) -> i64 {
        proof_decl! { let ghost observed; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost before = view@;
                let ghost prior = writer@;
                let tracked (head_point, Ghost(sampled_head)) = borrow_spsc_head_word(
                    &spsc, shared.spsc_key(), writer, wmeta, before,
                );
                let (actual, Ghost(read)) = read_credit_head!(self, view, head_point);
                value = actual;
                proof {
                    assert(sampled_head.positions().contains_key(read.timestamp));
                    assert(prior.floor.stamp <= read.timestamp <= sampled_head.tip());
                    let ghost floor = HeadFloor {
                        head: self.loc(), stamp: read.timestamp,
                        position: sampled_head.positions()[read.timestamp], seen: view@,
                    };
                    after_head_acquire(sampled_head, floor, before, actual, read);
                    spsc = commit_spsc_head_sample(
                        spsc, shared.spsc_key(), writer, wmeta, sampled_head, floor,
                    );
                    observed = (sampled_head, floor, read);
                }
            });
        }};
        proof_with! { |= Ghost(observed) }
        value
    }

    /// Commits the epoch justified by a pending head Acquire for bounded or entered growing queues.
    ///
    /// # Safety
    ///
    /// `self` must be the epoch word of the queue whose sole producer role the caller owns.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the writer and refresh receipt vanish from the native store"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<StoreData>
        requires
            self.loc() == shared.spsc_key().epoch(),
            old(writer).id() == shared.spsc_key().writer(),
            old(writer)@.pending_refresh.is_some(),
            old(view)@.contains(old(writer)@.seen),
            old(view)@.contains(old(writer)@.pending_refresh.unwrap().seen),
            old(cache).current_for(old(writer)@.tickets),
            old(cache).floor().is_some(),
            old(cache).origin() == old(writer)@.floor,
            represents(value, old(writer)@.pending_refresh.unwrap().position
                + shared.spsc_key().window_size()),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                tickets: final(writer)@.tickets,
                seen: final(view)@,
                floor: old(writer)@.pending_refresh.unwrap(),
                pending_refresh: None,
                ..old(writer)@
            }),
            final(writer)@.seen.contains(final(writer)@.floor.seen),
            final(writer)@.tickets.epoch_word().loc() == self.loc(),
            final(writer)@.tickets.valid(), final(writer)@.tickets.visible(final(view)@),
            final(writer)@.tickets.tail_word() == old(writer)@.tickets.tail_word(),
            final(writer)@.tickets.positions() == (ProducerPositions {
                epoch: final(writer)@.floor.position + shared.spsc_key().window_size(),
                epoch_stamp: receipt@.timestamp,
                ..old(writer)@.tickets.positions()
            }),
            final(cache).current_for(final(writer)@.tickets),
            final(cache).floor().is_some(),
            final(cache).origin() == final(writer)@.floor,
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).floor() == old(cache).floor(),
            final(cache).renewed() == Some(final(writer)@.floor),
            final(view)@.contains(old(view)@),
            old(writer)@.tickets.positions().epoch_stamp < receipt@.timestamp,
            receipt@.order == Ordering::Relaxed,
            store_relaxed(old(writer)@.tickets.epoch_word(), final(writer)@.tickets.epoch_word(),
                old(view)@, final(view)@, value, receipt@.timestamp, receipt@.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn install_spsc_credit<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let ghost installed; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost start = view@;
                let ghost floor = writer@.pending_refresh.unwrap();
                let tracked (mut epoch, ctx) = take_spsc_epoch_word(
                    spsc, shared.spsc_key(), writer, start,
                );
                let Ghost(write) = write_credit_epoch!(self, value, view, &mut epoch);
                proof {
                    spsc = commit_spsc_epoch_word(
                        ctx, shared.spsc_key(), epoch, writer, value, write, start, view@,
                    );
                    ThreadView::contains_trans(view@, start, floor.seen);
                    cache.renewed = Some(floor);
                    installed = write;
                }
            });
        }};
        proof_with! { |= Ghost(installed) }
        ()
    }
}
