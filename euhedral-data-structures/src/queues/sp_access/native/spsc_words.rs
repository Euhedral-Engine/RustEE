// verus: proven
//! Unified single-producer ticket word operations shared by bounded and growing SPSC queues.

#[cfg(verus_keep_ghost)]
pub(super) mod consumer;
#[cfg(verus_keep_ghost)]
mod proof;

use super::QueueWord;
use euhedral_weak_memory::thread_view::Objective;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    BoundaryHead, ConsumerPosition, EntryCache, HeadCursor, HeadFloor, HeadRight, HeadSample,
    ProducerPositions, ProducerTickets, cache_fields, consumer_fields, head_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    PhysicalWriter, WriterProgress, writer_matches_key,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalInvariant, PhysicalReader};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::{after_head_acquire, covers_head_message};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    GrowingReaderMeta, GrowingReaderToken, GrowingWriterToken,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use consumer::{
    borrow_spsc_consumer_head, borrow_spsc_size_head, borrow_spsc_size_tail, commit_spsc_head_word,
    take_spsc_head_word,
};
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
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {
broadcast use {group_view_history, group_thread_view_axioms, cache_fields, head_fields, consumer_fields};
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
            final(writer)@.tickets.owns_tail(),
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
            final(writer)@.tickets.valid(), final(writer)@.tickets.owns_tail(), final(writer)@.tickets.visible(final(view)@),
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

    /// Reads the sole SPSC consumer's advertised head with one Relaxed load for bounded or growing queues.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "SPSC-only head load superseded at runtime by unified consumer"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(reader): Tracked<&PhysicalReader>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(limit): Ghost<u64>
            -> sample: (Tracked<HeadCursor>, Ghost<HeadSample>)
        requires
            self.loc() == shared.spsc_key().head(),
            reader.id() == shared.spsc_key().reader(),
            !reader@.parked,
            old(view)@.contains(reader@.seen),
        ensures
            sample.0@.at(value),
            sample.1@.word == value,
            sample.1@.at(self.loc(), reader@.published, old(view)@, final(view)@),
            sample.0@.position() == (ConsumerPosition {
                word: self.loc(), first: 2 * reader@.published,
                published_stamp: sample.1@.read.timestamp, limit, completed: 0, pending: false,
            }),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sc_load_spsc_head<R: Objective, E: Objective, V>(&self) -> i64 {
        proof_decl! { let tracked cursor; let ghost receipt; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost before = view@;
                let tracked (head_point, Ghost(right)) = borrow_spsc_consumer_head(
                    &spsc, shared.spsc_key(), reader, before,
                );
                let (raw, Ghost(read)) =
                    (self.0).load(Ordering::Relaxed, Tracked(view), Tracked(head_point));
                value = raw;
                proof {
                    assert(right.word().hist().contains_timestamp(read.timestamp));
                    assert(read.timestamp == right.tip());
                    cursor = HeadCursor { position: ConsumerPosition {
                        word: self.loc(), first: right.positions()[right.tip()],
                        published_stamp: read.timestamp, limit, completed: 0, pending: false,
                    } };
                    assert(cursor.at(raw));
                    receipt = HeadSample {
                        head: right, word: raw, ticket: reader@.published, before, after: view@, read,
                    };
                }
            });
        }};
        proof_with! { |= (Tracked(cursor), Ghost(receipt)) }
        value
    }

    /// Advertises `target` (zero or more cleared items) via one Release store on the SPSC consumer head.
    ///
    /// # Safety
    ///
    /// `self` must be the head word of the SPSC queue whose sole consumer role the caller owns,
    /// and every slot strictly before `target` must already be retired.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "SPSC-only head commit used by sc_advance_chunk_spsc"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(reader): Tracked<&mut PhysicalReader>,
            Tracked(rmeta): Tracked<&mut Option<GrowingReaderToken<R, E, V>>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(target): Ghost<int>,
            Ghost(activation): Ghost<Option<(CellId, nat)>>
            -> out: (Tracked<Option<BoundaryHead>>, Ghost<(HeadRight, HeadRight, HeadFloor, StoreData)>)
        requires
            self.loc() == shared.spsc_key().head(),
            old(reader).id() == shared.spsc_key().reader(),
            !old(reader)@.parked && !old(reader)@.taken && !old(reader)@.front_parked,
            shared.is_bounded() ==> !old(reader)@.loaned(),
            old(reader)@.published <= target <= old(reader)@.ticket - (if old(reader)@.claimed() { 1int } else { 0int }),
            old(view)@.contains(old(reader)@.seen),
            represents(value, 2 * target),
            !shared.is_bounded() ==> (
                *old(rmeta) matches Some(rm) && rm.id() == shared.growing_key().reader_meta
            ),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress {
                published: target, seen: final(view)@, ..old(reader)@
            }),
            !shared.is_bounded() ==> (
                *old(rmeta) matches Some(orm) && *final(rmeta) matches Some(frm)
                && frm.id() == orm.id()
                && frm@ == (GrowingReaderMeta { last_head: out.1@.2, ..orm@ })
            ),
            shared.is_bounded() ==> *final(rmeta) == *old(rmeta),
            final(view)@.contains(old(view)@),
            out.1@.0.valid(), out.1@.1.valid(),
            out.1@.0.word().loc() == self.loc(), out.1@.1.word().loc() == self.loc(),
            sees_latest(out.1@.0.word(), old(view)@, out.1@.0.tip()),
            sees_latest(out.1@.1.word(), final(view)@, out.1@.1.tip()),
            out.1@.1.positions() == out.1@.0.positions().insert(out.1@.3.timestamp, 2 * target),
            out.1@.1.positions()[out.1@.1.tip()] == 2 * target,
            out.1@.0.positions()[out.1@.0.tip()] == 2 * old(reader)@.published,
            out.1@.3.order == Ordering::Release,
            out.1@.0.tip() < out.1@.3.timestamp == out.1@.1.tip(),
            out.1@.2 == (HeadFloor {
                head: self.loc(), stamp: out.1@.3.timestamp, position: 2 * target, seen: final(view)@,
            }),
            covers_head_message(out.1@.1, out.1@.2),
            store_release(out.1@.0.word(), out.1@.1.word(), old(view)@, final(view)@,
                value, out.1@.3.timestamp, out.1@.3.message_view),
            activation matches Some(act) ==> (
                out.0@ matches Some(bh) && bh.activation() == act && bh.floor() == out.1@.2
            ),
            activation.is_none() ==> out.0@.is_none(),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn sc_commit_spsc_head<R: Objective, E: Objective, V>(
        &self,
        value: i64,
    ) {
        proof_decl! { let tracked mut boundary = None; let ghost published; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let ghost before = view@;
                let tracked (mut head, ctx) = take_spsc_head_word(
                    spsc, shared.spsc_key(), reader,
                    match rmeta { Some(rm) => Some(rm), None => None },
                    before, target,
                );
                let ghost prior_head = head;
                let Ghost(write) = self.release_head_word(value, Tracked(view), Tracked(&mut head.point));
                proof {
                    let tracked (next_spsc, Ghost(after_head), Ghost(floor)) = commit_spsc_head_word(
                        ctx, shared.spsc_key(), head, prior_head, reader, rmeta,
                        value, target, write, before, view@,
                    );
                    spsc = next_spsc;
                    if let Some(act) = activation {
                        boundary = Some(BoundaryHead::new(act, floor));
                    }
                    published = (prior_head, after_head, floor, write);
                }
            });
        }};
        proof_with! { |= (Tracked(boundary), Ghost(published)) }
        ()
    }

    /// Acquires the SPSC consumer head word for size queries without owning either role.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "SPSC-only head acquire superseded at runtime by unified size_long"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<(HeadRight, LoadData)>
        requires self.loc() == shared.spsc_key().head(),
        ensures
            observed@.0.valid(),
            observed@.0.word().loc() == self.loc(),
            observed@.1.order == Ordering::Acquire,
            observed@.0.positions().contains_key(observed@.1.timestamp),
            represents(value, observed@.0.positions()[observed@.1.timestamp]),
            load_acquire(observed@.0.word(), old(view)@, final(view)@, value,
                observed@.1.timestamp, observed@.1.message_view),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn spsc_acquire_head<R: Objective, E: Objective, V>(&self) -> i64 {
        proof_decl! { let ghost observed; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked (head_point, Ghost(right)) =
                    borrow_spsc_size_head(&spsc, shared.spsc_key());
                let (raw, Ghost(read)) =
                    (self.0).load(Ordering::Acquire, Tracked(view), Tracked(head_point));
                value = raw;
                proof {
                    assert(right.word().hist().contains_timestamp(read.timestamp));
                    observed = (right, read);
                }
            });
        }};
        proof_with! { |= Ghost(observed) }
        value
    }

    /// Acquires the SPSC producer tail word for size queries without owning either role.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "SPSC-only tail acquire superseded at runtime by unified size_long"
    )]
    #[verus_spec(value =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> observed: Ghost<(ProducerTickets, LoadData)>
        requires self.loc() == shared.spsc_key().tail(),
        ensures
            observed@.0.valid(),
            observed@.0.tail_word().loc() == self.loc(),
            observed@.1.order == Ordering::Acquire,
            observed@.0.tail_word().hist().contains_timestamp(observed@.1.timestamp),
            load_acquire(observed@.0.tail_word(), old(view)@, final(view)@, value,
                observed@.1.timestamp, observed@.1.message_view),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn spsc_acquire_tail<R: Objective, E: Objective, V>(&self) -> i64 {
        proof_decl! { let ghost observed; }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked (tail_point, Ghost(tickets)) =
                    borrow_spsc_size_tail(&spsc, shared.spsc_key(), None);
                let (raw, Ghost(read)) =
                    (self.0).load(Ordering::Acquire, Tracked(view), Tracked(tail_point));
                value = raw;
                proof {
                    assert(tickets.tail_word().hist().contains_timestamp(read.timestamp));
                    observed = (tickets, read);
                }
            });
        }};
        proof_with! { |= Ghost(observed) }
        value
    }
}
