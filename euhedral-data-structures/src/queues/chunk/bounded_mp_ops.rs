// verus: proven
//! Verified slot publish, observe, and clear operations for bounded multi-producer queues.

use crate::queues::QueueWrite;
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

use super::bounded_mp_slot::{BoundedMpSlotExec, TaggedStageExec};
#[cfg(verus_keep_ghost)]
use super::bounded_mp_slot::{
    BoundedMpSlotSpec, expose_tagged_taken, pack_compact_publish, pack_tagged_publish,
};
use super::boxed_storage::bounded_mp_types::{
    BoundedMpAccess, ClaimReceipt, EmptyFrontRead, LoanReceipt, OwnsOccurrence, QueueEvent,
    QueueRead, Removal, Reservation, Window, WindowSnap,
};
use super::{CompactPointer, EMPTY, FULL, PointerSlot, SlotStorage, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{SlotSpec, link_clear};
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::logs::window_snap_valid;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ownership::LedgerEvent;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type ObserveMpOutcome<T, S> = (
    Option<<S as super::bounded_mp_slot::LinkWord>::MarkerWord>,
    Tracked<Option<LoanReceipt<T, S>>>,
    Ghost<Option<(Window<T>, EmptyFrontRead<<S as super::bounded_mp_slot::LinkWord>::MarkerWord>)>>,
    Tracked<Option<QueueEvent>>,
    Tracked<Option<WindowSnap<T>>>,
);

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type ClearMpOutcome<T> = (
    T,
    Ghost<Removal<T>>,
    Tracked<WindowSnap<T>>,
    Tracked<OwnsOccurrence<T>>,
);

/// Atomic slot publication, front observation, and retirement under [`BoundedMpAccess`].
#[allow(
    private_bounds,
    private_interfaces,
    reason = "bounded multi-producer slot operations stay inside crate::queues"
)]
pub(in crate::queues) trait BoundedMpSlot<T>: SlotStorage<T> {
    /// Stages `item` into this claimed vacant slot and publishes it with Release ordering.
    ///
    /// # Safety
    /// The caller must hold the exclusive slot reservation `claim` for this slot.
    unsafe fn publish_bounded_mp(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, Self>>,
        Tracked(claim): Tracked<ClaimReceipt<T, Self>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(writer): Tracked<&mut QueueWrite>,
    ) -> (res: Tracked<Reservation<T>>)
        requires
            old(writer).id() == access.credential_id(), old(writer).claimed(claim.position),
            old(writer).visible(old(view)@),
            claim.valid(access, item, old(view)@),
            access.key().life_key.index(claim.position) < access.slots().len(),
            *self == access.slots()[access.key().life_key.index(claim.position) as int],
        ensures
            final(view)@.contains(old(view)@),
            res@.transfers(access.ledger_id(), access.queue_id(), access.capacity(), claim.occ),
            res@.before.tail() == claim.position,
            old(writer).published(final(writer), final(view)@),
        opens_invariants any
        no_unwind;

    /// Loads this front slot word with Acquire ordering, lending its published parts on hit
    /// or recording an empty-front ledger observation on miss.
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access matching `reader` for this slot.
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    unsafe fn observe_bounded_mp(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, Self>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(prev_snap): Tracked<&WindowSnap<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: ObserveMpOutcome<T, Self>)
        requires
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.claimed(),
            read_cred.id() == access.credential_id(),
            old(view)@.contains(old(reader)@.seen),
            window_snap_valid(*prev_snap, access.key().win_log),
            prev_snap.1@.head == old(reader)@.ticket as nat,
            0 <= old(reader)@.ticket,
            access.key().life_key.index(old(reader)@.ticket) < access.slots().len(),
            *self == access.slots()[access.key().life_key.index(old(reader)@.ticket) as int],
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            out.0.is_some() == out.1@.is_some(),
            *read_cred is Fresh ==> out.0.is_none(),
            out.0.is_none() == out.2@.is_some(),
            out.0.is_none() == out.3@.is_some(),
            out.0.is_none() == out.4@.is_some(),
            out.0 matches Some(word) ==> {
                &&& final(reader)@.loaned()
                &&& read_cred.within_tail(old(reader)@.ticket + 1)
                &&& final(reader)@.seen == final(view)@
                &&& out.1@.unwrap().valid(access, *final(reader))
                &&& out.1@.unwrap().word == word
            },
            out.0 is None ==> {
                &&& !final(reader)@.loaned()
                &&& *final(reader) == *old(reader)
                &&& ({
                    let (stopped, empty_read) = out.2@.unwrap();
                    &&& stopped.valid()
                    &&& stopped.queue == access.queue_id()
                    &&& stopped.capacity == access.capacity()
                    &&& stopped.head == old(reader)@.ticket as nat
                    &&& prev_snap.1@.producers_advance(stopped)
                    &&& *read_cred is Fresh ==> stopped.slots.len() == 0 && stopped.blocks_read()
                    &&& out.3@.unwrap().attests(
                        access.ledger_id(),
                        LedgerEvent::ObservedEmpty { empty_observed: stopped.identities_only() },
                    )
                    &&& window_snap_valid(out.4@.unwrap(), access.key().win_log)
                    &&& out.4@.unwrap().1@ == stopped
                    &&& empty_read.position == old(reader)@.ticket
                    &&& read_cred.visible(old(view)@) ==> read_cred.exhausted(empty_read.position)
                    &&& empty_read.slot_index == access.key().life_key.index(old(reader)@.ticket)
                    &&& empty_read.witnesses_empty(self.link_location(), Self::link_vacancy())
                    &&& empty_read.front_published_stamp.is_none() == stopped.blocks_read()
                })
            },
        opens_invariants [access.namespace()]
        no_unwind;

    /// Takes the acquired payload, clears the slot word with Relaxed ordering, and advances `reader`.
    ///
    /// # Safety
    /// The caller must hold the exclusive [`LoanReceipt`] returned by [`observe_bounded_mp`].
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    unsafe fn clear_bounded_mp(
        &self,
        word: Self::MarkerWord,
        Tracked(access): Tracked<&BoundedMpAccess<T, Self>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(loan): Tracked<LoanReceipt<T, Self>>,
        Tracked(prev_snap): Tracked<&WindowSnap<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: ClearMpOutcome<T>)
        requires
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            old(reader)@.loaned(),
            !old(reader)@.claimed(),
            old(view)@.contains(old(reader)@.seen),
            loan.valid(access, *old(reader)),
            word == loan.word,
            window_snap_valid(*prev_snap, access.key().win_log),
            prev_snap.1@.head == old(reader)@.ticket as nat,
            loan.slot_index < access.slots().len(),
            *self == access.slots()[loan.slot_index as int],
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            !final(reader)@.loaned(),
            final(reader)@.ticket == old(reader)@.ticket + 1,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == final(view)@,
            out.1@.transfers(access.ledger_id(), access.queue_id(), access.capacity()),
            prev_snap.1@.producers_advance(out.1@.before),
            out.1@.item() == loan.occ,
            out.3@.occurrence() == loan.occ,
            out.3@.removed_at(access.ledger_id(), out.1@.before.head),
            out.0 == loan.occ.value,
            window_snap_valid(out.2@, access.key().win_log),
            out.2@.1@ == out.1@.after,
            out.2@.1@.head == final(reader)@.ticket as nat,
        opens_invariants any
        no_unwind;
}

impl<T> TaggedSlot<T> {
    /// Publishes into a tagged slot opening only `access.namespace()`.
    ///
    /// # Safety
    /// The caller must hold the exclusive slot reservation `claim` for this slot.
    #[inline(always)]
    pub(in crate::queues) unsafe fn publish_bounded_mp_in(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(claim): Tracked<ClaimReceipt<T, TaggedSlot<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(writer): Tracked<&mut QueueWrite>,
    ) -> (res: Tracked<Reservation<T>>)
        requires
            old(writer).id() == access.credential_id(), old(writer).claimed(claim.position),
            old(writer).visible(old(view)@),
            claim.valid(access, item, old(view)@),
            access.key().life_key.index(claim.position) < access.slots().len(),
            *self == access.slots()[access.key().life_key.index(claim.position) as int],
        ensures
            final(view)@.contains(old(view)@),
            res@.transfers(access.ledger_id(), access.queue_id(), access.capacity(), claim.occ),
            res@.before.tail() == claim.position,
            old(writer).published(final(writer), final(view)@),
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let ghost orig_view = view@;
        let ghost slot_idx = access.key().life_key.index(claim.position);
        let tracked (claim_proof, vac_cell) = claim.split_vacancy();
        proof {
            TaggedSlot::<T>::match_chunk_cell_vacant(access.slots(), slot_idx, vac_cell.value());
            link_clear::expose_tagged_link_words(self, FULL);
        }
        // SAFETY: `vac_cell` grants exclusive write access to this vacant slot's payload cell.
        let Tracked(staged) = unsafe {
            self.stage_publish_tagged(item, Tracked(vac_cell), Tracked(&mut *view))
        };
        let ghost after_stage = view@;
        proof {
            ThreadView::contains_trans(after_stage, orig_view, claim_proof.slot_right.mark@.seen);
            ThreadView::contains_trans(after_stage, orig_view, claim_proof.slot_right.mark@.granted);
            ThreadView::contains_trans(after_stage, orig_view, access.base_view());
            if let Some(frontier) = writer.progress() {
                ThreadView::contains_trans(after_stage, orig_view, frontier.seen);
            }
        }
        let tracked res_out: Reservation<T>;
        let tracked inv = access.inner_invariant();
        let atomic = self.state.raw_atomic();
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let tracked (mut point, life, before_pair, rest) =
                access.open_publish_word(state, claim_proof.position);
            let ghost (before, before_parts) = before_pair@;
            let ghost before_pt = point;
            let ghost start = view@;
            let Ghost(store) = atomic.store(
                FULL, Ordering::Release, Tracked(view), Tracked(&mut point),
            );
            proof {
                let tracked parts = pack_tagged_publish(
                    access.slots(), slot_idx, staged, item,
                    before_pt, point, start, view@, store,
                );
                let tracked (new_state, res) = access.finish_publish_proof(
                    rest, life, before, before_parts, claim_proof, parts, point,
                    FULL, store, start, view@, writer, *view,
                );
                res_out = res;
                opt_state = Some(new_state);
            }
        });
        proof { ThreadView::contains_trans(view@, after_stage, orig_view); }
        Tracked(res_out)
    }

    /// Takes and clears a tagged front slot opening only `access.namespace()`.
    ///
    /// # Safety
    /// The caller must hold the exclusive [`LoanReceipt`] returned by [`BoundedMpSlot::observe_bounded_mp`].
    #[inline(always)]
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    pub(in crate::queues) unsafe fn clear_bounded_mp_in(
        &self,
        word: u8,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(loan): Tracked<LoanReceipt<T, TaggedSlot<T>>>,
        Tracked(prev_snap): Tracked<&WindowSnap<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: ClearMpOutcome<T>)
        requires
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            old(reader)@.loaned(),
            !old(reader)@.claimed(),
            old(view)@.contains(old(reader)@.seen),
            loan.valid(access, *old(reader)),
            word == loan.word,
            window_snap_valid(*prev_snap, access.key().win_log),
            prev_snap.1@.head == old(reader)@.ticket as nat,
            loan.slot_index < access.slots().len(),
            *self == access.slots()[loan.slot_index as int],
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            !final(reader)@.loaned(),
            final(reader)@.ticket == old(reader)@.ticket + 1,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == final(view)@,
            out.1@.transfers(access.ledger_id(), access.queue_id(), access.capacity()),
            prev_snap.1@.producers_advance(out.1@.before),
            out.1@.item() == loan.occ,
            out.3@.occurrence() == loan.occ,
            out.3@.removed_at(access.ledger_id(), out.1@.before.head),
            out.0 == loan.occ.value,
            window_snap_valid(out.2@, access.key().win_log),
            out.2@.1@ == out.1@.after,
            out.2@.1@.head == final(reader)@.ticket as nat,
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let ghost orig_view = view@;
        let ghost slot_idx = loan.slot_index;
        let ghost tag = loan.tag;
        let ghost msg = loan.msg;
        let ghost occ = loan.occ;
        proof {
            ThreadView::contains_trans(view@, reader@.seen, msg.message);
            ThreadView::contains_trans(view@, reader@.seen, TaggedSlot::<T>::parts_thread_view(loan.parts));
            link_clear::expose_tagged_link_words(self, EMPTY);
        }
        let tracked (parts, loan_snap) = loan.take_parts();
        // SAFETY: `parts` transfers exclusive read custody of this published front slot.
        let (value, Tracked(vac_cell)) = unsafe {
            self.take_before_clear_mp(
                word, Tracked(parts), Ghost(access.slots()), Ghost(slot_idx),
                Ghost(tag), Ghost(msg), Tracked(&mut *view),
            )
        };
        let ghost after_take = view@;
        proof {
            TaggedSlot::<T>::match_chunk_cell_vacant(access.slots(), slot_idx, vac_cell.value());
            ThreadView::contains_trans(view@, orig_view, reader@.seen);
        }
        let tracked inv = access.inner_invariant();
        let ghost rem_out: Removal<T>;
        let tracked snap_out: WindowSnap<T>;
        let tracked occ_out: OwnsOccurrence<T>;
        let atomic = self.state.raw_atomic();
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let tracked (mut point, life, before_pair, rest) =
                access.open_clear_word(state, reader);
            let ghost (before, before_parts) = before_pair@;
            let ghost start = view@;
            let Ghost(clear_store) = atomic.store(
                EMPTY, Ordering::Relaxed, Tracked(view), Tracked(&mut point),
            );
            proof {
                ThreadView::contains_trans(view@, start, vac_cell.thread_view());
                let tracked (new_state, removal, next_snap, owned_occ) =
                    access.finish_clear_proof(
                        rest, life, before, before_parts, reader, Some(prev_snap), &loan_snap,
                        occ, vac_cell, point, clear_store, start, view@,
                    );
                rem_out = removal@;
                snap_out = next_snap;
                occ_out = owned_occ;
                opt_state = Some(new_state);
            }
        });
        proof {
            ThreadView::contains_trans(view@, after_take, orig_view);
            expose_tagged_taken(value, occ.value, after_take);
        }
        (value, Ghost(rem_out), Tracked(snap_out), Tracked(occ_out))
    }
}

} // verus!

#[verus_verify]
impl<T> BoundedMpSlot<T> for TaggedSlot<T> {
    #[inline(always)]
    unsafe fn publish_bounded_mp(
        &self,
        item: T,
        _access: Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        _claim: Tracked<ClaimReceipt<T, TaggedSlot<T>>>,
        _view: Tracked<&mut ViewSeen>,
        _writer: Tracked<&mut QueueWrite>,
    ) -> Tracked<Reservation<T>> {
        // SAFETY: `claim` grants exclusive publish custody for this slot.
        unsafe { self.publish_bounded_mp_in(item, _access, _claim, _view, _writer) }
    }

    #[inline(always)]
    unsafe fn observe_bounded_mp(
        &self,
        _access: Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        _reader: Tracked<&mut PhysicalReader>,
        _read_cred: Tracked<&QueueRead<'_>>,
        _prev_snap: Tracked<&WindowSnap<T>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> ObserveMpOutcome<T, TaggedSlot<T>> {
        proof_decl! {
            let tracked access = _access.get();
            let tracked reader = _reader.get();
            let tracked read_cred = _read_cred.get();
            let tracked prev_snap = _prev_snap.get();
            let tracked view = _view.get();
            access.expose_key();
            let ghost slot_idx = access.key().life_key.index(reader@.ticket);
            link_clear::expose_tagged_link_words(self, EMPTY);
            let tracked inv = access.inner_invariant();
        }
        verus_exec_expr! {{
            let atomic = self.state.raw_atomic();
            let raw_word: u8;
            let tracked mut loan_out: Option<LoanReceipt<T, TaggedSlot<T>>> = None;
            let ghost mut empty_out: Option<(Window<T>, EmptyFrontRead<u8>)> = None;
            let tracked mut cert_out: Option<QueueEvent> = None;
            let tracked mut snap_out: Option<WindowSnap<T>> = None;
            open_atomic_invariant!(inv.inner() => opt_state => {
                let tracked state = opt_state.tracked_unwrap();
                let tracked (life, before_parts, rest) =
                    access.open_observe_state(state, reader);
                let ghost start = view@;
                let (word, Ghost(load)) = atomic.load(
                    Ordering::Acquire, Tracked(view), Tracked(life.points.tracked_borrow(slot_idx)),
                );
                raw_word = word;
                proof {
                    if Self::is_payload_word(word) {
                        let tracked (new_state, receipt) = access.finish_observe_full_proof(
                            rest, life, before_parts@, reader, Some(read_cred), word, load, start, view@,
                        );
                        loan_out = Some(receipt);
                        opt_state = Some(new_state);
                    } else {
                        let tracked (new_state, stopped, cert, stop_snap, empty_read) =
                            access.finish_observe_empty_proof(
                                rest, life, before_parts@, reader, Some(read_cred), Some(prev_snap),
                                word, load, start, view@,
                            );
                        empty_out = Some((stopped@, empty_read@));
                        cert_out = Some(cert);
                        snap_out = Some(stop_snap);
                        opt_state = Some(new_state);
                    }
                }
            });
            let word_out = if Self::is_payload_exec(raw_word) { Some(raw_word) } else { None };
            (word_out, Tracked(loan_out), Ghost(empty_out), Tracked(cert_out), Tracked(snap_out))
        }}
    }

    #[inline(always)]
    unsafe fn clear_bounded_mp(
        &self,
        word: u8,
        _access: Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        _reader: Tracked<&mut PhysicalReader>,
        _loan: Tracked<LoanReceipt<T, TaggedSlot<T>>>,
        _prev_snap: Tracked<&WindowSnap<T>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> ClearMpOutcome<T> {
        // SAFETY: `loan` transfers exclusive front consumption custody for this slot.
        unsafe { self.clear_bounded_mp_in(word, _access, _reader, _loan, _prev_snap, _view) }
    }
}

#[verus_verify]
impl<T: CompactPointer> BoundedMpSlot<T> for PointerSlot<T> {
    #[inline(always)]
    unsafe fn publish_bounded_mp(
        &self,
        item: T,
        _access: Tracked<&BoundedMpAccess<T, PointerSlot<T>>>,
        _claim: Tracked<ClaimReceipt<T, PointerSlot<T>>>,
        _view: Tracked<&mut ViewSeen>,
        _writer: Tracked<&mut QueueWrite>,
    ) -> Tracked<Reservation<T>> {
        proof_decl! {
            let tracked access = _access.get();
            let tracked claim = _claim.get();
            let tracked writer = _writer.get();
            let tracked view = _view.get();
            access.expose_key();
            let ghost orig_view = view@;
            let ghost slot_idx = access.key().life_key.index(claim.position);
            let tracked (claim_proof, vac_cell) = claim.split_vacancy();
            PointerSlot::<T>::match_chunk_cell_vacant(access.slots(), slot_idx, vac_cell.value());
        }
        // SAFETY: `vac_cell` grants exclusive write access to this vacant slot.
        let (raw, _staged_lease) = verus_exec_expr! {
            unsafe { self.stage_publish_mp(item, Tracked(vac_cell), Tracked(&mut *view)) }
        };
        proof_decl! {
            let ghost after_stage = view@;
            link_clear::expose_compact_link_words(self, raw);
            ThreadView::contains_trans(after_stage, orig_view, claim_proof.slot_right.mark@.seen);
            ThreadView::contains_trans(after_stage, orig_view, claim_proof.slot_right.mark@.granted);
            ThreadView::contains_trans(after_stage, orig_view, access.base_view());
            if let Some(frontier) = writer.progress() {
                ThreadView::contains_trans(after_stage, orig_view, frontier.seen);
            }
            let tracked res_out: Reservation<T>;
            let tracked inv = access.inner_invariant();
        }
        verus_exec_expr! {{
            let atomic = self.ptr.raw_atomic();
            open_atomic_invariant!(inv.inner() => opt_state => {
                let tracked state = opt_state.tracked_unwrap();
                let tracked (mut point, life, before_pair, rest) =
                    access.open_publish_word(state, claim_proof.position);
                let ghost (before, before_parts) = before_pair@;
                let ghost before_pt = point;
                let ghost start = view@;
                let Ghost(store) = atomic.store(
                    raw, Ordering::Release, Tracked(view), Tracked(&mut point),
                );
                proof {
                    let tracked parts = pack_compact_publish(
                        access.slots(), slot_idx, raw, _staged_lease.get(), item,
                        before_pt, point, start, view@, store,
                    );
                    let tracked (new_state, res) = access.finish_publish_proof(
                        rest, life, before, before_parts, claim_proof, parts, point,
                        raw, store, start, view@, writer, *view,
                    );
                    res_out = res;
                    opt_state = Some(new_state);
                }
            });
            proof { ThreadView::contains_trans(view@, after_stage, orig_view); }
            Tracked(res_out)
        }}
    }

    #[inline(always)]
    unsafe fn observe_bounded_mp(
        &self,
        _access: Tracked<&BoundedMpAccess<T, PointerSlot<T>>>,
        _reader: Tracked<&mut PhysicalReader>,
        _read_cred: Tracked<&QueueRead<'_>>,
        _prev_snap: Tracked<&WindowSnap<T>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> ObserveMpOutcome<T, PointerSlot<T>> {
        proof_decl! {
            let tracked access = _access.get();
            let tracked reader = _reader.get();
            let tracked read_cred = _read_cred.get();
            let tracked prev_snap = _prev_snap.get();
            let tracked view = _view.get();
            access.expose_key();
            let ghost slot_idx = access.key().life_key.index(reader@.ticket);
            link_clear::expose_compact_link_words(self, ptr::null_mut());
            let tracked inv = access.inner_invariant();
        }
        verus_exec_expr! {{
            let atomic = self.ptr.raw_atomic();
            let raw_word: *mut u8;
            let tracked mut loan_out: Option<LoanReceipt<T, PointerSlot<T>>> = None;
            let ghost mut empty_out: Option<(Window<T>, EmptyFrontRead<*mut u8>)> = None;
            let tracked mut cert_out: Option<QueueEvent> = None;
            let tracked mut snap_out: Option<WindowSnap<T>> = None;
            open_atomic_invariant!(inv.inner() => opt_state => {
                let tracked state = opt_state.tracked_unwrap();
                let tracked (life, before_parts, rest) =
                    access.open_observe_state(state, reader);
                let ghost start = view@;
                let (word, Ghost(load)) = atomic.load(
                    Ordering::Acquire, Tracked(view), Tracked(life.points.tracked_borrow(slot_idx)),
                );
                raw_word = word;
                proof {
                    if Self::is_payload_word(word) {
                        let tracked (new_state, receipt) = access.finish_observe_full_proof(
                            rest, life, before_parts@, reader, Some(read_cred), word, load, start, view@,
                        );
                        loan_out = Some(receipt);
                        opt_state = Some(new_state);
                    } else {
                        let tracked (new_state, stopped, cert, stop_snap, empty_read) =
                            access.finish_observe_empty_proof(
                                rest, life, before_parts@, reader, Some(read_cred), Some(prev_snap),
                                word, load, start, view@,
                            );
                        empty_out = Some((stopped@, empty_read@));
                        cert_out = Some(cert);
                        snap_out = Some(stop_snap);
                        opt_state = Some(new_state);
                    }
                }
            });
            let word_out = if Self::is_payload_exec(raw_word) { Some(raw_word) } else { None };
            (word_out, Tracked(loan_out), Ghost(empty_out), Tracked(cert_out), Tracked(snap_out))
        }}
    }

    #[inline(always)]
    unsafe fn clear_bounded_mp(
        &self,
        word: *mut u8,
        _access: Tracked<&BoundedMpAccess<T, PointerSlot<T>>>,
        _reader: Tracked<&mut PhysicalReader>,
        _loan: Tracked<LoanReceipt<T, PointerSlot<T>>>,
        _prev_snap: Tracked<&WindowSnap<T>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> ClearMpOutcome<T> {
        proof_decl! {
            let tracked access = _access.get();
            let tracked reader = _reader.get();
            let tracked loan = _loan.get();
            let tracked prev_snap = _prev_snap.get();
            let tracked view = _view.get();
            access.expose_key();
            let ghost orig_view = view@;
            let ghost slot_idx = loan.slot_index;
            let ghost tag = loan.tag;
            let ghost msg = loan.msg;
            let ghost occ = loan.occ;
            ThreadView::contains_trans(view@, reader@.seen, msg.message);
            ThreadView::contains_trans(view@, reader@.seen, PointerSlot::<T>::parts_thread_view(loan.parts));
            let tracked (parts, loan_snap) = loan.take_parts();
            link_clear::expose_compact_link_words(self, ptr::null_mut());
        }
        // SAFETY: `parts` transfers exclusive read custody of this published front slot.
        let (taken, _vac_cell) = verus_exec_expr! {
            unsafe {
                self.take_before_clear_mp(
                    word, Tracked(parts), Ghost(access.slots()), Ghost(slot_idx),
                    Ghost(tag), Ghost(msg), Tracked(&mut *view),
                )
            }
        };
        proof_decl! {
            let ghost after_take = view@;
            let tracked vac_cell = _vac_cell.get();
            PointerSlot::<T>::match_chunk_cell_vacant(access.slots(), slot_idx, vac_cell.value());
            ThreadView::contains_trans(view@, orig_view, reader@.seen);
            let tracked inv = access.inner_invariant();
            let ghost rem_out: Removal<T>;
            let tracked snap_out: WindowSnap<T>;
            let tracked occ_out: OwnsOccurrence<T>;
        }
        verus_exec_expr! {{
            let atomic = self.ptr.raw_atomic();
            let null = ptr::null_mut();
            open_atomic_invariant!(inv.inner() => opt_state => {
                let tracked state = opt_state.tracked_unwrap();
                let tracked (mut point, life, before_pair, rest) =
                    access.open_clear_word(state, reader);
                let ghost (before, before_parts) = before_pair@;
                let ghost start = view@;
                let Ghost(clear_store) = atomic.store(
                    null, Ordering::Relaxed, Tracked(view), Tracked(&mut point),
                );
                proof {
                    ThreadView::contains_trans(view@, start, vac_cell.thread_view());
                    let tracked (new_state, removal, next_snap, owned_occ) =
                        access.finish_clear_proof(
                            rest, life, before, before_parts, reader, Some(prev_snap), &loan_snap,
                            occ, vac_cell, point, clear_store, start, view@,
                        );
                    rem_out = removal@;
                    snap_out = next_snap;
                    occ_out = owned_occ;
                    opt_state = Some(new_state);
                }
            });
            proof {
                ThreadView::contains_trans(view@, after_take, orig_view);
                PointerSlot::<T>::taken_matches_later(taken, occ.value, after_take, view@);
            }
            // SAFETY: `taken` came directly from `take_before_clear_mp` above.
            let value = unsafe { Self::finish_take_mp(taken, Tracked(&*view), Ghost(occ.value)) };
            (value, Ghost(rem_out), Tracked(snap_out), Tracked(occ_out))
        }}
    }
}
