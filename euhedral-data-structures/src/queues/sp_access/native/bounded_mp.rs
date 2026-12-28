// verus: proven
//! Native-compiled counter operations for bounded multi-producer queues under `BoundedMpAccess`.

use super::QueueWord;
use super::counter_limits;
use crate::queues::QueueWrite;
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::bounded_mp_types::{
    BoundedMpAccess, ClaimReceipt, EpochSample, HeadObs, OwnsOccurrence, QueueEvent, QueueRead,
    Refusal, TailSample, Window, WindowSnap,
};
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::logs::window_snap_valid;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ownership::LedgerEvent;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::unsigned_ticket_distance;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type MpClaimOutcome<T, S> = (
    Result<i64, i64>,
    Tracked<Option<ClaimReceipt<T, S>>>,
    Tracked<Option<OwnsOccurrence<T>>>,
);

impl QueueWord {
    #[inline(always)]
    pub(in crate::queues) fn mp_sample_tail_bounded<T, S: SlotStorage<T>>(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (i64, Tracked<TailSample>))
        requires self.loc() == access.key().tail_loc,
        ensures
            final(view)@.contains(old(view)@),
            final(view)@.contains(access.base_view()),
            out.1@.valid(access, out.0, final(view)@),
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let ticket: i64;
        let tracked sample: TailSample;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let ghost old_view = view@;
            let (val, Ghost(load), Tracked(live)) = counter_limits::load_tail_obs(
                self, Tracked(view), Tracked(access.borrow_tail_pt(&state)),
            );
            ticket = val;
            proof {
                let tracked (new_state, s) = access.finish_sample_tail(
                    state, val, load, live, old_view, view@,
                );
                opt_state = Some(new_state);
                sample = s;
            }
        });
        (ticket, Tracked(sample))
    }

    #[inline(always)]
    pub(in crate::queues) fn mp_sample_epoch_bounded<T, S: SlotStorage<T>>(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(tail_sample): Tracked<&TailSample>,
        Ghost(tail_val): Ghost<i64>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (i64, Tracked<EpochSample>))
        requires
            self.loc() == access.key().epoch_loc,
            tail_sample.valid(access, tail_val, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            final(view)@.contains(access.base_view()),
            out.1@.valid(access, out.0, final(view)@),
            tail_sample.snap.1@.pos <= out.1@.snap.1@.pos,
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let ticket: i64;
        let tracked sample: EpochSample;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let ghost mid = view@;
            let (val, Ghost(load), Tracked(live)) = counter_limits::load_epoch_obs(
                self, Tracked(view), Tracked(access.borrow_epoch_pt(&state)),
            );
            ticket = val;
            proof {
                let tracked (new_state, s) = access.finish_sample_epoch(
                    state, tail_sample, tail_val, val, load, live, mid, view@,
                );
                opt_state = Some(new_state);
                sample = s;
            }
        });
        (ticket, Tracked(sample))
    }

    #[inline(always)]
    pub(in crate::queues) fn mp_observe_head_bounded<T, S: SlotStorage<T>>(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (i64, Tracked<HeadObs>))
        requires self.loc() == access.key().head_loc,
        ensures
            final(view)@.contains(old(view)@),
            final(view)@.contains(access.base_view()),
            out.1@.valid(access, out.0, final(view)@),
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let ticket: i64;
        let tracked sample: HeadObs;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let ghost old_view = view@;
            let (val, Ghost(load), Tracked(live)) = counter_limits::load_head_obs(
                self, Tracked(view), Tracked(access.borrow_head_pt(&state)),
            );
            ticket = val;
            proof {
                let tracked (new_state, s) = access.finish_observe_head(
                    state, val, load, live, old_view, view@,
                );
                opt_state = Some(new_state);
                sample = s;
            }
        });
        (ticket, Tracked(sample))
    }

    #[inline(always)]
    pub(in crate::queues) fn mp_bounded_full_refusal<T, S: SlotStorage<T>>(
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(tail_sample): Tracked<TailSample>,
        Tracked(epoch_sample): Tracked<EpochSample>,
        Tracked(head_obs): Tracked<HeadObs>,
        Ghost(words): Ghost<(i64, i64)>,
        Tracked(view): Tracked<&ViewSeen>,
        Tracked(writer): Tracked<&QueueWrite>,
    ) -> (refusal: Ghost<Refusal<T>>)
        requires
            writer.id() == access.credential_id(),
            tail_sample.valid(access, words.0, view@),
            epoch_sample.valid(access, words.0, view@),
            head_obs.valid(access, words.1, view@),
            tail_sample.snap.1@.pos <= epoch_sample.snap.1@.pos,
            unsigned_ticket_distance(words.0, words.1) as int == access.key().window_width(),
        ensures
            refusal@.observes(access.ledger_id(), access.queue_id(), access.capacity()),
            writer.progress() matches Some(frontier) ==> frontier.tail == refusal@.at_check.tail(),
        opens_invariants [access.namespace()]
        no_unwind
    {
        let ghost (tail_val, head_val) = words;
        let tracked inv = access.inner_invariant();
        let ghost refusal_val: Refusal<T>;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked mut state = opt_state.tracked_unwrap();
            let tracked (tail_snap, live_tail, Ghost(tail_ev), Ghost(tail_at_load)) =
                tail_sample.into_parts();
            let tracked (epoch_snap, live_epoch, Ghost(epoch_ev), Ghost(epoch_at_load)) =
                epoch_sample.into_parts();
            let tracked (head_snap, live_head, Ghost(head_ev), Ghost(head_at_load)) =
                head_obs.into_parts();
            let ghost prepared;
            proof {
                let tracked (st, prep) = access.prepare_bounded_full(
                    state, &tail_snap, &epoch_snap, &head_snap,
                    tail_ev, epoch_ev, head_ev,
                    tail_at_load, epoch_at_load, head_at_load,
                    tail_val, head_val, view@,
                );
                state = st;
                prepared = prep@;
            }
            counter_limits::bounded_refusal_head_no_wrap(
                Ghost(prepared.0), Ghost(prepared.1), Ghost(prepared.2), Ghost(prepared.3),
                Ghost(prepared.4), Ghost(access.key().window_width()),
                Tracked(live_tail), Tracked(live_epoch), Tracked(live_head), Tracked(view),
            );
            proof {
                let tracked (new_state, r) = access.finish_bounded_full(
                    state, writer, &tail_snap, &epoch_snap, &head_snap,
                    tail_ev, epoch_ev, head_ev,
                    tail_at_load, epoch_at_load, head_at_load,
                    tail_val, head_val, view@,
                );
                opt_state = Some(new_state);
                refusal_val = r@;
            }
        });
        Ghost(refusal_val)
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    pub(in crate::queues) fn mp_renew_epoch_bounded<T, S: SlotStorage<T>>(
        &self,
        current: i64,
        next_epoch: i64,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(tail_sample): Tracked<&TailSample>,
        Tracked(epoch_sample): Tracked<EpochSample>,
        Tracked(head_obs): Tracked<HeadObs>,
        Ghost(head_val): Ghost<i64>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (Result<i64, i64>, Tracked<Option<EpochSample>>))
        requires
            self.loc() == access.key().epoch_loc,
            tail_sample.valid(access, current, old(view)@),
            epoch_sample.valid(access, current, old(view)@),
            head_obs.valid(access, head_val, old(view)@),
            tail_sample.snap.1@.pos <= epoch_sample.snap.1@.pos,
            access.key().window_width() <= i64::MAX,
            (unsigned_ticket_distance(current, head_val) as int) < access.key().window_width(),
            next_epoch == wrapping_add(head_val, access.key().window_width() as i64),
        ensures
            final(view)@.contains(old(view)@),
            out.0.is_ok() == out.1@.is_some(),
            out.1@ matches Some(new_ep) ==> {
                &&& new_ep.valid(access, next_epoch, final(view)@)
                &&& tail_sample.snap.1@.pos < new_ep.snap.1@.pos
                &&& next_epoch != current
            },
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let res: Result<i64, i64>;
        let tracked mut out_sample: Option<EpochSample> = None;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let tracked (mut epoch_pt, rest) = access.extract_epoch_pt(state);
            let ghost old_epoch_pt = epoch_pt;
            let ghost old_view = view@;
            let tracked (epoch_snap, live_epoch, Ghost(epoch_ev), Ghost(epoch_at_load)) =
                epoch_sample.into_parts();
            let tracked (head_snap, live_head, Ghost(head_ev), Ghost(head_at_load)) =
                head_obs.into_parts();
            let tracked rest_prepared;
            let ghost prepared;
            proof {
                let tracked (r, prep) = access.prepare_renew_epoch(
                    rest, old_epoch_pt, current, head_val, old_view,
                    &epoch_snap, epoch_ev, epoch_at_load,
                    &head_snap, head_ev, head_at_load,
                );
                rest_prepared = r;
                prepared = prep@;
            }
            let (cas_res, Ghost(event), Tracked(new_live_ep)) =
                counter_limits::epoch_renewal_cas_no_wrap(
                    self, current, next_epoch, Tracked(view), Tracked(&mut epoch_pt),
                    Ghost(prepared.0), Ghost(prepared.1), Ghost(prepared.2), Ghost(prepared.3),
                    Ghost(access.key().window_width()),
                    Tracked(live_epoch), Tracked(live_head),
                );
            res = cas_res;
            proof {
                if cas_res.is_ok() {
                    ThreadView::contains_strict_contains(view@, event.intermediate_thread_view);
                    ThreadView::contains_trans(view@, event.intermediate_thread_view, old_view);
                }
                let tracked (new_state, sample) = access.finish_renew_epoch_cas(
                    rest_prepared, old_epoch_pt, epoch_pt, current, head_val, next_epoch,
                    old_view, view@, cas_res.is_ok(), event,
                    tail_sample, &epoch_snap, epoch_ev, epoch_at_load,
                    &head_snap, head_ev, head_at_load, new_live_ep,
                );
                opt_state = Some(new_state);
                out_sample = sample;
            }
        });
        (res, Tracked(out_sample))
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    pub(in crate::queues) fn mp_claim_bounded<T, S: SlotStorage<T>>(
        &self,
        tail_val: i64,
        next_tail: i64,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(tail_sample): Tracked<TailSample>,
        Tracked(epoch_sample): Tracked<&EpochSample>,
        Ghost(epoch_val): Ghost<i64>,
        Tracked(writer): Tracked<&mut QueueWrite>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: MpClaimOutcome<T, S>)
        requires
            self.loc() == access.key().tail_loc,
            old(writer).id() == access.credential_id(), old(writer).ready(),
            tail_sample.valid(access, tail_val, old(view)@),
            epoch_sample.valid(access, epoch_val, old(view)@),
            tail_sample.snap.1@.pos <= epoch_sample.snap.1@.pos,
            tail_val != epoch_val,
            next_tail == wrapping_add(tail_val, INCREMENT),
        ensures
            final(view)@.contains(old(view)@),
            out.1@ matches Some(claim) ==> old(writer).reserved(final(writer), claim.position),
            out.0.is_err() ==> *final(writer) == *old(writer),
            out.0.is_ok() == out.1@.is_some(),
            out.0.is_err() == out.2@.is_some(),
            out.1@ matches Some(claim) ==> {
                &&& claim.valid(access, owned.occurrence().value, final(view)@)
                &&& claim.occ == owned.occurrence()
                &&& owned.precedes(access.ledger_id(), claim.position)
                &&& claim.tail_word == tail_val
            },
            out.2@ matches Some(returned) ==> returned == owned,
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let res: Result<i64, i64>;
        let tracked mut claim_out: Option<ClaimReceipt<T, S>> = None;
        let tracked mut owned_out: Option<OwnsOccurrence<T>> = None;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let tracked (mut tail_pt, rest) = access.extract_tail_pt(state);
            let ghost old_tail_pt = tail_pt;
            let ghost old_view = view@;
            let tracked (tail_snap, live_tail, Ghost(tail_ev), Ghost(tail_at_load)) =
                tail_sample.into_parts();
            let tracked rest_prepared;
            let ghost old_tails;
            proof {
                let tracked (r, t) = access.prepare_claim(
                    rest, old_tail_pt, tail_val, old_view,
                    &tail_snap, tail_ev, tail_at_load,
                );
                rest_prepared = r;
                old_tails = t@;
            }
            let (cas_res, Ghost(event)) = counter_limits::tail_cas_no_wrap(
                self, tail_val, next_tail, Tracked(view), Tracked(&mut tail_pt),
                Ghost(old_tails), Tracked(live_tail),
            );
            res = cas_res;
            proof {
                if cas_res.is_ok() {
                    ThreadView::contains_strict_contains(view@, event.intermediate_thread_view);
                    ThreadView::contains_trans(view@, event.intermediate_thread_view, old_view);
                }
                let tracked (new_state, claim, returned) = access.finish_claim_cas(
                    rest_prepared, old_tail_pt, tail_pt, tail_val, next_tail, epoch_val,
                    old_view, view@, cas_res.is_ok(), event,
                    &tail_snap, tail_ev, tail_at_load, epoch_sample, writer, owned,
                );
                opt_state = Some(new_state);
                claim_out = claim;
                owned_out = returned;
            }
        });
        (res, Tracked(claim_out), Tracked(owned_out))
    }

    #[inline(always)]
    pub(in crate::queues) fn sc_enter_bounded<T, S: SlotStorage<T>>(
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(reader): Tracked<&PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(prev_snap): Tracked<Option<&WindowSnap<T>>>,
        Tracked(view): Tracked<&ViewSeen>,
    ) -> (out: (Ghost<Window<T>>, Tracked<QueueEvent>, Tracked<WindowSnap<T>>))
        requires
            reader.id() == access.consumer_id(),
            !reader@.parked,
            !reader@.loaned(),
            reader@.at_published_head(),
            read_cred.id() == access.credential_id(),
            view@.contains(reader@.seen),
            prev_snap matches Some(snap) ==> {
                &&& window_snap_valid(*snap, access.key().win_log)
                &&& snap.1@.head == reader@.ticket as nat
            },
        ensures
            view@.contains(access.allocation_view()),
            view@.contains(access.base_view()),
            out.0@.valid(),
            out.0@.queue == access.queue_id(),
            out.0@.capacity == access.capacity(),
            0 <= reader@.ticket,
            out.0@.head == reader@.ticket as nat,
            *read_cred is Fresh ==> out.0@.slots.len() == 0,
            out.1@.attests(access.ledger_id(), LedgerEvent::Read { observed: out.0@.identities_only() }),
            window_snap_valid(out.2@, access.key().win_log),
            out.2@.1@ == out.0@,
            prev_snap matches Some(snap) ==> snap.1@.producers_advance(out.0@),
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let ghost win_out: Window<T>;
        let tracked cert_out: QueueEvent;
        let tracked snap_out: WindowSnap<T>;
        open_atomic_invariant!(inv.inner() => opt_state => {
            proof {
                let tracked state = opt_state.tracked_unwrap();
                let tracked (new_state, win, cert, snap) = access.finish_sc_enter(
                    state, reader, Some(read_cred), prev_snap, view@,
                );
                opt_state = Some(new_state);
                win_out = win@;
                cert_out = cert;
                snap_out = snap;
            }
        });
        (Ghost(win_out), Tracked(cert_out), Tracked(snap_out))
    }

    #[inline(always)]
    pub(in crate::queues) fn sc_load_head_bounded<T, S: SlotStorage<T>>(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(reader): Tracked<&PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (head: i64)
        requires
            self.loc() == access.key().head_loc,
            reader.id() == access.consumer_id(),
            !reader@.parked,
            reader@.at_published_head(),
            old(view)@.contains(reader@.seen),
        ensures
            final(view)@.contains(old(view)@),
            represents(head, 2 * reader@.ticket),
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        let head_val: i64;
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let ghost old_view = view@;
            let (val, Ghost(load)) = self.0.load(
                Ordering::Relaxed, Tracked(view), Tracked(access.borrow_head_pt(&state)),
            );
            head_val = val;
            proof {
                access.finish_sc_load_head(&state, reader, val, load, old_view, view@);
                opt_state = Some(state);
            }
        });
        head_val
    }

    #[inline(always)]
    pub(in crate::queues) fn sc_publish_head_bounded<T, S: SlotStorage<T>>(
        &self,
        head_val: i64,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(view): Tracked<&mut ViewSeen>,
    )
        requires
            self.loc() == access.key().head_loc,
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.claimed(),
            represents(head_val, 2 * old(reader)@.ticket),
            old(view)@.contains(old(reader)@.seen),
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.ticket,
            final(reader)@.seen == final(view)@,
        opens_invariants [access.namespace()]
        no_unwind
    {
        let tracked inv = access.inner_invariant();
        open_atomic_invariant!(inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            let tracked (mut head_pt, rest) = access.extract_head_pt(state);
            let ghost old_head_pt = head_pt;
            let ghost old_view = view@;
            let Ghost(store) = self.0.store(
                head_val, Ordering::Release, Tracked(view), Tracked(&mut head_pt),
            );
            proof {
                ThreadView::contains_strict_contains(view@, old_view);
                opt_state = Some(access.finish_sc_publish_head(
                    rest, old_head_pt, head_pt, head_val, old_view, view@, store, reader,
                ));
            }
        });
    }
}

} // verus!
