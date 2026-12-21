// verus: proven
//! Native queue ticket, entry, and credit accesses.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, PAtomicWeakI64};
use vstd::prelude::*;

use crate::queues::core_config::Config;
use crate::queues::queue_utils::{INCREMENT, RESIZING, sp_credit_epoch};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, load_acquire,
    load_relaxed, store_relaxed, store_release, store_timestamp_in_view, update_fail,
    update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_sub;

#[cfg(verus_keep_ghost)]
use super::verus::{
    BoundaryHead, ConsumerPosition, CreditRenewal, EntryCache, EntryPublication, EntryRight,
    EntryWrite, HeadCursor, HeadFloor, HeadRight, MpEpochHistory, MpQueueWords, MpTailHistory,
    ProducerPositions, ProducerTickets, ResizeClaim, ResizeSample, TailReservation, TicketEvidence,
    TicketObservation, group_access_fields, tail_reservation, ticket_observation,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    credit_epoch, exact_ticket_backstep, exact_wrapping_credit, published_latest,
    refreshed_credit_is_safe, represents, sees_latest,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ticket_period::reservation_count;

verus! {

broadcast use {group_view_history, group_access_fields};

#[repr(transparent)]
pub(in crate::queues) struct ChunkEntry(PAtomicWeakBool);

#[repr(transparent)]
pub(in crate::queues) struct QueueWord(PAtomicWeakI64);

impl ChunkEntry {
    pub(in crate::queues) closed spec fn loc(&self) -> CellId { self.0.loc() }
}

impl QueueWord {
    pub(in crate::queues) closed spec fn loc(&self) -> CellId { self.0.loc() }
}

} // verus!

#[verus_verify]
impl ChunkEntry {
    #[verus_spec(result =>
        with Tracked(tickets): Tracked<&mut Option<ProducerTickets>>, Ghost(start): Ghost<int>
            -> initial: (Tracked<EntryRight>, Tracked<ViewSeen>)
        requires
            if entered { old(tickets).is_none() } else {
                old(tickets).is_some() && old(tickets).unwrap().ready_to_stage(start)
            },
        ensures
            if entered {
                &&& *final(tickets) == *old(tickets)
                &&& initial.0@.owner().is_none()
            } else {
                &&& final(tickets).is_some()
                &&& final(tickets).unwrap().staged(old(tickets).unwrap(), initial.0@.activation())
                &&& initial.0@.owner() == Some(old(tickets).unwrap().positions().head)
            },
            initial.0@.valid(),
            initial.0@.word().loc() == result.loc(),
            initial.0@.initial_entered() == entered,
            initial.0@.start() == start,
            initial.0@.reset_seen() == initial.1@@,
            initial.0@.entry().is_none(),
            initial.0@.word().hist().is_singleton(initial.0@.reset(), (entered, initial.1@@)),
            initial.0@.word().get_timestamp(initial.1@@) == Some(initial.0@.reset()),
    )]
    pub(in crate::queues) fn new(entered: bool) -> Self {
        let (atomic, _point, _view, _stamp) = PAtomicWeakBool::new(entered);
        proof_decl! {
            let ghost owner;
            if let Some(credit) = tickets {
                owner = Some(credit.positions.head);
                credit.positions = ProducerPositions {
                    pending: Some((_point@.loc(), _stamp@)),
                    ..credit.positions
                };
            } else {
                owner = None;
            }
            let tracked right = EntryRight {
                point: _point.get(),
                owner: Ghost(owner),
                reset: _stamp,
                reset_seen: Ghost(_view@@),
                initial_entered: Ghost(entered),
                start: Ghost(start),
                entry: Ghost(None),
            };
        }
        proof_with! { |= (Tracked(right), _view) }
        Self(atomic)
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(tickets): Tracked<&mut ProducerTickets>, Ghost(start): Ghost<int>
            -> write: Ghost<StoreData>
        requires
            old(right).valid(),
            old(tickets).ready_to_stage(start),
            old(tickets).visible(old(view)@),
            old(right).owner() == Some(old(tickets).positions().head),
            self.loc() == old(right).word().loc(),
            self.loc() != old(tickets).active().0,
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).latest() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(tickets).staged(*old(tickets), final(right).activation()),
            final(tickets).visible(final(view)@),
            final(right).owner() == old(right).owner(),
            final(right).word().loc() == self.loc(),
            old(right).latest() < final(right).reset(),
            !final(right).initial_entered(),
            final(right).start() == start,
            final(right).entry().is_none(),
            final(right).reset_seen() == final(view)@,
            write@.order == Ordering::Relaxed,
            write@.timestamp == final(right).reset(),
            store_relaxed(old(right).word(), final(right).word(), old(view)@, final(view)@, false,
                write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the reset receipt with unit"
    )]
    pub(in crate::queues) fn reset(&self) {
        proof_decl! { let ghost reset; }
        verus_exec_expr! {{
            let ghost prior = *right;
            let ghost seen = view@;
            let Ghost(write) = self.0.store(false, Ordering::Relaxed, Tracked(view), Tracked(&mut right.point));
            proof {
                assert(prior.latest() < write.timestamp);
                tickets.tail.get_timestamp_monotonic(view@, seen);
                tickets.epoch.get_timestamp_monotonic(view@, seen);
                right.reset = Ghost(write.timestamp);
                right.reset_seen = Ghost(view@);
                right.initial_entered = Ghost(false);
                right.start = Ghost(start);
                right.entry = Ghost(None);
                tickets.positions = ProducerPositions {
                    pending: Some(right.activation()),
                    ..tickets.positions
                };
                reset = write;
                assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                    implies stamp <= write.timestamp by {
                    if stamp != write.timestamp {
                        assert(prior.point.hist().contains_timestamp(stamp));
                    }
                }
            }
        }};
        proof_with! { |= Ghost(reset) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(boundary): Tracked<BoundaryHead>
            -> event: Ghost<EntryPublication>
        requires
            old(right).valid(),
            self.loc() == old(right).word().loc(),
            self.loc() == boundary.activation().0,
            old(right).reset() == boundary.activation().1,
            old(right).start() == boundary.floor().position,
            old(right).owner().is_some() ==> old(right).owner() == Some(boundary.floor().head),
            old(view)@.contains(old(right).reset_seen()),
            old(view)@.contains(boundary.floor().seen),
            old(right).entry().is_none(),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).reset() == old(right).reset(),
            final(right).owner() == old(right).owner(),
            final(right).reset_seen() == old(right).reset_seen(),
            final(right).initial_entered() == old(right).initial_entered(),
            final(right).start() == old(right).start(),
            final(view)@.contains(old(view)@),
            event@.read.order == Ordering::Relaxed,
            event@.read.timestamp == old(right).reset(),
            load_relaxed(old(right).word(), old(view)@, event@.after_read, old(right).initial_entered(),
                event@.read.timestamp, event@.read.message_view),
            if old(right).initial_entered() {
                &&& *final(right) == *old(right)
                &&& event@.write.is_none()
                &&& final(view)@ == event@.after_read
            } else {
                &&& final(right).entry().is_some()
                &&& final(right).entry().unwrap().floor == boundary.floor()
                &&& event@.write.is_some()
                &&& event@.write.unwrap().order == Ordering::Release
                &&& event@.write.unwrap().timestamp == final(right).latest()
                &&& store_release(old(right).word(), final(right).word(), event@.after_read, final(view)@, true,
                    event@.write.unwrap().timestamp, event@.write.unwrap().message_view)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the marker receipts with unit"
    )]
    pub(in crate::queues) fn publish(&self) {
        proof_decl! { let ghost event; }
        verus_exec_expr! {{
            let ghost prior = *right;
            proof { right.point.get_timestamp_monotonic(view@, right.reset_seen@); }
            let (entered, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(view), Tracked(&right.point));
            let ghost after_read = view@;
            proof { assert(read.timestamp == right.reset@); }
            if !entered {
                let Ghost(write) = self.0.store(true, Ordering::Release, Tracked(view), Tracked(&mut right.point));
                proof {
                    assert(prior.reset@ < write.timestamp);
                    right.entry = Ghost(Some(EntryWrite { stamp: write.timestamp, floor: boundary.floor() }));
                    event = EntryPublication { read, after_read, write: Some(write) };
                    assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                        implies stamp <= write.timestamp by {
                        if stamp != write.timestamp {
                            assert(prior.point.hist().contains_timestamp(stamp));
                        }
                    }
                }
            } else {
                proof { event = EntryPublication { read, after_read, write: None }; }
            }
        }};
        proof_with! { |= Ghost(event) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&mut EntryCache>, Tracked(tickets): Tracked<&ProducerTickets>
            -> read: Ghost<LoadData>
        requires
            tickets.valid(),
            old(cache).current_for(*tickets),
            right.valid(),
            self.loc() == right.word().loc(),
            old(cache).matches(*right, *old(waiting)),
            *old(waiting),
            old(cache).renewed().is_none(),
            old(view)@.contains(right.reset_seen()),
        ensures
            final(cache).matches(*right, *final(waiting)),
            final(cache).current_for(*tickets),
            final(cache).renewed().is_none(),
            final(view)@.contains(old(view)@),
            read@.order == Ordering::Acquire,
            load_acquire(right.word(), old(view)@, final(view)@, !*final(waiting),
                read@.timestamp, read@.message_view),
            if *final(waiting) {
                read@.timestamp == right.reset()
            } else {
                &&& read@.timestamp == right.entry().unwrap().stamp
                &&& final(view)@.contains(final(cache).floor().unwrap().seen)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the marker read receipt with unit"
    )]
    pub(in crate::queues) fn observe(&self, waiting: &mut bool) {
        let (entered, _read) = verus_exec_expr! {{
            proof { right.point.get_timestamp_monotonic(view@, right.reset_seen@); }
            self.0.load(Ordering::Acquire, Tracked(view), Tracked(&right.point))
        }};
        *waiting = !entered;
        proof! {
            if entered {
                assert(_read@.timestamp != right.reset@);
                assert(_read@.timestamp == right.latest());
                cache.floor = Some(right.entry@.unwrap().floor);
            } else {
                assert(_read@.timestamp == right.reset@);
            }
        }
        proof_with! { |= _read }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(cache): Tracked<&mut EntryCache>
        requires tickets.valid(), tickets.positions().pending.is_some(),
        ensures
            final(cache).owner() == tickets.positions().head,
            final(cache).marker() == tickets.positions().pending,
            final(cache).start() == tickets.positions().tail,
            final(cache).floor().is_none(),
            *final(waiting),
            final(cache).renewed().is_none(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn wait_for_entry(waiting: &mut bool) {
        *waiting = true;
        proof! {
            *cache = EntryCache {
                owner: tickets.positions.head,
                marker: tickets.positions.pending,
                start: tickets.positions.tail,
                floor: None,
                renewed: None,
            };
        }
    }
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(first): Tracked<&mut EntryRight>, Tracked(first_seen): Tracked<ViewSeen>
            -> initial: (Tracked<ProducerTickets>, Tracked<HeadRight>, Tracked<EntryCache>, Tracked<ViewSeen>)
        requires
            config.valid_credit_window(),
            old(first).valid(),
            old(first).owner().is_none(),
            old(first).initial_entered(),
            old(first).entry().is_none(),
            old(first).start() == 0,
            first_seen@.contains(old(first).reset_seen()),
        ensures
            initial.0@.valid(),
            initial.0@.visible(initial.3@@),
            initial.0@.tail_word().loc() == result.0.loc(),
            initial.0@.epoch_word().loc() == result.2.loc(),
            initial.0@.positions().head == result.1.loc(),
            initial.0@.positions().window == config.credit_window(),
            initial.0@.positions().bounded == config.bounded_mode(),
            initial.0@.positions().first == old(first).activation(),
            initial.0@.active() == final(first).activation(),
            initial.0@.positions().current.is_none(),
            initial.0@.positions().pending.is_none(),
            final(first).valid(),
            final(first).owner() == Some(result.1.loc()),
            final(first).word() == old(first).word(),
            final(first).reset() == old(first).reset(),
            final(first).reset_seen() == old(first).reset_seen(),
            final(first).start() == 0,
            final(first).initial_entered(),
            final(first).entry().is_none(),
            initial.0@.positions().tail == 0,
            initial.0@.positions().epoch == config.credit_window() as int,
            initial.0@.tail_word().hist().is_singleton(initial.0@.positions().tail_stamp,
                (0, initial.0@.tail_word().hist().thread_view(initial.0@.positions().tail_stamp))),
            initial.0@.epoch_word().hist().is_singleton(initial.0@.positions().epoch_stamp,
                (config.credit_window(), initial.0@.epoch_word().hist().thread_view(initial.0@.positions().epoch_stamp))),
            initial.1@.word().loc() == result.1.loc(),
            initial.1@.valid(),
            initial.1@.positions() == Map::empty().insert(initial.1@.tip(), 0),
            initial.1@.word().hist().is_singleton(initial.1@.tip(), (0, initial.2@.origin().seen)),
            sees_latest(initial.1@.word(), initial.3@@, initial.1@.tip()),
            initial.2@.current_for(initial.0@),
            initial.2@.entered(initial.1@),
            initial.2@.origin().position == 0,
            initial.3@@.contains(initial.2@.origin().seen),
            initial.3@@.contains(final(first).reset_seen()),
    )]
    pub(in crate::queues) fn new_tickets(config: &Config) -> (Self, Self, Self) {
        let (tail, _tail, _tail_seen, _tail_stamp) = PAtomicWeakI64::new(0);
        proof_decl! { let tracked head; let tracked head_seen; let ghost floor; }
        let head_word = {
            proof_with! { => (Tracked(head), Tracked(head_seen), Ghost(floor)) }
            Self::new_head()
        };
        let window = config.window();
        let (epoch, _epoch, _epoch_seen, _epoch_stamp) = PAtomicWeakI64::new(window);
        proof_decl! {
            let tracked tail_point = _tail.get();
            let tracked epoch_point = _epoch.get();
            let tracked view = first_seen.join(_tail_seen.get()).join(head_seen).join(_epoch_seen.get());
            tail_point.get_timestamp_monotonic(view@, _tail_seen@@);
            epoch_point.get_timestamp_monotonic(view@, _epoch_seen@@);
            head.point.get_timestamp_monotonic(view@, head_seen@);
            assert(represents(0, 0));
            assert(represents(window, window as int));
            let tracked tickets = ProducerTickets {
                tail: tail_point,
                epoch: epoch_point,
                positions: ProducerPositions {
                    head: head_word.loc(),
                    window,
                    bounded: config.bounded_mode(),
                    first: first.activation(),
                    current: None,
                    pending: None,
                    tail_stamp: _tail_stamp@,
                    epoch_stamp: _epoch_stamp@,
                    tail: 0,
                    epoch: window as int,
                },
            };
            first.owner = Ghost(Some(head_word.loc()));
            let tracked cache = EntryCache {
                owner: head_word.loc(), marker: None, start: 0, floor: Some(floor), renewed: None,
            };
        }
        proof_with! { |= (Tracked(tickets), Tracked(head), Tracked(cache), Tracked(view)) }
        (Self(tail), head_word, Self(epoch))
    }

    #[inline(always)]
    #[verus_spec(result =>
        with -> initial: (Tracked<HeadRight>, Tracked<ViewSeen>, Ghost<HeadFloor>)
        ensures
            initial.0@.valid(),
            initial.0@.word().loc() == result.loc(),
            initial.0@.word().hist().is_singleton(initial.0@.tip(), (0, initial.1@@)),
            initial.0@.word().get_timestamp(initial.1@@) == Some(initial.0@.tip()),
            initial.0@.positions() == Map::empty().insert(initial.0@.tip(), 0),
            initial.2@.matches(initial.0@),
            initial.2@.stamp == initial.0@.tip(),
            initial.2@.position == 0,
            initial.2@.seen == initial.1@@,
    )]
    fn new_head() -> Self {
        let value = 0i64;
        let (atomic, _point, _view, _stamp) = PAtomicWeakI64::new(value);
        proof_decl! {
            let ghost floor = HeadFloor {
                head: _point@.loc(), stamp: _stamp@, position: value as int, seen: _view@@
            };
            let tracked right = HeadRight {
                point: _point.get(),
                logical: Ghost(Map::empty().insert(_stamp@, value as int)),
                tip: _stamp,
            };
        }
        proof! {
            assert(right.point.hist().contains_timestamp(_stamp@));
            assert forall|stamp: nat| #[trigger] right.logical@.contains_key(stamp)
                <==> right.point.hist().contains_timestamp(stamp) by {
                if right.point.hist().contains_timestamp(stamp) {
                    assert(stamp == _stamp@);
                }
            }
            assert(right.logical@.dom() =~= right.point.hist().dom());
            assert(represents(value, value as int));
            assert(right.valid());
        }
        proof_with! { |= (Tracked(right), _view, Ghost(floor)) }
        Self(atomic)
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(point): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> stamp: Ghost<nat>
        requires self.loc() == point.loc(), order == Ordering::Relaxed || order == Ordering::Acquire,
        ensures
            if order == Ordering::Relaxed {
                load_relaxed(*point, old(view)@, final(view)@, value, stamp@, point.hist().thread_view(stamp@))
            } else {
                load_acquire(*point, old(view)@, final(view)@, value, stamp@, point.hist().thread_view(stamp@))
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn load(&self, order: Ordering) -> i64 {
        let (value, _read) = verus_exec_expr! {
            self.0.load(order, Tracked(view), Tracked(point))
        };
        proof_decl! { let ghost stamp = _read@.timestamp; }
        proof_with! { |= Ghost(stamp) }
        value
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(point): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(latest): Ghost<nat> -> read: Ghost<LoadData>
        requires self.loc() == point.loc(), sees_latest(*point, old(view)@, latest),
        ensures
            read@.order == Ordering::Relaxed,
            read@.timestamp == latest,
            value == point.hist().value(latest),
            load_relaxed(*point, old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            sees_latest(*point, final(view)@, latest),
        opens_invariants none
        no_unwind
    )]
    fn load_latest_relaxed(&self) -> i64 {
        let (value, _read) = verus_exec_expr! {
            self.0.load(Ordering::Relaxed, Tracked(view), Tracked(point))
        };
        proof! { assert(point.hist().contains_timestamp(_read@.timestamp)); }
        proof_with! { |= _read }
        value
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires
            self.loc() == tickets.tail_word().loc(),
            tickets.valid(),
            tickets.visible(old(view)@),
        ensures
            read@.order == Ordering::Relaxed,
            read@.timestamp == tickets.positions().tail_stamp,
            value == tickets.tail_word().hist().value(read@.timestamp),
            load_relaxed(tickets.tail_word(), old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            tickets.visible(final(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sp_load_tail(&self) -> i64 {
        proof_decl! { let ghost read; let ghost before = view@; }
        let value = {
            proof_with! {
                Tracked(&tickets.tail), Tracked(view), Ghost(tickets.positions.tail_stamp) => Ghost(read)
            }
            self.load_latest_relaxed()
        };
        proof! {
            tickets.epoch.get_timestamp_monotonic(view@, before);
        }
        proof_with! { |= Ghost(read) }
        value
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(tickets): Tracked<&ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>
            -> read: Ghost<LoadData>
        requires
            self.loc() == tickets.epoch_word().loc(),
            tickets.valid(),
            tickets.visible(old(view)@),
        ensures
            read@.order == Ordering::Relaxed,
            read@.timestamp == tickets.positions().epoch_stamp,
            value == tickets.epoch_word().hist().value(read@.timestamp),
            load_relaxed(tickets.epoch_word(), old(view)@, final(view)@, value, read@.timestamp, read@.message_view),
            tickets.visible(final(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sp_load_epoch(&self) -> i64 {
        proof_decl! { let ghost read; let ghost before = view@; }
        let value = {
            proof_with! {
                Tracked(&tickets.epoch), Tracked(view), Ghost(tickets.positions.epoch_stamp) => Ghost(read)
            }
            self.load_latest_relaxed()
        };
        proof! {
            tickets.tail.get_timestamp_monotonic(view@, before);
        }
        proof_with! { |= Ghost(read) }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(stamps): Ghost<(nat, nat)>, Ghost(count): Ghost<usize> -> write: Ghost<StoreData>
        requires
            self.loc() == old(tickets).tail_word().loc(),
            old(tickets).valid(),
            old(tickets).visible(old(view)@),
            old(tickets).positions().pending.is_none(),
            stamps == (old(tickets).positions().tail_stamp, old(tickets).positions().epoch_stamp),
            0 < count,
            old(tickets).positions().tail + count as int * INCREMENT as int <= old(tickets).positions().epoch,
            represents(value, old(tickets).positions().tail + count as int * INCREMENT as int),
        ensures
            final(tickets).valid(),
            final(tickets).visible(final(view)@),
            final(tickets).epoch_word() == old(tickets).epoch_word(),
            final(tickets).positions() == (ProducerPositions {
                tail: old(tickets).positions().tail + count as int * INCREMENT as int,
                tail_stamp: write@.timestamp,
                ..old(tickets).positions()
            }),
            write@.order == Ordering::Release,
            old(tickets).positions().tail_stamp < write@.timestamp,
            store_release(old(tickets).tail_word(), final(tickets).tail_word(), old(view)@, final(view)@,
                value, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the tail write receipt with unit"
    )]
    pub(in crate::queues) fn sp_publish_tail(&self, value: i64) {
        proof_decl! { let ghost before = tickets.tail; let ghost seen = view@; }
        let _write = verus_exec_expr! {
            self.0.store(value, Ordering::Release, Tracked(view), Tracked(&mut tickets.tail))
        };
        proof! {
            published_latest(before, tickets.tail, seen, view@, value, tickets.positions.tail_stamp, _write@);
            tickets.epoch.get_timestamp_monotonic(view@, seen);
            assert(INCREMENT == 2) by (compute);
            tickets.positions = ProducerPositions {
                tail: tickets.positions.tail + count as int * INCREMENT as int,
                tail_stamp: _write@.timestamp,
                ..tickets.positions
            };
        }
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(previous =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires self.loc() == old(point).loc(),
        ensures
            exchange@.success_order == Ordering::Release,
            exchange@.failure_order.is_none(),
            exchange@.weak.is_none(),
            update_success(*old(point), *final(point), old(view)@, final(view)@,
                previous, wrapping_add(previous, delta), Ordering::Release, exchange@),
        opens_invariants none
        no_unwind
    )]
    fn fetch_add_release(&self, delta: i64) -> i64 {
        let (previous, _exchange) = verus_exec_expr! {
            self.0.fetch_add_wrapping(delta, Ordering::Release, Tracked(view), Tracked(point))
        };
        proof_with! { |= _exchange }
        previous
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires self.loc() == old(point).loc(), success == Ordering::AcqRel, failure == Ordering::Relaxed,
        ensures
            final(point).loc() == self.loc(),
            exchange@.success_order == Ordering::AcqRel,
            exchange@.failure_order == Some(Ordering::Relaxed),
            exchange@.weak == Some(false),
            match result {
                Ok(previous) => previous == current && update_success(
                    *old(point), *final(point), old(view)@, final(view)@, previous, new, Ordering::AcqRel, exchange@),
                Err(previous) => previous != current && update_fail(
                    *old(point), *final(point), old(view)@, final(view)@, previous, Ordering::Relaxed, exchange@),
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn compare_exchange(
        &self,
        current: i64,
        new: i64,
        success: Ordering,
        failure: Ordering,
    ) -> Result<i64, i64> {
        let (result, _exchange) = verus_exec_expr! {
            self.0.compare_exchange(current, new, success, failure, Tracked(view), Tracked(point))
        };
        proof_with! { |= _exchange }
        result
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(point): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> observed: (Ghost<TicketEvidence>, Ghost<LoadData>)
        requires self.loc() == point.loc(),
        ensures
            observed.1@.order == Ordering::Acquire,
            observed.0@.observation() == (TicketObservation {
                word: self.loc(), ticket: value, stamp: observed.1@.timestamp,
                message: observed.1@.message_view, seen: final(view)@,
            }),
            observed.0@.recorded(*point, final(view)@),
            load_acquire(*point, old(view)@, final(view)@, value, observed.1@.timestamp, observed.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_observe(&self) -> i64 {
        let (value, _read) = verus_exec_expr! {
            self.0.load(Ordering::Acquire, Tracked(view), Tracked(point))
        };
        proof_decl! {
            broadcast use ticket_observation;
            let ghost evidence = TicketEvidence { observation: TicketObservation {
                word: self.loc(), ticket: value, stamp: _read@.timestamp,
                message: _read@.message_view, seen: view@,
            } };
            assert(evidence.observation() == evidence.observation);
        }
        proof_with! { |= (Ghost(evidence), _read) }
        value
    }

    /// The epoch CAS preserves the observed logical epoch across matching writes.
    /// The caller relates the observed tail and head writes to the logical credit calculation.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>, Tracked(progress): Tracked<&mut MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_read): Ghost<TicketEvidence>,
            Ghost(head_read): Ghost<TicketEvidence>, Ghost(head_point): Ghost<AtomicPointsTo<i64>>,
            Ghost(words): Ghost<MpQueueWords>, Ghost(positions): Ghost<(int, int)>
            -> observed: (Ghost<Option<TicketEvidence>>, Ghost<UpdateData>)
        requires
            self.loc() == old(epoch).loc(), self.loc() == words.epoch(),
            old(progress).valid(*old(epoch)),
            tail_read.observation().word == words.tail(), head_point.loc() == words.head(),
            epoch_read.recorded(*old(epoch), old(view)@),
            head_read.recorded(head_point, old(view)@),
            old(view)@.contains(tail_read.observation().seen),
            current == epoch_read.observation().ticket == tail_read.observation().ticket,
            head == head_read.observation().ticket,
            0 < window, window == words.window(),
            represents(current, positions.0), represents(head, positions.1),
            0 <= positions.0 - positions.1 < window,
            old(progress).positions()[epoch_read.observation().stamp] == positions.0,
            old(progress).before_recurrence(epoch_read.observation().stamp),
            old(progress).renewal_fits(*old(epoch), old(view)@, current, positions.1 + window),
        ensures
            final(progress).valid(*final(epoch)),
            result.0 == wrapping_add(head, window),
            represents(result.0, positions.1 + window),
            observed.1@.success_order == Ordering::AcqRel,
            observed.1@.failure_order == Some(Ordering::Relaxed),
            observed.1@.weak == Some(false),
            final(view)@.contains(old(view)@),
            observed.0@.is_some() == result.1.is_ok(),
            match result.1 {
                Ok(previous) => {
                    let evidence = observed.0@.unwrap();
                    &&& previous == current
                    &&& epoch_read.observation().stamp <= observed.1@.load_timestamp
                    &&& old(progress).positions()[observed.1@.load_timestamp] == positions.0
                    &&& final(progress).installed() == old(progress).installed()
                    &&& final(progress).tip() == if old(progress).tip() < observed.1@.load_timestamp + 1 {
                        observed.1@.load_timestamp + 1
                    } else { old(progress).tip() }
                    &&& final(progress).positions() == old(progress).positions().insert(
                        observed.1@.load_timestamp + 1, positions.1 + window)
                    &&& update_success(*old(epoch), *final(epoch), old(view)@, final(view)@,
                        current, result.0, Ordering::AcqRel, observed.1@)
                    &&& evidence.observation() == (TicketObservation {
                        word: self.loc(), ticket: result.0, stamp: observed.1@.load_timestamp + 1,
                        message: observed.1@.store_message_view, seen: final(view)@,
                    })
                    &&& evidence.recorded(*final(epoch), final(view)@)
                    &&& observed.1@.store_message_view.contains(head_read.observation().seen)
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(*old(epoch), *final(epoch), old(view)@, final(view)@,
                        other, Ordering::Relaxed, observed.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_renew_epoch(
        &self,
        current: i64,
        head: i64,
        window: i64,
    ) -> (i64, Result<i64, i64>) {
        let next = head.wrapping_add(window);
        proof_decl! { let ghost event; }
        let result = {
            proof_with! { Tracked(epoch), Tracked(view) => Ghost(event) }
            self.compare_exchange(current, next, Ordering::AcqRel, Ordering::Relaxed)
        };
        proof_decl! {
            broadcast use ticket_observation;
            exact_wrapping_credit(head, current, window, positions.1, positions.0);
            let ghost evidence = if result.is_ok() {
                assert(old(epoch).hist().get_value(event.load_timestamp) == Some(current));
                progress.record_renewal(*old(epoch), *epoch, old(view)@, epoch_read, next, event, positions.1 + window);
                let entry = TicketEvidence { observation: TicketObservation {
                    word: self.loc(), ticket: next, stamp: event.load_timestamp + 1,
                    message: event.store_message_view, seen: view@,
                } };
                assert(entry.observation() == entry.observation);
                Some(entry)
            } else {
                None
            };
        }
        proof_with! { |= (Ghost(evidence), Ghost(event)) }
        (next, result)
    }

    /// The observed tail write must be within one counter period of the current write.
    /// The epoch receipt must grant room for that same logical tail position.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epoch_history): Tracked<&MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(epoch_credit): Ghost<TicketEvidence>,
            Ghost(words): Ghost<MpQueueWords>,
            Ghost(positions): Ghost<(int, int)>, Ghost(wanted): Ghost<i64>
            -> observed: (Tracked<Option<TailReservation>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == words.tail(), old(progress).valid(*old(tail)),
            tail_read.recorded(*old(tail), old(view)@), epoch_credit.recorded(*epoch, old(view)@),
            epoch.loc() == words.epoch(),
            epoch_history.valid(*epoch),
            epoch_history.positions()[epoch_credit.observation().stamp] == positions.1,
            current == tail_read.observation().ticket, current & RESIZING == 0,
            old(progress).before_recurrence(tail_read.observation().stamp),
            old(progress).positions()[tail_read.observation().stamp] == positions.0,
            0 < words.window(),
            represents(current, positions.0), represents(epoch_credit.observation().ticket, positions.1),
            positions.0 % 2 == 0, positions.1 % 2 == 0,
            0 < wanted, wanted % 2 == 0, SINGLE ==> wanted == INCREMENT,
            if SINGLE {
                count == INCREMENT
            } else {
                let room = wrapping_sub(epoch_credit.observation().ticket, current);
                0 < room && count == if wanted < room { wanted } else { room }
            },
            old(tail).hist().is_max_timestamp(tail_read.observation().stamp)
                ==> 0 < positions.1 - positions.0 <= words.window(),
        ensures
            final(progress).valid(*final(tail)), final(view)@.contains(old(view)@),
            observed.1@.success_order == Ordering::AcqRel,
            observed.1@.failure_order == Some(Ordering::Relaxed),
            observed.1@.weak == Some(false),
            observed.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    &&& previous == current
                    &&& observed.1@.load_timestamp == tail_read.observation().stamp
                    &&& old(tail).hist().is_max_timestamp(observed.1@.load_timestamp)
                    &&& final(tail).hist().is_max_timestamp(observed.1@.load_timestamp + 1)
                    &&& final(progress).tip() == observed.1@.load_timestamp + 1
                    &&& final(progress).positions() == old(progress).positions().insert(final(progress).tip(), positions.0 + count)
                    &&& 0 < count <= wanted && positions.0 + count <= positions.1
                    &&& count % 2 == 0
                    &&& count as int == if wanted <= positions.1 - positions.0 { wanted as int } else { positions.1 - positions.0 }
                    &&& represents(wrapping_add(current, count), positions.0 + count)
                    &&& observed.0@.unwrap().interval() == (self.loc(), observed.1@.load_timestamp + 1,
                        positions.0, positions.0 + count)
                    &&& observed.1@.store_message_view.contains(tail_read.observation().message)
                    &&& observed.1@.store_message_view.contains(epoch_credit.observation().seen)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, wrapping_add(current, count), Ordering::AcqRel, observed.1@)
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(*old(tail), *final(tail), old(view)@, final(view)@,
                        other, Ordering::Relaxed, observed.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_claim<const SINGLE: bool>(
        &self,
        current: i64,
        count: i64,
    ) -> Result<i64, i64> {
        proof_decl! { let ghost event; }
        proof! { progress.observed_before_recurrence(*tail, tail_read, view@); }
        let result = {
            proof_with! { Tracked(tail), Tracked(view) => Ghost(event) }
            self.compare_exchange(
                current,
                current.wrapping_add(count),
                Ordering::AcqRel,
                Ordering::Relaxed,
            )
        };
        proof_decl! {
            broadcast use tail_reservation;
            let tracked reservation = if result.is_ok() {
                assert(old(tail).hist().get_value(event.load_timestamp) == Some(current));
                assert(old(tail).hist().contains_timestamp(event.load_timestamp));
                progress.update_is_current(*old(tail), *tail, wrapping_add(current, count), event);
                reservation_count::<SINGLE>(
                    current, epoch_credit.observation().ticket, positions, wanted, count, words.window(),
                );
                progress.append(*old(tail), *tail, wrapping_add(current, count), event, positions.0 + count);
                let tracked reserved = TailReservation {
                    interval: (self.loc(), event.load_timestamp + 1, positions.0, positions.0 + count),
                };
                assert(reserved.interval() == reserved.interval);
                Some(reserved)
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(reservation), Ghost(event)) }
        result
    }

    /// The observed tail write must be within one counter period of the current write.
    /// The caller ties both sample stamps to the same exhausted logical position.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epoch): Tracked<&AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(epoch_history): Tracked<&MpEpochHistory>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(tail_read): Ghost<TicketEvidence>, Ghost(sample): Ghost<ResizeSample>,
            Ghost(config): Ghost<Config>, Ghost(words): Ghost<MpQueueWords>
            -> freeze: (Tracked<Option<ResizeClaim>>, Ghost<UpdateData>)
        requires
            self.loc() == old(tail).loc(), self.loc() == sample.tail, self.loc() == words.tail(),
            epoch.loc() == sample.epoch, epoch.loc() == words.epoch(),
            sample.ticket == current,
            current & RESIZING == 0,
            represents(current, sample.logical_tail),
            config.valid_credit_window(), !config.bounded_mode(), sample.window == config.credit_window(),
            sample.window == words.window(),
            old(progress).valid(*old(tail)), tail_read.recorded(*old(tail), old(view)@),
            tail_read.observation().ticket == current, tail_read.observation().stamp == sample.tail_stamp,
            old(progress).before_recurrence(sample.tail_stamp),
            old(progress).positions()[sample.tail_stamp] == sample.logical_tail,
            epoch.hist().get_value(sample.epoch_stamp) == Some(current),
            epoch_history.valid(*epoch), epoch_history.positions()[sample.epoch_stamp] == sample.logical_tail,
            epoch.get_timestamp(old(view)@) matches Some(seen) && sample.epoch_stamp <= seen,
        ensures
            freeze.1@.success_order == Ordering::AcqRel,
            freeze.1@.failure_order == Some(Ordering::Relaxed),
            freeze.1@.weak == Some(false),
            final(view)@.contains(old(view)@),
            final(progress).valid(*final(tail)),
            freeze.0@.is_some() == result.is_ok(),
            match result {
                Ok(previous) => {
                    let claim = freeze.0@.unwrap();
                    &&& previous == current
                    &&& freeze.1@.load_timestamp == sample.tail_stamp
                    &&& old(tail).hist().is_max_timestamp(sample.tail_stamp)
                    &&& final(tail).hist().is_max_timestamp(sample.tail_stamp + 1)
                    &&& final(progress).tip() == sample.tail_stamp + 1
                    &&& final(progress).positions()
                        == old(progress).positions().insert(final(progress).tip(), sample.logical_tail + RESIZING)
                    &&& update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                        current, current | RESIZING, Ordering::AcqRel, freeze.1@)
                    &&& claim.sample() == sample
                    &&& claim.freeze() == freeze.1@
                    &&& claim.installed().is_none()
                    &&& claim.linked().is_none()
                },
                Err(other) => {
                    &&& *final(progress) == *old(progress)
                    &&& other != current
                    &&& update_fail(*old(tail), *final(tail), old(view)@, final(view)@,
                        other, Ordering::Relaxed, freeze.1@)
                },
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_freeze(&self, current: i64) -> Result<i64, i64> {
        proof_decl! { let ghost event; }
        proof! { progress.observed_before_recurrence(*tail, tail_read, view@); }
        let result = {
            proof_with! { Tracked(tail), Tracked(view) => Ghost(event) }
            self.compare_exchange(
                current,
                current | RESIZING,
                Ordering::AcqRel,
                Ordering::Relaxed,
            )
        };
        proof_decl! {
            let tracked claim = if result.is_ok() {
                assert(old(tail).hist().get_value(event.load_timestamp) == Some(current));
                assert(old(tail).hist().contains_timestamp(event.load_timestamp));
                progress.update_is_current(*old(tail), *tail, current | RESIZING, event);
                assert(RESIZING == 1) by (compute);
                assert(current <= i64::MAX - 1 && (current | 1) == current + 1) by (bit_vector)
                    requires current & 1 == 0;
                exact_wrapping_credit(current, current, RESIZING, sample.logical_tail, sample.logical_tail);
                assert(wrapping_add(current, RESIZING) == current | RESIZING);
                progress.append(*old(tail), *tail, current | RESIZING, event, sample.logical_tail + RESIZING);
                Some(ResizeClaim::begin(sample, event))
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(claim), Ghost(event)) }
        result
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(claim): Tracked<&mut ResizeClaim>, Tracked(point): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(epoch_history): Tracked<&mut MpEpochHistory>,
            Tracked(tail): Tracked<&AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(), self.loc() == old(claim).sample().epoch,
            old(epoch_history).valid(*old(point)), old(epoch_history).sees_install(*old(point), old(view)@),
            old(epoch_history).positions()[old(claim).sample().epoch_stamp] == old(claim).sample().logical_tail,
            old(epoch_history).positions()[old(epoch_history).tip()] <= old(claim).sample().logical_tail + window,
            old(claim).frozen(*tail, old(view)@),
            old(claim).installed().is_none(), old(claim).linked().is_none(),
            ticket == old(claim).sample().ticket, window == old(claim).sample().window,
            0 < window, represents(ticket, old(claim).sample().logical_tail),
            old(point).hist().get_value(old(claim).sample().epoch_stamp) == Some(ticket),
            old(point).get_timestamp(old(view)@) matches Some(seen) && old(claim).sample().epoch_stamp <= seen,
        ensures
            final(claim).sample() == old(claim).sample(),
            final(claim).freeze() == old(claim).freeze(),
            final(claim).linked().is_none(),
            final(claim).installed() == Some((write@, final(view)@)),
            final(claim).frozen(*tail, final(view)@),
            final(epoch_history).valid(*final(point)), final(epoch_history).installed() == write@.timestamp,
            final(epoch_history).tip() == write@.timestamp,
            final(epoch_history).positions() == old(epoch_history).positions().insert(
                write@.timestamp, old(claim).sample().logical_tail + window),
            sees_latest(*final(point), final(view)@, write@.timestamp),
            write@.order == Ordering::Relaxed,
            old(claim).sample().epoch_stamp < write@.timestamp,
            represents(wrapping_add(ticket, window), old(claim).sample().logical_tail + window),
            store_relaxed(*old(point), *final(point), old(view)@, final(view)@,
                wrapping_add(ticket, window), write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the epoch receipt with unit"
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the epoch receipt"
    )]
    pub(in crate::queues) fn mp_install_epoch(&self, ticket: i64, window: i64) {
        proof_decl! { let ghost event; let ghost before = view@; }
        let epoch = ticket.wrapping_add(window);
        {
            proof_with! { Tracked(point), Tracked(view) => Ghost(event) }
            self.store_relaxed(epoch)
        };
        proof! {
            exact_wrapping_credit(ticket, ticket, window, claim.sample.logical_tail, claim.sample.logical_tail);
            tail.get_timestamp_monotonic(view@, before);
            epoch_history.record_install(*old(point), *point, before, view@, epoch, event, claim.sample.logical_tail + window);
            claim.installed = Some((event, view@));
        }
        proof_with! { |= Ghost(event) }
        ()
    }

    #[inline(always)]
    #[verus_spec(previous =>
        with Tracked(claim): Tracked<ResizeClaim>, Tracked(tail): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(progress): Tracked<&mut MpTailHistory>, Tracked(view): Tracked<&mut ViewSeen>
            -> exchange: Ghost<UpdateData>
        requires
            self.loc() == old(tail).loc(),
            claim.frozen(*old(tail), old(view)@),
            old(progress).valid(*old(tail)),
            old(progress).positions()[claim.freeze().load_timestamp + 1] == claim.sample().logical_tail + RESIZING,
            claim.installed().is_some(), claim.linked().is_some(),
            old(view)@.contains(claim.linked().unwrap().message_view),
            claim.linked().unwrap().message_view.contains(claim.installed().unwrap().1),
            claim.sample().ticket & RESIZING == 0,
            represents(claim.sample().ticket, claim.sample().logical_tail),
        ensures
            exchange@.success_order == Ordering::Release,
            exchange@.failure_order.is_none(),
            exchange@.weak.is_none(),
            exchange@.load_timestamp == claim.freeze().load_timestamp + 1,
            previous == claim.sample().ticket | RESIZING,
            wrapping_add(previous, RESIZING) == wrapping_add(claim.sample().ticket, INCREMENT),
            wrapping_add(previous, RESIZING) & RESIZING == 0,
            represents(wrapping_add(previous, RESIZING), claim.sample().logical_tail + INCREMENT),
            exchange@.store_message_view.contains(claim.installed().unwrap().1),
            exchange@.store_message_view.contains(claim.linked().unwrap().message_view),
            update_success(*old(tail), *final(tail), old(view)@, final(view)@,
                previous, wrapping_add(previous, RESIZING), Ordering::Release, exchange@),
            sees_latest(*final(tail), final(view)@, exchange@.load_timestamp + 1),
            final(progress).valid(*final(tail)),
            final(progress).tip() == exchange@.load_timestamp + 1,
            final(progress).positions() == old(progress).positions().insert(final(progress).tip(),
                claim.sample().logical_tail + INCREMENT),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn mp_finish_resize(&self) -> i64 {
        proof_decl! { let ghost event; let ghost prior = *tail; let ghost before = view@; }
        let previous = {
            proof_with! { Tracked(tail), Tracked(view) => Ghost(event) }
            self.fetch_add_release(RESIZING)
        };
        proof! {
            assert(prior.hist().contains_timestamp(event.load_timestamp));
            let ticket = claim.sample.ticket;
            assert(RESIZING == 1) by (compute);
            assert(INCREMENT == 2) by (compute);
            assert(ticket <= i64::MAX - 1 && (ticket | 1) == ticket + 1) by (bit_vector)
                requires ticket & 1 == 0;
            let next = wrapping_add(ticket, 2);
            if ticket == i64::MAX - 1 {
                assert(next == i64::MIN);
                assert(next & 1 == 0) by (bit_vector) requires next == i64::MIN;
            } else {
                assert(next == ticket + 2);
                assert(next & 1 == 0) by (bit_vector) requires next == ticket + 2, ticket & 1 == 0;
            }
            assert(wrapping_add(previous, 1) == wrapping_add(ticket, 2));
            exact_wrapping_credit(ticket, ticket, INCREMENT, claim.sample.logical_tail, claim.sample.logical_tail);
            published_latest(prior, *tail, before, view@, wrapping_add(previous, RESIZING), event.load_timestamp,
                StoreData { order: Ordering::Release, timestamp: event.load_timestamp + 1, message_view: event.store_message_view });
            progress.update_is_current(prior, *tail, wrapping_add(previous, RESIZING), event);
            progress.append(prior, *tail, wrapping_add(previous, RESIZING), event, claim.sample.logical_tail + INCREMENT);
        }
        proof_with! { |= Ghost(event) }
        previous
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
            -> write: Ghost<StoreData>
        requires self.loc() == old(point).loc(),
        ensures
            final(point).loc() == self.loc(),
            write@.order == Ordering::Relaxed,
            store_relaxed(*old(point), *final(point), old(view)@, final(view)@,
                value, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the write receipt with unit"
    )]
    pub(in crate::queues) fn store_relaxed(&self, value: i64) {
        let _write = verus_exec_expr! {
            self.0.store(value, Ordering::Relaxed, Tracked(view), Tracked(point))
        };
        proof_with! { |= _write }
        ()
    }

    #[inline(always)]
    #[verus_spec(value =>
        with Tracked(right): Tracked<&HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(limit): Ghost<u64> -> read: (Tracked<HeadCursor>, Ghost<LoadData>)
        requires
            self.loc() == right.word().loc(),
            right.valid(),
            sees_latest(right.word(), old(view)@, right.tip()),
        ensures
            read.1@.order == Ordering::Relaxed,
            read.1@.timestamp == right.tip(),
            load_relaxed(right.word(), old(view)@, final(view)@, value, read.1@.timestamp, read.1@.message_view),
            sees_latest(right.word(), final(view)@, right.tip()),
            read.0@.current_for(*right),
            read.0@.at(value),
            read.0@.position() == (ConsumerPosition {
                word: self.loc(), first: right.positions()[right.tip()], published_stamp: right.tip(),
                limit, completed: 0, pending: false,
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_load_head(&self) -> i64 {
        proof_decl! { let ghost observed; }
        let value = {
            proof_with! { Tracked(&right.point), Tracked(view), Ghost(right.tip@) => Ghost(observed) }
            self.load_latest_relaxed()
        };
        proof_decl! {
            let tracked cursor = HeadCursor { position: ConsumerPosition {
                word: self.loc(), first: right.logical@[right.tip@], published_stamp: right.tip@,
                limit, completed: 0, pending: false,
            } };
        }
        proof_with! { |= (Tracked(cursor), Ghost(observed)) }
        value
    }

    #[inline(always)]
    #[verus_spec(more =>
        with Tracked(cursor): Tracked<&HeadCursor>
        requires
            cursor.valid(),
            !cursor.position().pending,
            cursor.position().completed == total,
            cursor.position().limit == limit,
        ensures
            more == (total < limit),
            !more ==> cursor.position().completed == cursor.position().limit,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_continue(total: u64, limit: u64) -> bool {
        total < limit
    }

    #[inline(always)]
    #[verus_spec(next =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires
            old(cursor).at(ticket),
            !old(cursor).position().pending,
            old(cursor).position().completed < old(cursor).position().limit,
        ensures
            final(cursor).at(next),
            final(cursor).position().logical() == old(cursor).position().logical() + INCREMENT,
            final(cursor).position() == (ConsumerPosition {
                completed: if PENDING { old(cursor).position().completed } else { (old(cursor).position().completed + 1) as u64 },
                pending: PENDING,
                ..old(cursor).position()
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_advance<const PENDING: bool>(ticket: i64) -> i64 {
        proof! {
            assert(INCREMENT == 2) by (compute);
            let logical = cursor.position.logical();
            exact_wrapping_credit(ticket, ticket, INCREMENT, logical, logical);
            cursor.position = ConsumerPosition {
                completed: if PENDING { cursor.position.completed } else { (cursor.position.completed + 1) as u64 },
                pending: PENDING,
                ..cursor.position
            };
        }
        ticket.wrapping_add(INCREMENT)
    }

    #[inline(always)]
    #[verus_spec(accepted =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires
            old(cursor).valid(),
            old(cursor).position().pending,
            old(cursor).position().completed == total,
        ensures
            final(cursor).valid(),
            accepted == total + 1,
            final(cursor).position().logical() == old(cursor).position().logical(),
            final(cursor).position() == (ConsumerPosition {
                completed: accepted,
                pending: false,
                ..old(cursor).position()
            }),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_accept(total: u64) -> u64 {
        let accepted = total + 1;
        proof! {
            cursor.position = ConsumerPosition { completed: accepted, pending: false, ..cursor.position };
        }
        accepted
    }

    #[inline(always)]
    #[verus_spec(restored =>
        with Tracked(cursor): Tracked<&mut HeadCursor>
        requires old(cursor).at(ticket), old(cursor).position().pending,
        ensures
            final(cursor).at(restored),
            final(cursor).position() == (ConsumerPosition { pending: false, ..old(cursor).position() }),
            final(cursor).position().logical() == old(cursor).position().logical() - INCREMENT,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn sc_restore(ticket: i64) -> i64 {
        proof! {
            assert(INCREMENT == 2) by (compute);
            exact_ticket_backstep(ticket, cursor.position.logical());
            cursor.position = ConsumerPosition { pending: false, ..cursor.position };
        }
        ticket.wrapping_sub(INCREMENT)
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<HeadCursor> -> publication: Ghost<(HeadFloor, StoreData)>
        requires
            self.loc() == old(right).word().loc(),
            cursor.current_for(*old(right)),
            cursor.at(value),
            !cursor.position().pending,
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication@.0.stamp, cursor.position().logical()),
            old(right).tip() < publication@.0.stamp == final(right).tip(),
            publication@.0.matches(*final(right)),
            publication@.0.position == cursor.position().logical(),
            publication@.0.seen == final(view)@,
            publication@.1.order == Ordering::Release,
            publication@.1.timestamp == publication@.0.stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@,
                value, publication@.1.timestamp, publication@.1.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the head receipt with unit"
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the head receipt"
    )]
    pub(in crate::queues) fn sc_publish_head(&self, value: i64) {
        proof_decl! { let ghost output; }
        {
            proof_with! { Tracked(right), Tracked(view), Ghost(cursor.position.logical()) => Ghost(output) }
            self.publish_head(value)
        };
        proof_with! { |= Ghost(output) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(position): Ghost<int> -> publication: Ghost<(HeadFloor, StoreData)>
        requires
            self.loc() == old(right).word().loc(),
            old(right).valid(),
            old(right).positions()[old(right).tip()] <= position,
            represents(value, position),
            position % 2 == 0,
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).tip() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication@.0.stamp, position),
            old(right).tip() < publication@.0.stamp == final(right).tip(),
            publication@.0.matches(*final(right)),
            publication@.0.position == position,
            publication@.0.seen == final(view)@,
            publication@.1.order == Ordering::Release,
            publication@.1.timestamp == publication@.0.stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@, value,
                publication@.1.timestamp, publication@.1.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the head receipt with unit"
    )]
    fn publish_head(&self, value: i64) {
        proof_decl! { let ghost publication; }
        verus_exec_expr! {{
            let ghost prior = *right;
            let Ghost(write) = self.0.store(value, Ordering::Release, Tracked(view), Tracked(&mut right.point));
            proof {
                assert(prior.tip@ < write.timestamp);
                right.logical = Ghost(prior.logical@.insert(write.timestamp, position));
                right.tip = Ghost(write.timestamp);
                assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                    implies stamp <= write.timestamp by {
                    if stamp != write.timestamp {
                        assert(prior.point.hist().contains_timestamp(stamp));
                    }
                }
                assert(right.logical@.dom() =~= right.point.hist().dom());
                assert forall|stamp: nat| #[trigger] right.logical@.contains_key(stamp) implies {
                    &&& represents(right.point.hist().value(stamp), right.logical@[stamp])
                    &&& right.logical@[stamp] % 2 == 0
                } by {
                    if stamp != write.timestamp {
                        assert(prior.logical@.contains_key(stamp));
                    }
                }
                assert forall|older: nat, newer: nat|
                    #![trigger right.logical@[older], right.logical@[newer]]
                    older <= newer && right.logical@.contains_key(older)
                    && right.logical@.contains_key(newer) implies
                        right.logical@[older] <= right.logical@[newer] by {
                    if older != write.timestamp {
                        if newer == write.timestamp {
                            assert(prior.logical@.contains_key(older));
                            assert(prior.point.hist().contains_timestamp(older));
                            assert(older <= prior.tip@);
                            assert(prior.logical@[older] <= prior.logical@[prior.tip@]);
                        } else {
                            assert(prior.logical@.contains_key(older));
                            assert(prior.logical@.contains_key(newer));
                            assert(prior.logical@[older] <= prior.logical@[newer]);
                        }
                    } else {
                        assert(right.point.hist().contains_timestamp(newer));
                        assert(newer <= write.timestamp);
                        assert(newer == write.timestamp);
                    }
                }
                let floor = HeadFloor { head: self.loc(), stamp: write.timestamp, position, seen: view@ };
                publication = (floor, write);
            }
        }};
        proof_with! { |= Ghost(publication) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<&mut HeadCursor>, Tracked(entry): Tracked<&EntryRight>
            -> publication: (Tracked<BoundaryHead>, Ghost<StoreData>)
        requires
            self.loc() == old(right).word().loc(),
            old(cursor).current_for(*old(right)),
            old(cursor).at(value),
            !old(cursor).position().pending,
            entry.valid(),
            entry.owner().is_some() ==> entry.owner() == Some(self.loc()),
            old(cursor).position().logical() == entry.start(),
            sees_latest(old(right).word(), old(view)@, old(right).tip()),
        ensures
            final(right).valid(),
            final(cursor).at(value),
            final(cursor).current_for(*final(right)),
            final(cursor).position() == (ConsumerPosition {
                published_stamp: publication.1@.timestamp, ..old(cursor).position()
            }),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication.0@.floor().stamp, old(cursor).position().logical()),
            old(right).tip() < publication.0@.floor().stamp == final(right).tip(),
            publication.0@.activation() == entry.activation(),
            publication.0@.floor().matches(*final(right)),
            publication.0@.floor().position == old(cursor).position().logical(),
            publication.0@.floor().seen == final(view)@,
            publication.1@.order == Ordering::Release,
            publication.1@.timestamp == publication.0@.floor().stamp,
            store_release(old(right).word(), final(right).word(), old(view)@, final(view)@, value,
                publication.1@.timestamp, publication.1@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the boundary receipt with unit"
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the head write receipt"
    )]
    pub(in crate::queues) fn publish_boundary(&self, value: i64) {
        proof_decl! { let ghost output; }
        {
            proof_with! { Tracked(right), Tracked(view), Ghost(cursor.position.logical()) => Ghost(output) }
            self.publish_head(value)
        };
        proof! {
            cursor.position = ConsumerPosition { published_stamp: output.1.timestamp, ..cursor.position };
        }
        proof_decl! { let tracked boundary = BoundaryHead::new(entry.activation(), output.0); let ghost write = output.1; }
        proof_with! { |= (Tracked(boundary), Ghost(write)) }
        ()
    }

    #[inline(always)]
    #[verus_verify(rlimit(20))]
    #[verus_spec(result =>
        with Tracked(tickets): Tracked<&mut ProducerTickets>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&EntryCache> -> write: Ghost<StoreData>
        requires
            self.loc() == old(tickets).epoch_word().loc(),
            old(tickets).valid(),
            old(tickets).visible(old(view)@),
            !old(tickets).positions().bounded,
            window == old(tickets).positions().window,
            old(tickets).positions().epoch == old(tickets).positions().tail,
            old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == tail,
            old(tickets).positions().pending.is_some(),
            cache.owner() == old(tickets).positions().head,
            cache.marker() == old(tickets).positions().pending,
            cache.floor().is_none(),
            cache.renewed().is_none(),
            cache.start() == old(tickets).positions().tail,
        ensures
            final(tickets).valid(),
            final(tickets).visible(final(view)@),
            final(tickets).tail_word() == old(tickets).tail_word(),
            final(tickets).positions() == (ProducerPositions {
                epoch: old(tickets).positions().tail + window,
                current: old(tickets).positions().pending,
                pending: None,
                epoch_stamp: write@.timestamp,
                ..old(tickets).positions()
            }),
            cache.current_for(*final(tickets)),
            represents(result, cache.start() + window),
            write@.order == Ordering::Relaxed,
            old(tickets).positions().epoch_stamp < write@.timestamp,
            store_relaxed(old(tickets).epoch_word(), final(tickets).epoch_word(), old(view)@, final(view)@,
                result, write@.timestamp, write@.message_view),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the window write receipt"
    )]
    pub(in crate::queues) fn grant_window(&self, tail: i64, window: i64) -> i64 {
        let granted = tail.wrapping_add(window);
        proof_decl! {
            exact_wrapping_credit(tail, tail, window, cache.start, cache.start);
            let ghost write;
            let ghost before = tickets.epoch;
            let ghost seen = view@;
        }
        {
            proof_with! { Tracked(&mut tickets.epoch), Tracked(view) => Ghost(write) }
            self.store_relaxed(granted)
        };
        proof! {
            published_latest(before, tickets.epoch, seen, view@, granted, tickets.positions.epoch_stamp, write);
            tickets.tail.get_timestamp_monotonic(view@, seen);
            tickets.positions = ProducerPositions {
                epoch: tickets.positions.tail + window,
                current: tickets.positions.pending,
                pending: None,
                epoch_stamp: write.timestamp,
                ..tickets.positions
            };
        }
        proof_with! { |= Ghost(write) }
        granted
    }

    #[inline(always)]
    #[verus_verify(rlimit(20))]
    #[verus_spec(result =>
        with Tracked(head): Tracked<&HeadRight>, Tracked(tickets): Tracked<&mut ProducerTickets>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(cache): Tracked<&mut EntryCache>
            -> renewal: Ghost<CreditRenewal>
        requires
            self.loc() == head.word().loc(),
            self.loc() == old(tickets).positions().head,
            epoch.loc() == old(tickets).epoch_word().loc(),
            old(tickets).valid(),
            old(tickets).visible(old(view)@),
            old(tickets).positions().epoch == old(tickets).positions().tail,
            old(tickets).tail_word().hist().value(old(tickets).positions().tail_stamp) == tail,
            window == old(tickets).positions().window,
            head.valid(),
            old(cache).current_for(*old(tickets)),
            old(cache).entered(*head),
            old(view)@.contains(old(cache).origin().seen),
            old(tickets).positions().tail == old(cache).origin().position + window,
            head.positions()[head.tip()] <= old(tickets).positions().tail,
        ensures
            final(view)@.contains(old(view)@),
            final(tickets).valid(),
            final(tickets).visible(final(view)@),
            final(tickets).tail_word() == old(tickets).tail_word(),
            final(tickets).epoch_word().loc() == epoch.loc(),
            final(cache).current_for(*final(tickets)),
            final(cache).entered(*head),
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).floor() == old(cache).floor(),
            renewal@.read.order == Ordering::Acquire,
            renewal@.floor.matches(*head),
            renewal@.floor.stamp == renewal@.read.timestamp,
            load_acquire(head.word(), old(view)@, renewal@.floor.seen, renewal@.sampled,
                renewal@.read.timestamp, renewal@.read.message_view),
            result == credit_epoch(renewal@.sampled, tail, window),
            if result.is_some() {
                &&& renewal@.epoch_write.is_some()
                &&& renewal@.epoch_write.unwrap().order == Ordering::Relaxed
                &&& old(tickets).positions().epoch_stamp < renewal@.epoch_write.unwrap().timestamp
                &&& final(tickets).positions() == (ProducerPositions {
                    epoch_stamp: renewal@.epoch_write.unwrap().timestamp,
                    epoch: renewal@.floor.position + window,
                    ..old(tickets).positions()
                })
                &&& final(cache).renewed() == Some(renewal@.floor)
                &&& final(view)@.contains(final(cache).origin().seen)
                &&& old(cache).origin().position < final(cache).origin().position <= head.positions()[head.tip()]
                &&& represents(result.unwrap(), final(cache).origin().position + window)
                &&& 0 < final(cache).origin().position + window - old(tickets).positions().tail <= window
                &&& store_relaxed(old(tickets).epoch_word(), final(tickets).epoch_word(), renewal@.floor.seen, final(view)@,
                    result.unwrap(), renewal@.epoch_write.unwrap().timestamp, renewal@.epoch_write.unwrap().message_view)
            } else {
                &&& renewal@.epoch_write.is_none()
                &&& final(view)@ == renewal@.floor.seen
                &&& *final(cache) == *old(cache)
                &&& *final(tickets) == *old(tickets)
            },
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unnecessary_operation,
        reason = "the block captures the epoch write receipt"
    )]
    pub(in crate::queues) fn refresh(
        &self,
        epoch: &QueueWord,
        tail: i64,
        window: i64,
    ) -> Option<i64> {
        proof_decl! {
            let ghost _renewal;
            let ghost observation;
            let ghost origin = cache.origin();
            let ghost before = tickets.epoch;
            let ghost seen = view@;
            let ghost logical_tail = tickets.positions.tail;
        }
        let value = verus_exec_expr! {{
            proof { head.point.get_timestamp_monotonic(view@, origin.seen); }
            let (value, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(view), Tracked(&head.point));
            proof {
                let stamp = read.timestamp;
                assert(head.logical@.contains_key(stamp));
                assert(origin.position <= head.logical@[stamp] <= head.logical@[head.tip@]);
                refreshed_credit_is_safe(value, tail, window, head.logical@[stamp], logical_tail,
                    head.logical@[head.tip@]);
                tickets.epoch.get_timestamp_monotonic(view@, seen);
                tickets.tail.get_timestamp_monotonic(view@, seen);
                observation = read;
                _renewal = HeadFloor { head: self.loc(), stamp, position: head.logical@[stamp], seen: view@ };
            }
            value
        }};
        if let Some(granted) = sp_credit_epoch(value, tail, window) {
            proof_decl! { let ghost write; }
            {
                proof_with! { Tracked(&mut tickets.epoch), Tracked(view) => Ghost(write) }
                epoch.store_relaxed(granted)
            };
            proof! {
                published_latest(before, tickets.epoch, _renewal.seen, view@, granted, tickets.positions.epoch_stamp, write);
                tickets.tail.get_timestamp_monotonic(view@, _renewal.seen);
                tickets.positions = ProducerPositions {
                    epoch: _renewal.position + window,
                    epoch_stamp: write.timestamp,
                    ..tickets.positions
                };
                cache.renewed = Some(_renewal);
            }
            proof_decl! {
                let ghost renewal = CreditRenewal {
                    sampled: value, read: observation, floor: _renewal, epoch_write: Some(write),
                };
            }
            proof_with! { |= Ghost(renewal) }
            Some(granted)
        } else {
            proof_decl! {
                let ghost renewal = CreditRenewal {
                    sampled: value, read: observation, floor: _renewal, epoch_write: None,
                };
            }
            proof_with! { |= Ghost(renewal) }
            None
        }
    }
}
