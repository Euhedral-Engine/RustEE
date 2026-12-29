// verus: proven
//! Queue atomic layouts, initialization, and shared access primitives.

// The ordinary and invariant-backed producer reads execute this same Relaxed load.
macro_rules! read_credit_word {
    ($word:expr, $view:expr, $point:expr) => {
        verus_exec_expr! { ($word).0.load(Ordering::Relaxed, Tracked($view), Tracked($point)) }
    };
}

// Both refresh paths execute the same Acquire of the consumer head.
macro_rules! read_credit_head {
    ($word:expr, $view:expr, $point:expr) => {
        verus_exec_expr! { ($word).0.load(Ordering::Acquire, Tracked($view), Tracked($point)) }
    };
}

// Commit the epoch with the same native Relaxed store in either ownership scope.
macro_rules! write_credit_epoch {
    ($word:expr, $value:expr, $view:expr, $point:expr) => {
        verus_exec_expr! { ($word).0.store($value, Ordering::Relaxed, Tracked($view), Tracked($point)) }
    };
}

// Local and shared tail ownership execute this same strong reservation CAS.
macro_rules! claim_tail_word {
    ($word:expr, $current:expr, $next:expr, $view:expr, $point:expr, $limit:expr) => {
        verus_exec_expr! {
            super::counter_limits::compare_in_window($word, $current, $next, Tracked($view), Tracked($point), Tracked($limit))
        }
    };
    ($word:expr, $current:expr, $next:expr, $view:expr, $point:expr) => {
        verus_exec_expr! {
            ($word).0.compare_exchange($current, $next, Ordering::AcqRel, Ordering::Relaxed, Tracked($view), Tracked($point))
        }
    };
}

mod bounded_head;
mod bounded_mp;
mod bounded_refresh;
mod bounded_tail;
mod consumer;
pub(in crate::queues) mod counter_limits;
mod entry;
mod live_ops;
mod multi_producer;
mod resize;
mod shared_claim;
mod shared_sample;
mod single_producer;
mod spsc_words;
mod steps;
mod unified_words;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use shared_sample::{ReadPermit, RefusalLimit};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use steps::won_ledger;

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, PAtomicWeakI64};
use vstd::prelude::*;

use crate::queues::core_config::Config;

#[cfg(verus_keep_ghost)]
use super::verus::{
    EntryCache, EntryRight, HeadFloor, HeadRight, ProducerPositions, ProducerTickets, cache_fields,
    head_fields, marker_fields, ticket_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

verus! {

broadcast use {group_view_history, head_fields, ticket_fields, marker_fields, cache_fields};

#[repr(transparent)]
pub struct ChunkEntry(PAtomicWeakBool);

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
            initial.0@.valid(), initial.0@.owns_tail(),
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
            initial.2@.start() == 0,
            initial.2@.floor() == Some(initial.2@.origin()),
            initial.2@.origin().position == 0,
            initial.2@.origin().stamp == initial.1@.tip(),
            initial.3@@.contains(initial.2@.origin().seen),
            initial.3@@.contains(final(first).reset_seen()),
            initial.0@.epoch_word().hist().thread_view(initial.0@.positions().epoch_stamp).contains(first_seen@),
            initial.0@.tail_word().hist().thread_view(initial.0@.positions().tail_stamp).contains(
                initial.0@.epoch_word().hist().thread_view(initial.0@.positions().epoch_stamp)),
            initial.1@.word().hist().thread_view(initial.1@.tip()).contains(
                initial.0@.tail_word().hist().thread_view(initial.0@.positions().tail_stamp)),
            initial.3@@.contains(initial.1@.word().hist().thread_view(initial.1@.tip())),
            initial.0@.tail_word().get_timestamp(
                initial.0@.tail_word().hist().thread_view(initial.0@.positions().tail_stamp))
                == Some(initial.0@.positions().tail_stamp),
            initial.0@.epoch_word().get_timestamp(
                initial.0@.epoch_word().hist().thread_view(initial.0@.positions().epoch_stamp))
                == Some(initial.0@.positions().epoch_stamp),
            initial.1@.word().get_timestamp(initial.1@.word().hist().thread_view(initial.1@.tip()))
                == Some(initial.1@.tip()),
    )]
    pub(in crate::queues) fn new_tickets(config: &Config) -> (Self, Self, Self) {
        // Each word is created from the view of the one before it, so a reader of a later word's
        // first write has seen the earlier words: epoch, then tail, then head.
        let window = config.window();
        let (epoch, _epoch, _epoch_seen, _epoch_stamp) =
            verus_exec_expr! { PAtomicWeakI64::new_incl(window, Tracked(first_seen)) };
        let (tail, _tail, _tail_seen, _tail_stamp) =
            verus_exec_expr! { PAtomicWeakI64::new_incl(0, Tracked(_epoch_seen.get())) };
        proof_decl! { let tracked head; let tracked head_seen; let ghost floor; }
        let head_word = {
            proof_with! { Tracked(_tail_seen.get()) => (Tracked(head), Tracked(head_seen), Ghost(floor)) }
            Self::new_head()
        };
        proof_decl! {
            let tracked tail_point = _tail.get();
            let tracked epoch_point = _epoch.get();
            let tracked view = first_seen.join(_tail_seen.get()).join(head_seen).join(_epoch_seen.get());
            tail_point.get_timestamp_monotonic(view@, _tail_seen@@);
            epoch_point.get_timestamp_monotonic(view@, _epoch_seen@@);
            head.point.get_timestamp_monotonic(view@, head_seen@);
            assert(represents(0, 0));
            assert(represents(window, window as int));
            let ghost tail_snap = tail_point;
            let tracked tickets = ProducerTickets {
                tail: Some(tail_point),
                tail_snap,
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
        with Tracked(seen): Tracked<ViewSeen> -> initial: (Tracked<HeadRight>, Tracked<ViewSeen>, Ghost<HeadFloor>)
        ensures
            initial.1@@.contains(seen@),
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
        let (atomic, _point, _view, _stamp) =
            verus_exec_expr! { PAtomicWeakI64::new_incl(value, Tracked(seen)) };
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
    #[allow(
        dead_code,
        reason = "verified relaxed/acquire word load retained for unit proof clients"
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
        let (value, _read) = read_credit_word!(self, view, point);
        proof! { assert(point.hist().contains_timestamp(_read@.timestamp)); }
        proof_with! { |= _read }
        value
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
        let _write = write_credit_epoch!(self, value, view, point);
        proof_with! { |= _write }
        ()
    }
}
