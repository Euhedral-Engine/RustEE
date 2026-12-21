// verus: proven
//! Native single-producer entry and credit accesses.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, PAtomicWeakI64};
use vstd::prelude::*;

use crate::queues::queue_utils::sp_credit_epoch;

#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, load_acquire,
    load_relaxed, store_relaxed, store_release, store_timestamp_in_view, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

#[cfg(verus_keep_ghost)]
use super::verus::{
    BoundaryHead, CreditRenewal, EntryCache, EntryPublication, EntryRight, EntryWrite, HeadFloor,
    HeadRight, group_access_fields,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    credit_epoch, exact_wrapping_credit, published_latest, refreshed_credit_is_safe, represents,
    sees_latest,
};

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
        with Ghost(start): Ghost<int> -> initial: (Tracked<EntryRight>, Tracked<ViewSeen>)
        ensures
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
            let tracked right = EntryRight {
                point: _point.get(),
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
            Ghost(start): Ghost<int> -> write: Ghost<StoreData>
        requires
            old(right).valid(),
            self.loc() == old(right).word().loc(),
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).latest() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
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
            let Ghost(write) = self.0.store(false, Ordering::Relaxed, Tracked(view), Tracked(&mut right.point));
            proof {
                assert(prior.latest() < write.timestamp);
                right.reset = Ghost(write.timestamp);
                right.reset_seen = Ghost(view@);
                right.initial_entered = Ghost(false);
                right.start = Ghost(start);
                right.entry = Ghost(None);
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
            old(view)@.contains(old(right).reset_seen()),
            old(view)@.contains(boundary.floor().seen),
            old(right).entry().is_none(),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).reset() == old(right).reset(),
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
            Tracked(cache): Tracked<&mut EntryCache> -> read: Ghost<LoadData>
        requires
            right.valid(),
            self.loc() == right.word().loc(),
            old(cache).matches(*right, *old(waiting)),
            *old(waiting),
            old(cache).renewed().is_none(),
            old(view)@.contains(right.reset_seen()),
        ensures
            final(cache).matches(*right, *final(waiting)),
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
        with Tracked(right): Tracked<&EntryRight>, Tracked(cache): Tracked<&mut EntryCache>
        requires right.valid(), !right.initial_entered(),
        ensures
            final(cache).matches(*right, *final(waiting)),
            *final(waiting),
            final(cache).renewed().is_none(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn wait_for_entry(waiting: &mut bool) {
        *waiting = true;
        proof! {
            *cache = EntryCache {
                marker: Some((right.point.loc(), right.reset@)),
                start: right.start@,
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
        with -> initial: (Tracked<HeadRight>, Tracked<ViewSeen>, Tracked<EntryCache>)
        ensures
            initial.0@.valid(),
            initial.0@.word().loc() == result.loc(),
            initial.0@.word().hist().is_singleton(initial.0@.tip(), (value, initial.1@@)),
            initial.0@.word().get_timestamp(initial.1@@) == Some(initial.0@.tip()),
            initial.0@.positions() == Map::empty().insert(initial.0@.tip(), value as int),
            initial.2@.entered(initial.0@, None),
            initial.2@.marker().is_none(),
            initial.2@.renewed().is_none(),
            initial.2@.start() == value as int,
            initial.2@.origin().stamp == initial.0@.tip(),
            initial.2@.origin().seen == initial.1@@,
    )]
    pub(in crate::queues) fn new(value: i64) -> Self {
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
            let tracked cache = EntryCache { marker: None, start: value as int, floor: Some(floor), renewed: None };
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
        proof_with! { |= (Tracked(right), _view, Tracked(cache)) }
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
    pub(in crate::queues) fn sp_load_latest(&self) -> i64 {
        let (value, _read) = verus_exec_expr! {
            self.0.load(Ordering::Relaxed, Tracked(view), Tracked(point))
        };
        proof! { assert(point.hist().contains_timestamp(_read@.timestamp)); }
        proof_with! { |= _read }
        value
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(latest): Ghost<nat>, Ghost(positions): Ghost<(int, int)>, Ghost(count): Ghost<usize>
            -> write: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(),
            sees_latest(*old(point), old(view)@, latest),
            represents(old(point).hist().value(latest), positions.0),
            0 < count,
            positions.0 + count as int * INCREMENT as int <= positions.1,
            represents(value, positions.0 + count as int * INCREMENT as int),
        ensures
            write@.order == Ordering::Release,
            latest < write@.timestamp,
            sees_latest(*final(point), final(view)@, write@.timestamp),
            store_release(*old(point), *final(point), old(view)@, final(view)@,
                value, write@.timestamp, write@.message_view),
            represents(final(point).hist().value(write@.timestamp),
                positions.0 + count as int * INCREMENT as int),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the tail write receipt with unit"
    )]
    pub(in crate::queues) fn sp_publish_tail(&self, value: i64) {
        proof_decl! { let ghost before = *point; let ghost seen = view@; }
        let _write = verus_exec_expr! {
            self.0.store(value, Ordering::Release, Tracked(view), Tracked(point))
        };
        proof! { published_latest(before, *point, seen, view@, value, latest, _write@); }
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
            update_success(*old(point), *final(point), old(view)@, final(view)@,
                previous, wrapping_add(previous, delta), Ordering::Release, exchange@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn fetch_add_release(&self, delta: i64) -> i64 {
        let (previous, _exchange) = verus_exec_expr! {
            self.0.fetch_add_wrapping(delta, Ordering::Release, Tracked(view), Tracked(point))
        };
        proof_with! { |= _exchange }
        previous
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>
        requires self.loc() == old(point).loc(), success == Ordering::AcqRel, failure == Ordering::Relaxed,
        ensures final(point).loc() == self.loc(),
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
        let (result, _) = verus_exec_expr! {
            self.0.compare_exchange(current, new, success, failure, Tracked(view), Tracked(point))
        };
        result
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
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(position): Ghost<int> -> publication: Ghost<(HeadFloor, StoreData)>
        requires
            self.loc() == old(right).word().loc(),
            old(right).valid(),
            old(right).positions()[old(right).tip()] <= position,
            represents(value, position),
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
    pub(in crate::queues) fn publish_head(&self, value: i64) {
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
                assert forall|stamp: nat| #[trigger] right.logical@.contains_key(stamp) implies
                    represents(right.point.hist().value(stamp), right.logical@[stamp]) by {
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
            Ghost(position): Ghost<int>, Tracked(entry): Tracked<&EntryRight>
            -> publication: (Tracked<BoundaryHead>, Ghost<StoreData>)
        requires
            self.loc() == old(right).word().loc(),
            old(right).valid(),
            old(right).positions()[old(right).tip()] <= position,
            represents(value, position),
            entry.valid(),
            position == entry.start(),
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).tip() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).word().loc() == self.loc(),
            final(right).positions() == old(right).positions().insert(publication.0@.floor().stamp, position),
            old(right).tip() < publication.0@.floor().stamp == final(right).tip(),
            publication.0@.activation() == entry.activation(),
            publication.0@.floor().matches(*final(right)),
            publication.0@.floor().position == position,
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
            proof_with! { Tracked(right), Tracked(view), Ghost(position) => Ghost(output) }
            self.publish_head(value)
        };
        proof_decl! { let tracked boundary = BoundaryHead::new(entry.activation(), output.0); let ghost write = output.1; }
        proof_with! { |= (Tracked(boundary), Ghost(write)) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&EntryCache>, Ghost(latest): Ghost<nat> -> write: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(),
            sees_latest(*old(point), old(view)@, latest),
            old(point).hist().get_value(latest) == Some(tail),
            cache.marker().is_some(),
            cache.floor().is_none(),
            cache.renewed().is_none(),
            represents(tail, cache.start()),
            0 < window,
        ensures
            represents(result, cache.start() + window),
            write@.order == Ordering::Relaxed,
            latest < write@.timestamp,
            sees_latest(*final(point), final(view)@, write@.timestamp),
            final(view)@.contains(old(view)@),
            store_relaxed(*old(point), *final(point), old(view)@, final(view)@,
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
            let ghost before = *point;
            let ghost seen = view@;
        }
        {
            proof_with! { Tracked(point), Tracked(view) => Ghost(write) }
            self.store_relaxed(granted)
        };
        proof! { published_latest(before, *point, seen, view@, granted, latest, write); }
        proof_with! { |= Ghost(write) }
        granted
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(head): Tracked<&HeadRight>, Tracked(epoch_right): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(entry): Tracked<Option<&EntryRight>>,
            Ghost(logical_tail): Ghost<int>, Ghost(latest): Ghost<nat> -> renewal: Ghost<CreditRenewal>
        requires
            self.loc() == head.word().loc(),
            epoch.loc() == old(epoch_right).loc(),
            sees_latest(*old(epoch_right), old(view)@, latest),
            old(epoch_right).hist().get_value(latest) == Some(tail),
            head.valid(),
            old(cache).entered(*head, entry),
            old(view)@.contains(old(cache).origin().seen),
            0 < window,
            represents(tail, logical_tail),
            logical_tail == old(cache).origin().position + window,
            head.positions()[head.tip()] <= logical_tail,
        ensures
            final(view)@.contains(old(view)@),
            final(epoch_right).loc() == epoch.loc(),
            final(cache).entered(*head, entry),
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
                &&& latest < renewal@.epoch_write.unwrap().timestamp
                &&& sees_latest(*final(epoch_right), final(view)@, renewal@.epoch_write.unwrap().timestamp)
                &&& final(cache).renewed() == Some(renewal@.floor)
                &&& final(view)@.contains(final(cache).origin().seen)
                &&& old(cache).origin().position < final(cache).origin().position <= head.positions()[head.tip()]
                &&& represents(result.unwrap(), final(cache).origin().position + window)
                &&& 0 < final(cache).origin().position + window - logical_tail <= window
                &&& store_relaxed(*old(epoch_right), *final(epoch_right), renewal@.floor.seen, final(view)@,
                    result.unwrap(), renewal@.epoch_write.unwrap().timestamp, renewal@.epoch_write.unwrap().message_view)
            } else {
                &&& renewal@.epoch_write.is_none()
                &&& final(view)@ == renewal@.floor.seen
                &&& *final(cache) == *old(cache)
                &&& *final(epoch_right) == *old(epoch_right)
                &&& sees_latest(*final(epoch_right), final(view)@, latest)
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
            let ghost before = *epoch_right;
            let ghost seen = view@;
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
                epoch_right.get_timestamp_monotonic(view@, seen);
                observation = read;
                _renewal = HeadFloor { head: self.loc(), stamp, position: head.logical@[stamp], seen: view@ };
            }
            value
        }};
        if let Some(granted) = sp_credit_epoch(value, tail, window) {
            proof_decl! { let ghost write; }
            {
                proof_with! { Tracked(epoch_right), Tracked(view) => Ghost(write) }
                epoch.store_relaxed(granted)
            };
            proof! {
                published_latest(before, *epoch_right, _renewal.seen, view@, granted, latest, write);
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
