// verus: proven
//! Native single-producer entry and credit accesses.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, PAtomicWeakI64};
use vstd::prelude::*;

use crate::queues::queue_utils::sp_credit_epoch;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_insert_history, store_relaxed, store_release, store_timestamp_in_view,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

#[cfg(verus_keep_ghost)]
use super::verus::{BoundaryHead, EntryCache, EntryRight, EntryWrite, HeadFloor, HeadRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{
    exact_wrapping_credit, refreshed_credit_is_safe, represents,
};

verus! {

broadcast use group_view_history;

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
            initial.0@.point.loc() == result.loc(),
            initial.0@.initial_entered@ == entered,
            initial.0@.start@ == start,
            initial.0@.reset_seen@ == initial.1@@,
            initial.0@.entry@.is_none(),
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
            Ghost(start): Ghost<int>
        requires
            old(right).valid(),
            self.loc() == old(right).point.loc(),
            old(right).point.get_timestamp(old(view)@).is_some(),
            old(right).latest() <= old(right).point.get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).point.loc() == self.loc(),
            old(right).latest() < final(right).reset@,
            !final(right).initial_entered@,
            final(right).start@ == start,
            final(right).entry@.is_none(),
            final(right).reset_seen@ == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn reset(&self) {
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
                assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                    implies stamp <= write.timestamp by {
                    if stamp != write.timestamp {
                        assert(prior.point.hist().contains_timestamp(stamp));
                    }
                }
            }
        }};
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(boundary): Tracked<BoundaryHead>
        requires
            old(right).valid(),
            self.loc() == old(right).point.loc(),
            self.loc() == boundary.activation().0,
            old(right).reset@ == boundary.activation().1,
            old(right).start@ == boundary.floor().position,
            old(view)@.contains(old(right).reset_seen@),
            old(view)@.contains(boundary.floor().seen),
            old(right).entry@.is_none(),
        ensures
            final(right).valid(),
            final(right).point.loc() == self.loc(),
            final(right).reset@ == old(right).reset@,
            final(right).reset_seen@ == old(right).reset_seen@,
            final(right).initial_entered@ == old(right).initial_entered@,
            final(right).start@ == old(right).start@,
            final(view)@.contains(old(view)@),
            if old(right).initial_entered@ {
                *final(right) == *old(right)
            } else {
                final(right).entry@.is_some() && final(right).entry@.unwrap().floor == boundary.floor()
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn publish(&self) {
        verus_exec_expr! {{
            let ghost prior = *right;
            proof { right.point.get_timestamp_monotonic(view@, right.reset_seen@); }
            let (entered, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(view), Tracked(&right.point));
            proof { assert(read.timestamp == right.reset@); }
            if !entered {
                let Ghost(write) = self.0.store(true, Ordering::Release, Tracked(view), Tracked(&mut right.point));
                proof {
                    assert(prior.reset@ < write.timestamp);
                    right.entry = Ghost(Some(EntryWrite { stamp: write.timestamp, floor: boundary.floor() }));
                    assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                        implies stamp <= write.timestamp by {
                        if stamp != write.timestamp {
                            assert(prior.point.hist().contains_timestamp(stamp));
                        }
                    }
                }
            }
        }};
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&EntryRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&mut EntryCache> -> read: Ghost<LoadData>
        requires
            right.valid(),
            self.loc() == right.point.loc(),
            old(cache).matches(*right, *old(waiting)),
            *old(waiting),
            old(cache).renewed.is_none(),
            old(view)@.contains(right.reset_seen@),
        ensures
            final(cache).matches(*right, *final(waiting)),
            final(cache).renewed.is_none(),
            final(view)@.contains(old(view)@),
            read@.order == Ordering::Acquire,
            load_acquire(right.point, old(view)@, final(view)@, !*final(waiting),
                read@.timestamp, read@.message_view),
            if *final(waiting) {
                read@.timestamp == right.reset@
            } else {
                &&& read@.timestamp == right.entry@.unwrap().stamp
                &&& final(view)@.contains(final(cache).floor.unwrap().seen)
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
}

#[verus_verify]
impl QueueWord {
    #[inline(always)]
    #[verus_spec(result =>
        with -> initial: (Tracked<HeadRight>, Tracked<ViewSeen>, Tracked<EntryCache>)
        ensures
            initial.0@.valid(),
            initial.0@.point.loc() == result.loc(),
            initial.2@.entered(initial.0@),
            initial.2@.marker.is_none(),
            initial.2@.renewed.is_none(),
            initial.2@.start == value as int,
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
            Ghost(position): Ghost<int> -> floor: Ghost<HeadFloor>
        requires
            self.loc() == old(right).point.loc(),
            old(right).valid(),
            old(right).logical@[old(right).tip@] <= position,
            represents(value, position),
            old(right).point.get_timestamp(old(view)@).is_some(),
            old(right).tip@ <= old(right).point.get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).point.loc() == self.loc(),
            final(right).logical@ == old(right).logical@.insert(floor@.stamp, position),
            old(right).tip@ < floor@.stamp == final(right).tip@,
            floor@.matches(*final(right)),
            floor@.position == position,
            floor@.seen == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the head receipt with unit"
    )]
    pub(in crate::queues) fn publish_head(&self, value: i64) {
        proof_decl! { let ghost floor; }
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
                floor = HeadFloor {
                    head: self.loc(), stamp: write.timestamp, position, seen: view@
                };
            }
        }};
        proof_with! { |= Ghost(floor) }
        ()
    }

    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut HeadRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(position): Ghost<int>, Ghost(activation): Ghost<(CellId, nat)>
            -> boundary: Tracked<BoundaryHead>
        requires
            self.loc() == old(right).point.loc(),
            old(right).valid(),
            old(right).logical@[old(right).tip@] <= position,
            represents(value, position),
            old(right).point.get_timestamp(old(view)@).is_some(),
            old(right).tip@ <= old(right).point.get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(right).point.loc() == self.loc(),
            final(right).logical@ == old(right).logical@.insert(boundary@.floor().stamp, position),
            old(right).tip@ < boundary@.floor().stamp == final(right).tip@,
            boundary@.activation() == activation,
            boundary@.floor().matches(*final(right)),
            boundary@.floor().position == position,
            boundary@.floor().seen == final(view)@,
            final(view)@.contains(old(view)@),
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
        proof_decl! { let ghost floor; }
        {
            proof_with! { Tracked(right), Tracked(view), Ghost(position) => Ghost(floor) }
            self.publish_head(value)
        };
        proof_decl! { let tracked boundary = BoundaryHead::new(activation, floor); }
        proof_with! { |= Tracked(boundary) }
        ()
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(point): Tracked<&mut AtomicPointsTo<i64>>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cache): Tracked<&EntryCache> -> write: Ghost<StoreData>
        requires
            self.loc() == old(point).loc(),
            cache.marker.is_some(),
            cache.floor.is_none(),
            cache.renewed.is_none(),
            represents(tail, cache.start),
            0 < window,
        ensures
            represents(result, cache.start + window),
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
        }
        {
            proof_with! { Tracked(point), Tracked(view) => Ghost(write) }
            self.store_relaxed(granted)
        };
        proof_with! { |= Ghost(write) }
        granted
    }

    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(head): Tracked<&HeadRight>, Tracked(epoch_right): Tracked<&mut AtomicPointsTo<i64>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(cache): Tracked<&mut EntryCache>,
            Ghost(logical_tail): Ghost<int> -> renewal: Ghost<Option<StoreData>>
        requires
            self.loc() == head.point.loc(),
            epoch.loc() == old(epoch_right).loc(),
            head.valid(),
            old(cache).entered(*head),
            old(view)@.contains(old(cache).origin().seen),
            0 < window,
            represents(tail, logical_tail),
            logical_tail == old(cache).origin().position + window,
            head.logical@[head.tip@] <= logical_tail,
        ensures
            final(view)@.contains(old(view)@),
            final(epoch_right).loc() == epoch.loc(),
            final(cache).entered(*head),
            final(cache).marker == old(cache).marker,
            final(cache).start == old(cache).start,
            final(cache).floor == old(cache).floor,
            if result.is_some() {
                &&& renewal@.is_some()
                &&& final(cache).renewed.is_some()
                &&& final(view)@.contains(final(cache).origin().seen)
                &&& old(cache).origin().position < final(cache).origin().position <= head.logical@[head.tip@]
                &&& represents(result.unwrap(), final(cache).origin().position + window)
                &&& 0 < final(cache).origin().position + window - logical_tail <= window
                &&& store_insert_history(*old(epoch_right), *final(epoch_right), result.unwrap(),
                    renewal@.unwrap().timestamp, renewal@.unwrap().message_view)
            } else {
                &&& renewal@.is_none()
                &&& *final(cache) == *old(cache)
                &&& *final(epoch_right) == *old(epoch_right)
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
        proof_decl! { let ghost _renewal; let ghost origin = cache.origin(); }
        let value = verus_exec_expr! {{
            proof { head.point.get_timestamp_monotonic(view@, origin.seen); }
            let (value, Ghost(read)) = self.0.load(Ordering::Acquire, Tracked(view), Tracked(&head.point));
            proof {
                let stamp = read.timestamp;
                assert(head.logical@.contains_key(stamp));
                assert(origin.position <= head.logical@[stamp] <= head.logical@[head.tip@]);
                refreshed_credit_is_safe(value, tail, window, head.logical@[stamp], logical_tail,
                    head.logical@[head.tip@]);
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
            proof! { cache.renewed = Some(_renewal); }
            proof_with! { |= Ghost(Some(write)) }
            Some(granted)
        } else {
            proof_with! { |= Ghost(None) }
            None
        }
    }
}

#[inline(always)]
#[verus_spec(
    with Tracked(right): Tracked<&EntryRight>, Tracked(cache): Tracked<&mut EntryCache>
    requires right.valid(), !right.initial_entered@,
    ensures
        final(cache).matches(*right, *final(waiting)),
        *final(waiting),
        final(cache).renewed.is_none(),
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
