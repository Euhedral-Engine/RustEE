// verus: proven
//! Native chunk entry reset, publication, and observation.

use std::sync::atomic::Ordering;
use vstd::prelude::*;

use super::ChunkEntry;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;

#[cfg(verus_keep_ghost)]
use super::super::verus::{
    BoundaryHead, EntryCache, EntryPublication, EntryRight, EntryWrite, ProducerPositions,
    ProducerTickets, cache_fields, marker_fields, ticket_fields,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {
broadcast use {group_view_history, ticket_fields, marker_fields, cache_fields};
}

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
            old(right).owner().is_none() || old(right).owner() == Some(old(tickets).positions().head),
            self.loc() == old(right).word().loc(),
            self.loc() != old(tickets).active().0,
            old(right).word().get_timestamp(old(view)@).is_some(),
            old(right).latest() <= old(right).word().get_timestamp(old(view)@).unwrap(),
        ensures
            final(right).valid(),
            final(tickets).staged(*old(tickets), final(right).activation()),
            final(tickets).visible(final(view)@),
            final(right).owner() == Some(old(tickets).positions().head),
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
                right.owner = Ghost(Some(tickets.positions.head));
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
