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
use crate::queues::verus::bounded_physical::PhysicalInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::{
    ActiveClaim, EntrySeen, MarkerInvariant, MarkerOptInv, close_active_bound,
    close_bound_published, open_active_bound, open_bound_for_publish,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::consumer::growing_record_entry_bound;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    GrowingReaderToken, GrowingWriterMeta, GrowingWriterToken, SpscOptInv, growing_record_entry,
    spsc_growing, spsc_into_growing,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed,
    store_release,
};
use euhedral_weak_memory::thread_view::Objective;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;

verus! {
broadcast use {group_view_history, group_thread_view_axioms, ticket_fields, marker_fields, cache_fields};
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
                tickets.tail_word().get_timestamp_monotonic(view@, seen);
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
        dead_code,
        clippy::unused_unit,
        reason = "Verus returns the marker receipts with unit and unit proof clients call it"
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

    /// Publishes consumer entry on a growing MP chunk whose `EntryRight` was initialized entered.
    #[inline(always)]
    #[verus_spec(
        with Tracked(right): Tracked<&mut EntryRight>, Tracked(view): Tracked<&mut ViewSeen>
        requires
            old(right).valid(),
            old(right).initial_entered(),
            old(right).entry().is_none(),
            self.loc() == old(right).word().loc(),
            old(view)@.contains(old(right).reset_seen()),
        ensures
            *final(right) == *old(right),
            final(view)@.contains(old(view)@),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "called by growing MP chunk advancement"
    )]
    pub(in crate::queues) fn publish_mp(&self) {
        verus_exec_expr! {{
            proof { right.point.get_timestamp_monotonic(view@, right.reset_seen@); }
            let (entered, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(view), Tracked(&right.point));
            proof {
                assert(read.timestamp == right.reset@);
                assert(entered);
            }
            if !entered {
                let _ = self.0.store(true, Ordering::Release, Tracked(view), Tracked(&mut right.point));
                proof { assert(false); }
            }
        }};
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
        dead_code,
        clippy::unused_unit,
        reason = "Verus returns the marker read receipt with unit and tests observe directly"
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

    /// Observes a growing chunk's shared entry marker and records entry in the SPSC protocol.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "SPSC-only entry marker release used by sc_advance_chunk_spsc"
    )]
    #[verus_spec(
        with Tracked(marker): Tracked<&MarkerInvariant>, Tracked(active): Tracked<&ActiveClaim>,
            Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>,
            Tracked(wmeta): Tracked<&mut GrowingWriterToken<R, E, V>>,
            Tracked(cache): Tracked<&mut EntryCache>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            !shared.is_bounded(),
            marker.namespace() != shared.namespace(),
            active.of(*marker),
            marker.constant().bound.is_some(),
            self.loc() == marker.constant().activation.0,
            marker.constant().head == shared.growing_key().head,
            marker.constant().bound_loc() == Some(old(wmeta)@.entry_bound),
            marker.constant().bound_start() == 2 * old(wmeta)@.life_key.first,
            !marker.constant().bound_initial_entered(),
            old(writer).id() == shared.growing_key().writer,
            old(wmeta).id() == shared.growing_key().writer_meta,
            !old(writer)@.reserved, !old(wmeta)@.entered, !old(wmeta)@.growing,
            *old(waiting),
            old(cache).current_for(old(writer)@.tickets),
            old(cache).owner() == marker.constant().head,
            old(cache).marker() == Some(marker.constant().activation),
            old(cache).start() == marker.constant().bound_start(),
            old(cache).floor().is_none(),
            old(cache).renewed().is_none(),
            old(view)@.contains(old(writer)@.seen),
            old(view)@.contains(marker.constant().bound_reset_seen()),
        ensures
            final(writer).id() == old(writer).id(),
            final(wmeta).id() == old(wmeta).id(),
            final(view)@.contains(old(view)@),
            final(cache).owner() == old(cache).owner(),
            final(cache).marker() == old(cache).marker(),
            final(cache).start() == old(cache).start(),
            final(cache).renewed().is_none(),
            final(cache).current_for(final(writer)@.tickets),
            final(wmeta)@.entered == !*final(waiting),
            final(cache).floor().is_some() == !*final(waiting),
            if *final(waiting) {
                &&& final(writer)@ == old(writer)@
                &&& final(wmeta)@ == old(wmeta)@
                &&& *final(cache) == *old(cache)
            } else {
                &&& final(cache).floor() == Some(final(writer)@.floor)
                &&& final(cache).origin() == final(writer)@.floor
                &&& final(writer)@ == (WriterProgress {
                    floor: final(writer)@.floor, seen: final(view)@, ..old(writer)@
                })
                &&& final(wmeta)@ == (GrowingWriterMeta { entered: true, ..old(wmeta)@ })
                &&& final(writer)@.floor.position == 2 * old(wmeta)@.life_key.first
                &&& final(view)@.contains(final(writer)@.floor.seen)
            },
        opens_invariants [marker.namespace(), shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn observe_in_spsc<R: Objective, E: Objective, V>(
        &self,
        waiting: &mut bool,
    ) {
        let entered;
        verus_exec_expr! {{
            open_atomic_invariant!(marker.objective().inner() => mstate => {
                let ghost before = view@;
                let tracked (right, claim_auth, seen_auth, bound_var) =
                    open_active_bound(marker, mstate, active);
                proof { right.point.get_timestamp_monotonic(before, right.reset_seen@); }
                let (loaded, _read) = self.0.load(Ordering::Acquire, Tracked(view), Tracked(&right.point));
                entered = loaded;
                proof {
                    if loaded {
                        assert(_read@.timestamp != right.reset@);
                        assert(_read@.timestamp == right.latest());
                        let ghost floor = right.entry@.unwrap().floor;
                        assert(bound_var@ == Some(floor));
                        ThreadView::contains_trans(view@, before, writer@.seen);
                        let tracked credit = create_open_invariant_credit();
                        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
                            let tracked parts = spsc_into_growing(spsc, shared.spsc_key());
                            let tracked next = growing_record_entry(
                                shared.growing_key(), parts, writer, wmeta, &bound_var, floor, view@,
                            );
                            spsc = spsc_growing(shared.growing_key(), next);
                        });
                        cache.floor = Some(floor);
                    } else {
                        assert(_read@.timestamp == right.reset@);
                    }
                    mstate = close_active_bound(marker.constant(), right, claim_auth, seen_auth, bound_var);
                }
            });
        }};
        *waiting = !entered;
    }

    /// Publishes consumer entry on a growing chunk's shared entry marker and records the entry
    /// floor in `GrowingSpscParts` atomically with the `Release` store.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "SPSC-only entry marker release used by sc_advance_chunk_spsc"
    )]
    #[verus_spec(
        with Tracked(marker): Tracked<&MarkerInvariant>,
            Tracked(entry_seen): Tracked<&mut EntrySeen>,
            Tracked(shared): Tracked<&PhysicalInvariant<R, E, V>>,
            Tracked(rmeta): Tracked<&GrowingReaderToken<R, E, V>>,
            Tracked(boundary): Tracked<BoundaryHead>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            !shared.is_bounded(),
            marker.namespace() != shared.namespace(),
            old(entry_seen).of(*marker),
            !old(entry_seen).published(),
            marker.constant().bound.is_some(),
            self.loc() == marker.constant().activation.0,
            marker.constant().activation == boundary.activation(),
            marker.constant().head == shared.growing_key().head,
            marker.constant().bound_loc() == Some(rmeta@.entry_bound),
            marker.constant().bound_start() == 2 * rmeta@.life_key.first,
            rmeta.id() == shared.growing_key().reader_meta,
            boundary.floor() == rmeta@.last_head,
            boundary.floor().head == marker.constant().head,
            boundary.floor().position == 2 * rmeta@.life_key.first,
            old(view)@.contains(old(entry_seen)@),
            old(view)@.contains(marker.constant().bound_reset_seen()),
            old(view)@.contains(boundary.floor().seen),
        ensures
            final(entry_seen).of(*marker),
            final(entry_seen)@ == final(view)@,
            final(entry_seen).published() == !marker.constant().bound_initial_entered(),
            final(view)@.contains(old(view)@),
        opens_invariants [marker.namespace(), shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn publish_in_spsc<R: Objective, E: Objective, V>(&self) {
        let entered;
        verus_exec_expr! {{
            open_atomic_invariant!(marker.objective().inner() => mstate => {
                let ghost before = view@;
                let tracked (right, claim_auth, seen_auth, bound_var) =
                    open_bound_for_publish(marker, mstate, entry_seen);
                proof { right.point.get_timestamp_monotonic(before, right.reset_seen@); }
                let (loaded, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(view), Tracked(&right.point));
                entered = loaded;
                proof {
                    assert(read.timestamp == right.reset@);
                    assert(loaded == right.initial_entered());
                    ThreadView::contains_trans(view@, before, right.reset_seen@);
                    right.point.get_timestamp_monotonic(view@, before);
                    mstate = close_bound_published(
                        marker, right, claim_auth, seen_auth, entry_seen, bound_var, view@,
                    );
                }
            });
        }};
        if !entered {
            verus_exec_expr! {{
                open_atomic_invariant!(marker.objective().inner() => mstate => {
                    let ghost before_store = view@;
                    let tracked (mut right, claim_auth, seen_auth, mut bound_var) =
                        open_bound_for_publish(marker, mstate, entry_seen);
                    let ghost prior = right;
                    proof {
                        ThreadView::contains_trans(before_store, old(view)@, right.reset_seen@);
                        right.point.get_timestamp_monotonic(before_store, right.reset_seen@);
                    }
                    let Ghost(write) = self.0.store(true, Ordering::Release, Tracked(view), Tracked(&mut right.point));
                    proof {
                        assert(prior.reset@ < write.timestamp);
                        right.entry = Ghost(Some(EntryWrite { stamp: write.timestamp, floor: boundary.floor() }));
                        assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                            implies stamp <= write.timestamp by {
                            if stamp != write.timestamp {
                                assert(prior.point.hist().contains_timestamp(stamp));
                            }
                        };
                        ThreadView::contains_trans(view@, before_store, right.reset_seen@);
                        let tracked credit = create_open_invariant_credit();
                        open_atomic_invariant_in_proof!(credit => shared.objective().inner() => spsc => {
                            let tracked parts = spsc_into_growing(spsc, shared.spsc_key());
                            let tracked next = growing_record_entry_bound(
                                shared.growing_key(), parts, rmeta, &mut bound_var, boundary.floor(),
                            );
                            spsc = spsc_growing(shared.growing_key(), next);
                        });
                        mstate = close_bound_published(
                            marker, right, claim_auth, seen_auth, entry_seen, bound_var, view@,
                        );
                    }
                });
            }};
        }
    }

    /// Publishes consumer entry on a growing chunk for either SPSC (updating the bound marker
    /// invariant and SPSC entry floor) or MP (where `EntryRight` is initialized entered).
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the marker and protocol invariants vanish from native code"
    )]
    #[verus_spec(
        with Tracked(marker_inv): Tracked<&MarkerOptInv>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<R, E, V>>,
            Tracked(spsc_marker): Tracked<Option<&MarkerInvariant>>,
            Tracked(entry_seen): Tracked<&mut Option<EntrySeen>>,
            Tracked(rmeta): Tracked<Option<&GrowingReaderToken<R, E, V>>>,
            Tracked(boundary): Tracked<Option<BoundaryHead>>,
            Tracked(mp_right): Tracked<Option<&EntryRight>>,
            Tracked(view): Tracked<&mut ViewSeen>
        requires
            marker_inv.namespace() != spsc_inv.namespace(),
            spsc_marker.is_some() != mp_right.is_some(),
            spsc_marker.is_some() ==> {
                let m = spsc_marker.unwrap();
                let rm = rmeta.unwrap();
                let bh = boundary.unwrap();
                &&& *old(entry_seen) matches Some(es)
                &&& rmeta.is_some()
                &&& boundary.is_some()
                &&& marker_inv.constant() == Some(m.constant())
                &&& spsc_inv.constant() matches Some(skey) && !skey.is_bounded() && {
                    let gkey = skey->Growing_0;
                    let es = old(entry_seen).unwrap();
                    &&& es.of(*m)
                    &&& !es.published()
                    &&& m.constant().bound.is_some()
                    &&& self.loc() == m.constant().activation.0
                    &&& m.constant().activation == bh.activation()
                    &&& m.constant().head == gkey.head
                    &&& m.constant().bound_loc() == Some(rm@.entry_bound)
                    &&& m.constant().bound_start() == 2 * rm@.life_key.first
                    &&& rm.id() == gkey.reader_meta
                    &&& bh.floor() == rm@.last_head
                    &&& bh.floor().head == m.constant().head
                    &&& bh.floor().position == 2 * rm@.life_key.first
                    &&& old(view)@.contains(es@)
                    &&& old(view)@.contains(m.constant().bound_reset_seen())
                    &&& old(view)@.contains(bh.floor().seen)
                }
            },
            mp_right.is_some() ==> {
                let right = mp_right.unwrap();
                &&& marker_inv.constant().is_none()
                &&& spsc_inv.constant().is_none()
                &&& right.valid()
                &&& right.initial_entered()
                &&& right.entry().is_none()
                &&& self.loc() == right.word().loc()
                &&& old(view)@.contains(right.reset_seen())
            },
        ensures
            final(view)@.contains(old(view)@),
            spsc_marker.is_some() ==> {
                let m = spsc_marker.unwrap();
                &&& *final(entry_seen) matches Some(es)
                &&& es.of(*m)
                &&& es@ == final(view)@
                &&& es.published() == !m.constant().bound_initial_entered()
            },
            mp_right.is_some() ==> *final(entry_seen) == *old(entry_seen),
        opens_invariants [marker_inv.namespace(), spsc_inv.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn publish_unified<R: Objective, E: Objective, V>(&self) {
        let entered;
        verus_exec_expr! {{
            open_atomic_invariant!(marker_inv.inner() => mstate => {
                let ghost before = view@;
                let tracked mut spsc_open = None;
                proof {
                    if let Some(m) = spsc_marker {
                        let tracked ms = mstate;
                        mstate = None;
                        let tracked es_ref = entry_seen.tracked_borrow();
                        let tracked (right, claim_auth, seen_auth, bound_var) =
                            open_bound_for_publish(m, ms, es_ref);
                        right.point.get_timestamp_monotonic(before, right.reset_seen@);
                        spsc_open = Some((right, claim_auth, seen_auth, bound_var));
                    } else {
                        let tracked mr = mp_right.tracked_borrow();
                        mr.point.get_timestamp_monotonic(before, mr.reset_seen@);
                    }
                }
                let tracked pt_ref = if spsc_open.is_some() {
                    &spsc_open.tracked_borrow().0.point
                } else {
                    &mp_right.tracked_borrow().point
                };
                let (loaded, Ghost(read)) = self.0.load(Ordering::Relaxed, Tracked(view), Tracked(pt_ref));
                entered = loaded;
                proof {
                    if let Some(m) = spsc_marker {
                        let tracked (right, claim_auth, seen_auth, bound_var) = spsc_open.tracked_unwrap();
                        let tracked es = entry_seen.tracked_borrow_mut();
                        assert(read.timestamp == right.reset@);
                        assert(loaded == right.initial_entered());
                        ThreadView::contains_trans(view@, before, right.reset_seen@);
                        right.point.get_timestamp_monotonic(view@, before);
                        mstate = close_bound_published(
                            m, right, claim_auth, seen_auth, es, bound_var, view@,
                        );
                    } else {
                        let tracked mr = mp_right.tracked_borrow();
                        assert(read.timestamp == mr.reset@);
                        assert(loaded);
                    }
                }
            });
        }};
        if !entered {
            verus_exec_expr! {{
                open_atomic_invariant!(marker_inv.inner() => mstate => {
                    let ghost before_store = view@;
                    proof { assert(spsc_marker.is_some()); }
                    let tracked m = spsc_marker.tracked_unwrap();
                    let tracked es = entry_seen.tracked_borrow_mut();
                    let tracked rm = rmeta.tracked_unwrap();
                    let tracked bh = boundary.tracked_unwrap();
                    let tracked (mut right, claim_auth, seen_auth, mut bound_var) =
                        open_bound_for_publish(m, mstate, es);
                    let ghost prior = right;
                    proof {
                        ThreadView::contains_trans(before_store, old(view)@, right.reset_seen@);
                        right.point.get_timestamp_monotonic(before_store, right.reset_seen@);
                    }
                    let Ghost(write) = self.0.store(true, Ordering::Release, Tracked(view), Tracked(&mut right.point));
                    proof {
                        assert(prior.reset@ < write.timestamp);
                        right.entry = Ghost(Some(EntryWrite { stamp: write.timestamp, floor: bh.floor() }));
                        assert forall|stamp: nat| #[trigger] right.point.hist().contains_timestamp(stamp)
                            implies stamp <= write.timestamp by {
                            if stamp != write.timestamp {
                                assert(prior.point.hist().contains_timestamp(stamp));
                            }
                        };
                        ThreadView::contains_trans(view@, before_store, right.reset_seen@);
                        let tracked credit = create_open_invariant_credit();
                        open_atomic_invariant_in_proof!(credit => spsc_inv.inner() => spsc => {
                            let ghost skey = spsc_inv.constant().unwrap();
                            let ghost gkey = skey->Growing_0;
                            let tracked parts = spsc_into_growing(spsc, skey);
                            let tracked next = growing_record_entry_bound(
                                gkey, parts, rm, &mut bound_var, bh.floor(),
                            );
                            spsc = spsc_growing(gkey, next);
                        });
                        mstate = close_bound_published(
                            m, right, claim_auth, seen_auth, es, bound_var, view@,
                        );
                    }
                });
            }};
        }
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
