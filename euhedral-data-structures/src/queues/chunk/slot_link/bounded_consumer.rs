// verus: proven
//! The bounded front's native Acquire, optional pointer reload, and EMPTY write.

use super::{ByteTag, PointerTag};
use crate::queues::chunk::EMPTY;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
use core::{ptr, sync::atomic::Ordering};
use euhedral_weak_memory::thread_view::Objective;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::TaggedSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::boxed_storage::TaggedVacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::match_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{
    claimed_front, finish_clear_live, live_parts_valid, receive_live,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    ClaimedHistory, FrontClaim, PhysicalInvariant, PhysicalReader, ReaderProgress,
    physical_parts_valid,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontRead, record_front_reacquire};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{spsc_borrow_bounded, spsc_bounded, spsc_into_bounded};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_relaxed, store_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl ByteTag {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the slot ownership and protocol type erase from the native Acquire"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, u8>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Option<R>>, Ghost<FrontRead<u8>>, Tracked<Option<ClaimedPublication<R, u8>>>)
        requires
            shared.is_bounded(),
            old(reader).id() == shared.constant().reader, old(reader)@.at_published_head(),
            !old(reader)@.republished, !old(reader)@.front_parked,
            !old(reader)@.parked, old(view)@.contains(old(reader)@.seen),
            shared.constant().index(old(reader)@.ticket) < shared.constant().window.cells.len(),
            self.loc() == shared.constant().window.cells[shared.constant().index(old(reader)@.ticket) as int],
        ensures
            out.1@.at(self.loc(), old(reader)@.ticket, shared.constant().index(old(reader)@.ticket),
                shared.constant().vacancy, old(view)@, final(view)@),
            out.1@.follows_vacancy_floor(old(reader)@.seen),
            out.1@.word == result, out.0@.is_none() == out.1@.publication.is_none(),
            out.0@.is_none() == out.2@.is_none(),
            out.2@ matches Some(claim) ==> {
                &&& Some(claim.registry()) == shared.constant().registry
                &&& claim.record().ticket == out.1@.ticket
                &&& claim.ready(out.1@.publication.unwrap().message)
                &&& claim.record().message == out.1@.publication.unwrap()
                &&& claim.record().cell == out.1@.point.loc()
                &&& claim.record().payload == out.0@.unwrap()
            },
            result == shared.constant().vacancy || (shared.constant().payload)(result),
            final(reader).id() == old(reader).id(),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == old(reader)@.seen, !final(reader)@.loaned(), !final(reader)@.parked,
            !final(reader)@.taken, !final(reader)@.front_parked, final(reader)@.republished == old(reader)@.republished,
            final(view)@.contains(old(view)@),
            out.0@.is_none() ==> final(reader)@ == old(reader)@,
            out.0@.is_some() ==> {
                &&& final(reader)@.ticket == old(reader)@.ticket + 1
                &&& final(reader)@.claim == Some(FrontClaim {
                    slot: self.loc(), stamp: out.1@.read.timestamp, history: (shared.constant().claim_history)(out.1@.point),
                })
                &&& (shared.constant().records)(out.1@.index, out.0@.unwrap(), out.1@.point, out.1@.publication.unwrap())
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn claim_bounded<R: Objective, E: Objective>(&self) -> u8 {
        proof_decl! { let tracked owned; let ghost receipt; let tracked claimed; }
        let result = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket);
                let ghost before = view@;
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    live.0.1.1.1.0.0.agree(reader);
                    assert(live.0.1.1.1.0.1@.is_none());
                    assert(live.0.1.0.contains_key(index));
                    assert(live.0.1.0[index].0.loc() == key.window.cells[index as int]);
                }
                let tracked (point, _) = live.0.1.0.tracked_borrow(index);
                let (raw, (_, Ghost(read))) = self.observe_link::<()>(Tracked(point), Tracked(view), Tracked(None));
                observed = raw;
                proof {
                    let tracked (next, transferred, Ghost(load), claim) =
                        receive_live(key, live, reader, before, view@, raw, read);
                    spsc = spsc_bounded(key, next);
                    owned = transferred;
                    receipt = load;
                    claimed = claim;
                }
            });
            observed
        }};
        proof_with! { |= (Tracked(owned), Ghost(receipt), Tracked(claimed)) }
        result
    }
}

#[verus_verify]
impl PointerTag {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the slot ownership and protocol type erase from the native Acquire"
    )]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, *mut u8>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(retained): Tracked<Option<&AtomicPointsTo<*mut u8>>>,
            Ghost(previous): Ghost<Option<FrontRead<*mut u8>>>
            -> out: (Tracked<Option<R>>, Ghost<FrontRead<*mut u8>>, Tracked<Option<ClaimedPublication<R, *mut u8>>>)
        requires
            shared.is_bounded(),
            old(reader).id() == shared.constant().reader, !old(reader)@.parked,
            old(view)@.contains(old(reader)@.seen),
            shared.constant().index(old(reader)@.published) < shared.constant().window.cells.len(),
            self.loc() == shared.constant().window.cells[shared.constant().index(old(reader)@.published) as int],
            previous.is_some() == retained.is_some(),
            if let Some(prior) = previous {
                &&& old(reader)@.loaned()
                &&& old(reader)@.claim == Some(FrontClaim {
                    slot: self.loc(), stamp: prior.read.timestamp, history: (shared.constant().claim_history)(prior.point),
                })
                &&& prior.at(self.loc(), old(reader)@.published, shared.constant().index(old(reader)@.published),
                    shared.constant().vacancy, prior.before, prior.after)
                &&& prior.publication.is_some() &&& prior.follows_vacancy_floor(old(reader)@.seen)
                &&& *retained.unwrap() == prior.point &&& old(view)@.contains(prior.after)
                &&& (shared.constant().payload)(prior.word)
            } else {
                old(reader)@.at_published_head() && !old(reader)@.republished && !old(reader)@.front_parked
            },
        ensures
            out.1@.at(self.loc(), old(reader)@.published, shared.constant().index(old(reader)@.published),
                shared.constant().vacancy, old(view)@, final(view)@),
            out.1@.follows_vacancy_floor(old(reader)@.seen),
            out.1@.word == result,
            previous.is_none() ==> out.0@.is_none() == out.1@.publication.is_none(),
            out.0@.is_none() == out.2@.is_none(),
            out.2@ matches Some(claim) ==> {
                &&& Some(claim.registry()) == shared.constant().registry
                &&& claim.record().ticket == out.1@.ticket
                &&& claim.ready(out.1@.publication.unwrap().message)
                &&& claim.record().message == out.1@.publication.unwrap()
                &&& claim.record().cell == out.1@.point.loc()
                &&& claim.record().payload == out.0@.unwrap()
            },
            result == shared.constant().vacancy || (shared.constant().payload)(result),
            final(reader).id() == old(reader).id(),
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == old(reader)@.seen, !final(reader)@.parked,
            final(reader)@.loaned() == old(reader)@.loaned(),
            !final(reader)@.taken, final(reader)@.front_parked == old(reader)@.front_parked, final(reader)@.republished == old(reader)@.republished,
            previous matches Some(prior) ==> {
                &&& out.0@.is_none()
                &&& out.1@.point == prior.point
                &&& out.1@.publication == prior.publication
                &&& out.1@.read.timestamp == prior.read.timestamp
                &&& out.1@.read.message_view == prior.read.message_view
            },
            final(view)@.contains(old(view)@),
            out.0@.is_none() ==> final(reader)@ == old(reader)@,
            out.0@.is_some() ==> {
                &&& final(reader)@.ticket == old(reader)@.ticket + 1
                &&& final(reader)@.claim == Some(FrontClaim {
                    slot: self.loc(), stamp: out.1@.read.timestamp, history: (shared.constant().claim_history)(out.1@.point),
                })
                &&& (shared.constant().records)(out.1@.index, out.0@.unwrap(), out.1@.point, out.1@.publication.unwrap())
            },
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn claim_bounded<R: Objective, E: Objective>(&self) -> *mut u8 {
        proof_decl! { let tracked owned; let ghost receipt; let tracked claimed; }
        let result = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.published);
                let ghost before = view@;
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    live.0.1.1.1.0.0.agree(reader);
                    if previous.is_none() {
                        assert(live.0.1.1.1.0.1@.is_none());
                        assert(live.0.1.0.contains_key(index));
                        assert(live.0.1.0[index].0.loc() == key.window.cells[index as int]);
                    }
                }
                let tracked point = if retained.is_some() {
                    retained.tracked_unwrap()
                } else {
                    &live.0.1.0.tracked_borrow(index).0
                };
                let (raw, Ghost(read)) = self.atomic.load(Ordering::Acquire, Tracked(view), Tracked(point));
                observed = raw;
                proof {
                    if let Some(prior) = previous {
                        receipt = record_front_reacquire(prior, key.vacancy, before, view@, raw, read);
                        owned = None;
                        claimed = None;
                        spsc = spsc_bounded(key, live);
                    } else {
                        let tracked (next, transferred, Ghost(load), claim) =
                            receive_live(key, live, reader, before, view@, raw, read);
                        spsc = spsc_bounded(key, next);
                        owned = transferred;
                        receipt = load;
                        claimed = claim;
                    }
                }
            });
            observed
        }};
        proof_with! { |= (Tracked(owned), Ghost(receipt), Tracked(claimed)) }
        result
    }
}

#[verus_verify]
impl PointerTag {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        reason = "the current claim certifies the exact original compact word"
    )]
    #[verus_spec(raw =>
        with Tracked(shared): Tracked<&PhysicalInvariant<R, E, *mut u8>>,
            Tracked(reader): Tracked<&PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(acquired): Ghost<FrontRead<*mut u8>>
            -> read: (Ghost<AtomicPointsTo<*mut u8>>, Ghost<LoadData>)
        requires
            shared.is_bounded(),
            reader.id() == shared.constant().reader,
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
            acquired.at(self.loc(), reader@.ticket - 1, shared.constant().index(reader@.ticket - 1),
                shared.constant().vacancy, acquired.before, acquired.after),
            acquired.publication.is_some(),
            !reader@.loaned(), reader@.claim == Some(FrontClaim {
                slot: self.loc(), stamp: acquired.read.timestamp, history: ClaimedHistory::Pointer(Ghost(acquired.point)),
            }),
            old(view)@.contains(acquired.after),
        ensures
            raw == acquired.word,
            read.0@ == acquired.point, read.1@.order == Ordering::Relaxed,
            read.1@.timestamp == acquired.read.timestamp,
            load_relaxed(read.0@, old(view)@, final(view)@, raw, read.1@.timestamp, read.1@.message_view),
            final(view)@.contains(old(view)@),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn reload_claimed<R: Objective, E: Objective>(&self) -> *mut u8 {
        proof_decl! { let ghost loaded; let ghost previous; }
        let result = verus_exec_expr! {{
            let observed;
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = spsc_borrow_bounded(&spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket - 1);
                let ghost before = view@;
                let ghost full;
                proof { full = claimed_front(key, live, reader); }
                let tracked (point, _) = live.0.1.0.tracked_borrow(index);
                proof {
                    assert(*point == acquired.point);
                    point.get_timestamp_monotonic(before, acquired.after);
                }
                let (raw, Ghost(read)) = self.atomic.load(Ordering::Relaxed, Tracked(view), Tracked(point));
                observed = raw;
                proof {
                    assert(read.timestamp == full.stamp);
                    assert(full.word == acquired.word);
                    previous = *point;
                    loaded = read;
                }
            });
            observed
        }};
        proof_with! { |= (Ghost(previous), Ghost(loaded)) }
        result
    }
}

#[verus_verify]
impl ByteTag {
    /// Writes EMPTY into the exact cell still owned by the consumer's front claim.
    ///
    /// # Safety
    ///
    /// The caller must exclusively own this fixed queue's consumer role, have
    /// moved the front payload out of this slot's storage or taken ownership of
    /// its compact pointer, and have ended every outstanding payload borrow.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the original EMPTY store retains erased reader and slot custody"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, TaggedVacancy<T>, u8>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(acquired): Ghost<FrontRead<u8>>,
            Tracked(vacancy): Tracked<TaggedVacancy<T>>, Ghost(slots): Ghost<Seq<TaggedSlot<T>>>
            -> clear: Ghost<(AtomicPointsTo<u8>, AtomicPointsTo<u8>, StoreData)>
        requires
            shared.is_bounded(),
            old(reader).id() == shared.constant().reader, !old(reader)@.parked,
            shared.constant().claim_history == (|point: AtomicPointsTo<u8>| ClaimedHistory::Tag(Ghost(point))),
            shared.constant().vacancy == EMPTY,
            acquired.at(self.loc(), old(reader)@.ticket - 1, shared.constant().index(old(reader)@.ticket - 1),
                shared.constant().vacancy, acquired.before, acquired.after),
            acquired.publication.is_some(),
            !old(reader)@.loaned(), old(reader)@.claim == Some(FrontClaim {
                slot: self.loc(), stamp: acquired.read.timestamp, history: ClaimedHistory::Tag(Ghost(acquired.point)),
            }),
            old(view)@.contains(acquired.after), old(view)@.contains(old(reader)@.seen),
            shared.constant().vacant == (|i: usize, value: TaggedVacancy<T>, seen: euhedral_weak_memory::thread_view::ThreadView|
                crate::queues::chunk::tagged_allocation::tagged_vacancy(slots, i, value, seen)),
            acquired.index < slots.len(), vacancy.value().id() == slots[acquired.index as int].value.id(),
            vacancy.value().is_uninit(), old(view)@.contains(vacancy.thread_view()),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { claim: None, seen: final(view)@, ..old(reader)@ }),
            final(view)@.contains(old(view)@),
            clear@.0 == acquired.point, clear@.1.loc() == self.loc(),
            clear@.2.order == Ordering::Relaxed, acquired.read.timestamp < clear@.2.timestamp,
            sees_latest(clear@.1, final(view)@, clear@.2.timestamp),
            store_relaxed(clear@.0, clear@.1, old(view)@, final(view)@,
                EMPTY, clear@.2.timestamp, clear@.2.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn clear_claimed<T, R: Objective>(&self) {
        proof_decl! { let ghost clear; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket - 1);
                let ghost before = view@;
                let ghost prior = live;
                let ghost full;
                proof {
                    full = claimed_front(key, &live, reader);
                }
                let tracked (parts, (writer, (parked, journal))) = live;
                let tracked (words, (mut cells, publications)) = parts;
                let tracked (mut point, empty) = cells.tracked_remove(index);
                let ghost previous = point;
                proof {
                    assert(point == acquired.point);
                    point.get_timestamp_monotonic(before, acquired.after);
                    assert(sees_latest(point, before, full.stamp));
                }
                let Ghost(write) = self.atomic.store(EMPTY, Ordering::Relaxed, Tracked(view), Tracked(&mut point));
                proof {
                    published_latest(previous, point, before, view@, EMPTY, full.stamp, write);
                    clear = (previous, point, write);
                    cells.tracked_insert(index, (point, empty));
                    assert(cells =~= prior.0.1.0.insert(index, (clear.1, empty)));
                    match_tagged_vacancy(slots, index, vacancy, view@);
                    spsc = spsc_bounded(key, finish_clear_live(key, prior, ((words, (cells, publications)), (writer, (parked, journal))),
                        reader, write, before, view@, vacancy));
                }
            });
        }};
        proof_with! { |= Ghost(clear) }
        ()
    }
}

#[verus_verify]
impl PointerTag {
    /// Writes EMPTY into the exact cell still owned by the consumer's front claim.
    ///
    /// # Safety
    ///
    /// The caller must exclusively own this fixed queue's consumer role, have
    /// moved the front payload out of this slot's storage or taken ownership of
    /// its compact pointer, and have ended every outstanding payload borrow.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "the original EMPTY store retains erased reader and slot custody"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&PhysicalInvariant<R, (), *mut u8>>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(acquired): Ghost<FrontRead<*mut u8>>
            -> clear: Ghost<(AtomicPointsTo<*mut u8>, AtomicPointsTo<*mut u8>, StoreData)>
        requires
            shared.is_bounded(),
            old(reader).id() == shared.constant().reader, !old(reader)@.parked,
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
            shared.constant().vacancy == ptr::null_mut::<u8>(),
            acquired.at(self.loc(), old(reader)@.ticket - 1, shared.constant().index(old(reader)@.ticket - 1),
                shared.constant().vacancy, acquired.before, acquired.after),
            acquired.publication.is_some(),
            !old(reader)@.loaned(), old(reader)@.claim == Some(FrontClaim {
                slot: self.loc(), stamp: acquired.read.timestamp, history: ClaimedHistory::Pointer(Ghost(acquired.point)),
            }),
            old(view)@.contains(acquired.after), old(view)@.contains(old(reader)@.seen),
            shared.constant().vacant == (|_: usize, _: (), _: euhedral_weak_memory::thread_view::ThreadView| true),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { claim: None, seen: final(view)@, ..old(reader)@ }),
            final(view)@.contains(old(view)@),
            clear@.0 == acquired.point, clear@.1.loc() == self.loc(),
            clear@.2.order == Ordering::Relaxed, acquired.read.timestamp < clear@.2.timestamp,
            sees_latest(clear@.1, final(view)@, clear@.2.timestamp),
            store_relaxed(clear@.0, clear@.1, old(view)@, final(view)@,
                ptr::null_mut::<u8>(), clear@.2.timestamp, clear@.2.message_view),
        opens_invariants [shared.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn clear_claimed<R: Objective>(&self) {
        let vacant_word = ptr::null_mut::<u8>();
        proof_decl! { let ghost clear; }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                let ghost index = key.index(reader@.ticket - 1);
                let ghost before = view@;
                let ghost prior = live;
                let ghost full;
                proof {
                    full = claimed_front(key, &live, reader);
                }
                let tracked (parts, (writer, (parked, journal))) = live;
                let tracked (words, (mut cells, publications)) = parts;
                let tracked (mut point, empty) = cells.tracked_remove(index);
                let ghost previous = point;
                proof {
                    assert(point == acquired.point);
                    point.get_timestamp_monotonic(before, acquired.after);
                    assert(sees_latest(point, before, full.stamp));
                }
                let Ghost(write) = self.atomic.store(vacant_word, Ordering::Relaxed, Tracked(view), Tracked(&mut point));
                proof {
                    published_latest(previous, point, before, view@, ptr::null_mut::<u8>(), full.stamp, write);
                    clear = (previous, point, write);
                    cells.tracked_insert(index, (point, empty));
                    assert(cells =~= prior.0.1.0.insert(index, (clear.1, empty)));
                    let tracked vacancy = ();
                    spsc = spsc_bounded(key, finish_clear_live(key, prior, ((words, (cells, publications)), (writer, (parked, journal))),
                        reader, write, before, view@, vacancy));
                }
            });
        }};
        proof_with! { |= Ghost(clear) }
        ()
    }
}
