// verus: proven
//! The same-slot FULL Release after initializing a bounded tagged value.

use super::ByteTag;
use crate::queues::chunk::{FULL, TaggedSlot};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::publications::record_released;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{
    EnqueuedPublication, Publication, registry_empties,
};
use core::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::physical::{
    PublicationParts, TaggedCell, records as tagged_records,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::{PublishedValue, TaggedBoundedState};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    all_cells, finish_release, frame_replace,
    live::{PhysicalWriter, WriterProgress, assemble, live_parts_valid},
    physical_parts_valid,
    rear::checked_rear_is_writable,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::RearReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::published_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, store_release};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;

#[cfg(verus_keep_ghost)]
mod receipt;
#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) use receipt::TaggedCommit;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[allow(dead_code, reason = "the exact tagged Release receipt erases from native Rust")]
pub(in crate::queues::chunk) tracked struct TaggedRelease {
    ghost location: CellId,
    ghost word: u8,
    ghost receipt: StoreData,
}

impl TaggedRelease {
    pub(in crate::queues::chunk) closed spec fn word(self) -> u8 { self.word }

    pub(in crate::queues::chunk) closed spec fn receipt(self) -> StoreData { self.receipt }

    pub(in crate::queues::chunk) closed spec fn records(self, point: AtomicPointsTo<u8>) -> bool {
        &&& point.loc() == self.location
        &&& self.receipt.order == Ordering::Release
        &&& point.hist().get(self.receipt.timestamp) == Some((self.word, self.receipt.message_view))
    }

    pub(in crate::queues::chunk) proof fn recorded_message(tracked &self, point: AtomicPointsTo<u8>)
        requires self.records(point),
        ensures
            self.receipt().order == Ordering::Release,
            point.hist().get(self.receipt().timestamp) == Some((self.word(), self.receipt().message_view)),
    {}
}

} // verus!

verus! {

impl ByteTag {
    #[verifier::atomic]
    #[inline(always)]
    pub(in crate::queues::chunk) fn publish_tag(
        &self, Tracked(point): Tracked<&mut AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (written: Tracked<TaggedRelease>)
        requires self.loc() == old(point).loc(),
        ensures written@.records(*final(point)), written@.word() == FULL,
            store_release(*old(point), *final(point), old(view)@, final(view)@, FULL,
                written@.receipt().timestamp, written@.receipt().message_view),
        opens_invariants none
        no_unwind
    {
        let Ghost(receipt) = self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(point));
        Tracked(TaggedRelease { location: self.loc(), word: FULL, receipt })
    }
}

}

#[verus_verify]
impl ByteTag {
    /// Publishes the tag of the producer's initialized rear slot.
    ///
    /// # Safety
    ///
    /// `self` must be the EMPTY tag of `_slot` in `_core`'s original bounded
    /// allocation. The producer must own the rear reservation and have fully
    /// initialized that slot's value cell for transfer to the consumer.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the shared proof commits one staged tagged publication"
    )]
    #[verus_spec(
        with Tracked(protocol): Tracked<&TaggedBoundedState<T>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(rear): Tracked<RearReservation>, Tracked(staged): Tracked<TaggedCell<T>>
            -> completed: (Tracked<crate::queues::role_access::RoleRight>,
                Ghost<TaggedCommit<T>>, Tracked<EnqueuedPublication<PublicationParts<T>, u8>>)
        requires
            protocol.matches_core(_core),
            old(writer).id() == protocol.writer_id(), old(writer)@.reserved,
            old(view)@.contains(old(writer)@.seen), old(view)@.contains(protocol.initial_view()),
            rear.matches(protocol.shared_key().window, old(writer)@.end),
            2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
            old(view)@.contains(staged.thread_view()), staged.value().is_init(),
            ({
                let key = protocol.shared_key().window;
                let i = old(writer)@.end % key.cells.len() as int;
                &&& 0 <= i < protocol.slot_values().len()
                &&& *_slot == protocol.slot_values()[i]
                &&& self.loc() == _slot.bounded_word()
                &&& staged.value().id() == _slot.value.id()
            }),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                end: old(writer)@.end + 1, reserved: false, seen: final(view)@, ..old(writer)@
            }),
            final(view)@.contains(old(view)@),
            completed.0@ == rear.role(),
            Some(completed.2@.registry()) == protocol.shared_key().registry,
            completed.2@.record() == (Publication {
                ticket: old(writer)@.end, cell: self.loc(), message: completed.1@.message,
                payload: completed.1@.payload,
            }),
            completed.1@.appends(_slot, staged.value().value(), old(view)@, final(view)@),
            tagged_records(protocol.slot_values(),
                (old(writer)@.end % protocol.shared_key().window.cells.len() as int) as usize,
                completed.1@.payload, completed.1@.after, completed.1@.message),
        opens_invariants [protocol.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn release_bounded_tag<T>(
        &self,
        _core: &Core<T, TaggedSlot<T>>,
        _slot: &TaggedSlot<T>,
    ) {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(_core);
            let tracked returned;
            let ghost written;
            let tracked enqueued;
            let tracked registry = protocol.publication_instance();
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    _slot.bounded_word_is_tag();
                    live.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, (parked, journal))) = live;
                let ghost progress = writer@;
                let ghost i = key.index(progress.end);
                let ghost before = view@;
                proof { checked_rear_is_writable(key, parts, rear, progress.floor, before); }
                let ghost reserved_cells = parts.1.0;
                let tracked (words, (mut cells, (publication, ((consumer, Ghost(loan)), vacant)))) = parts;
                let tracked (mut point, empty) = cells.tracked_remove(i);
                let ghost prior = point;
                let Ghost(release) = self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(&mut point));
                proof {
                    let tracked seal = TaggedRelease { location: self.loc(), word: FULL, receipt: release };
                    let tracked published = PublishedValue::from_tag_release(_slot, point, staged, seal);
                    let ghost message = FrontMessage { stamp: release.timestamp, word: FULL, message: release.message_view };
                    let ghost slots = protocol.slot_values();
                    let tracked right = published.pack_recorded(slots, i, point);
                    published_latest(prior, point, before, view@, FULL, empty@.0, release);
                    written = TaggedCommit {
                        message, payload: right, before: prior, after: point, empty: empty@.0,
                        seen_before: before, release,
                    };
                    assert(written.appends(_slot, staged.value().value(), old(view)@, view@));
                    let ghost prior_cells = cells.insert(i, (prior, empty));
                    assert(loan matches Some((front, _)) ==> front != i);
                    frame_replace(cells, loan, i, (prior, empty), (point, empty));
                    assert(prior_cells =~= reserved_cells);
                    cells.tracked_insert(i, (point, empty));
                    assert(cells.insert(i, (prior, empty)) =~= prior_cells);
                    assert(all_cells(cells, loan).insert(i, (prior, empty)) == all_cells(reserved_cells, loan));
                    let tracked parts = (words, (cells, (publication, ((consumer, Ghost(loan)), vacant))));
                    let ghost prior_parts = parts;
                    let tracked (next, role) = finish_release(key, parts, rear, right,
                        prior, FULL, release, before, view@);
                    let ghost record = Publication {
                        ticket: progress.end, cell: self.loc(), message, payload: written.payload,
                    };
                    assert forall |v: ThreadView| #[trigger] registry_empties(journal.0).contains((progress.end, v)) implies
                        !v.contains(message.message) by {
                        let old_cell = all_cells(reserved_cells, loan)[i];
                        assert(old_cell == (prior, empty));
                        assert(prior.get_timestamp(v) matches Some(s) && s <= empty@.0);
                        point.get_timestamp_loc(prior, v);
                        assert(empty@.0 < release.timestamp);
                        if v.contains(message.message) {
                            point.get_timestamp_monotonic(v, message.message);
                            assert(release.timestamp <= prior.get_timestamp(v).unwrap());
                            assert(false);
                        }
                    };
                    let tracked (journal, receipt) = record_released(key, prior_parts, next,
                        journal, registry, key.registry.unwrap(), record);
                    enqueued = receipt;
                    physical_parts_valid(key, next);
                    progress.tickets.tail_word().get_timestamp_monotonic(view@, progress.seen);
                    progress.tickets.epoch_word().get_timestamp_monotonic(view@, progress.seen);
                    authority.update(writer, WriterProgress {
                        end: progress.end + 1, reserved: false, seen: view@, ..progress
                    });
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(
                        key, assemble(key, next, authority, parked, journal),
                    );
                    returned = role;
                }
            });
        }};
        proof_with! { |= (Tracked(returned), Ghost(written), Tracked(enqueued)) }
        ()
    }
}
