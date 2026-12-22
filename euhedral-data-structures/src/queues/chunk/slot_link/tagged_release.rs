// verus: proven
//! The same-slot FULL Release after initializing a bounded tagged value.

use super::ByteTag;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::EMPTY;
use crate::queues::chunk::{FULL, TaggedSlot};
use crate::queues::core::Core;
use core::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::physical::{
    PublicationParts as TaggedParts, TaggedCell, records as tagged_records,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_payload::{PublishedValue, TaggedBoundedState};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{
    finish_release,
    live::{PhysicalWriter, WriterProgress, assemble, live_parts_valid},
    physical_parts_valid,
    rear::checked_rear_is_writable,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_spsc::RearReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_release};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues::chunk) ghost struct TaggedCommit<T> {
    pub message: FrontMessage<u8>,
    pub payload: TaggedParts<T>,
    pub before: AtomicPointsTo<u8>,
    pub after: AtomicPointsTo<u8>,
    pub empty: nat,
    pub seen_before: ThreadView,
    pub release: StoreData,
}

impl<T> TaggedCommit<T> {
    pub(in crate::queues::chunk) open spec fn appends(
        self, slot: &TaggedSlot<T>, value: T, start: ThreadView, after: ThreadView,
    ) -> bool {
        &&& self.before.loc() == slot.bounded_word()
        &&& self.after.loc() == slot.bounded_word()
        &&& self.before.hist().get_value(self.empty) == Some(EMPTY)
        &&& sees_latest(self.before, self.seen_before, self.empty)
        &&& self.empty < self.release.timestamp
        &&& self.release.order == Ordering::Release
        &&& self.message == (FrontMessage {
            word: FULL, stamp: self.release.timestamp, message: self.release.message_view,
        })
        &&& self.payload.1@ == (self.release, slot.bounded_word())
        &&& self.payload.0.value().is_init()
        &&& self.payload.0.value().value() == value
        &&& self.seen_before.contains(start)
        &&& self.seen_before.contains(self.payload.0.thread_view())
        &&& sees_latest(self.after, after, self.release.timestamp)
        &&& store_release(self.before, self.after, self.seen_before, after,
            FULL, self.release.timestamp, self.release.message_view)
    }
}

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

#[verus_verify]
impl ByteTag {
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
                Ghost<TaggedCommit<T>>)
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
                &&& 0 <= i < protocol.binding().slot_values().len()
                &&& *_slot == protocol.binding().slot_values()[i]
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
            completed.1@.appends(_slot, staged.value().value(), old(view)@, final(view)@),
            tagged_records(protocol.binding().slot_values(),
                (old(writer)@.end % protocol.shared_key().window.cells.len() as int) as usize,
                completed.1@.payload, completed.1@.after, completed.1@.message),
        opens_invariants [protocol.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn release_bounded_tag<T>(
        &self,
        _core: &Core<T, TaggedSlot<T>>,
        _slot: &TaggedSlot<T>,
    ) {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(_core);
            let tracked returned;
            let ghost written;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => live => {
                let ghost key = shared.constant();
                proof {
                    live_parts_valid(key, live);
                    physical_parts_valid(key, live.0);
                    _slot.bounded_word_is_tag();
                    live.1.0.agree(writer);
                }
                let tracked (parts, (mut authority, parked)) = live;
                let ghost progress = writer@;
                let ghost i = key.index(progress.end);
                let ghost before = view@;
                proof { checked_rear_is_writable(key, parts, rear, progress.floor, before); }
                let tracked (words, (mut cells, (publication, (consumer, vacant)))) = parts;
                let tracked (mut point, empty) = cells.tracked_remove(i);
                let ghost prior = point;
                let Ghost(release) = self.atomic.store(FULL, Ordering::Release, Tracked(view), Tracked(&mut point));
                proof {
                    let tracked seal = TaggedRelease { location: self.loc(), word: FULL, receipt: release };
                    let tracked published = PublishedValue::from_tag_release(_slot, point, staged, seal);
                    let ghost message = FrontMessage { stamp: release.timestamp, word: FULL, message: release.message_view };
                    let ghost slots = protocol.binding().slot_values();
                    let tracked right = published.pack_recorded(slots, i, point);
                    published_latest(prior, point, before, view@, FULL, empty@.0, release);
                    written = TaggedCommit {
                        message, payload: right, before: prior, after: point, empty: empty@.0,
                        seen_before: before, release,
                    };
                    assert(written.appends(_slot, staged.value().value(), old(view)@, view@));
                    let ghost prior_cells = cells.insert(i, (prior, empty));
                    cells.tracked_insert(i, (point, empty));
                    assert(cells.insert(i, (prior, empty)) =~= prior_cells);
                    let tracked (next, role) = finish_release(key,
                        (words, (cells, (publication, (consumer, vacant)))), rear, right,
                        prior, FULL, release, before, view@);
                    physical_parts_valid(key, next);
                    progress.tickets.tail_word().get_timestamp_monotonic(view@, progress.seen);
                    progress.tickets.epoch_word().get_timestamp_monotonic(view@, progress.seen);
                    authority.update(writer, WriterProgress {
                        end: progress.end + 1, reserved: false, seen: view@, ..progress
                    });
                    live = assemble(key, next, authority, parked);
                    returned = role;
                }
            });
        }};
        proof_with! { |= (Tracked(returned), Ghost(written)) }
        ()
    }
}
