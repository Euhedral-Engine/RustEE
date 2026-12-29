// verus: proven
//! A tagged rear stays EMPTY while the producer initializes its original value cell.

use super::TaggedSlot;
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{EnqueuedPublication, Publication};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::physical::{PublicationParts, TaggedBoundedState, records};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::slot_link::TaggedCommit;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress, park_reader};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::parked::ParkedReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::rear::lend_rear_vacancy;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T> TaggedSlot<T> {
    /// Publishes the reserved rear item.
    ///
    /// # Safety
    ///
    /// The caller must own the producer role and the vacant rear slot of this
    /// fixed allocation. `self` must be that slot, with an uninitialized value
    /// cell that stays exclusively owned until the FULL Release.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the shared tagged slot proof tracks the original value cell and its publication"
    )]
    #[verus_spec(
        with Tracked(protocol): Tracked<&TaggedBoundedState<T>>,
            Tracked(writer): Tracked<&mut PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(role): Tracked<RoleRight>
            -> finished: (Tracked<RoleRight>, Ghost<TaggedCommit<T>>, Tracked<EnqueuedPublication<PublicationParts<T>, u8>>)
        requires
            protocol.matches_core(core), old(writer).id() == protocol.writer_id(), !old(writer)@.reserved,
            role.matches(&core.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(old(writer)@.seen), old(view)@.contains(protocol.initial_view()),
            2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
            ({
                let key = protocol.shared_key().window;
                let i = old(writer)@.end % key.cells.len() as int;
                &&& 0 <= i < protocol.slot_values().len()
                &&& *self == protocol.slot_values()[i]
            }),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                end: old(writer)@.end + 1, reserved: false, seen: final(view)@, ..old(writer)@
            }),
            final(view)@.contains(old(view)@),
            finished.0@ == role,
            Some(finished.2@.registry()) == protocol.shared_key().registry,
            finished.2@.record() == (Publication {
                ticket: old(writer)@.end, cell: self.bounded_word(), message: finished.1@.message,
                payload: finished.1@.payload,
            }),
            finished.1@.appends(self, value, old(view)@, final(view)@),
            records(protocol.slot_values(),
                (old(writer)@.end % protocol.shared_key().window.cells.len() as int) as usize,
                finished.1@.payload, finished.1@.after, finished.1@.message),
        opens_invariants [protocol.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn publish_bounded_payload(
        &self,
        core: &Core<T, Self>,
        value: T,
    ) {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(core);
            let tracked rear;
            let tracked vacancy;
            let ghost required;
            let ghost i = shared.constant().index(writer@.end);
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                proof {
                    let tracked live = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                    let tracked (reserved, right, empty, Ghost(floor)) =
                        lend_rear_vacancy(core, shared.constant(), live, writer, view@, role);
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(shared.constant(), reserved);
                    rear = right;
                    vacancy = empty;
                    required = floor;
                }
            });
        }};
        proof_decl! {
            let ghost slots = protocol.slot_values();
            let tracked mut cell = take_tagged_vacancy(slots, i, vacancy, required, *view);
        }
        {
            proof_with! { Tracked(&mut cell) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (staged, initialized) = ViewAt::new_incl(cell, *view);
            *view = initialized;
            let tracked returned;
            let ghost written;
            let tracked enqueued;
            self.bounded_word_is_tag();
        }
        // SAFETY: The reservation owns this slot, and the original value cell is initialized.
        unsafe {
            proof_with! {
                Tracked(protocol), Tracked(writer), Tracked(view), Tracked(rear), Tracked(staged)
                    => (Tracked(returned), Ghost(written), Tracked(enqueued))
            }
            self.state.release_bounded_tag(core, self);
        }
        proof_with! { |= (Tracked(returned), Ghost(written), Tracked(enqueued)) }
        ()
    }
}

#[verus_verify]
impl<T> Core<T, TaggedSlot<T>> {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the shared proof returns the existing tagged consumer progress fragment"
    )]
    #[verus_spec(
        with Tracked(reader): Tracked<PhysicalReader>
            -> receipt: Tracked<ParkedReceipt>
        requires
            !self.without_bounded_protocol(),
            self.tagged_bounded_protocol().matches_core(self),
            reader.id() == self.tagged_bounded_protocol().reader_id(),
            !reader@.claimed(), !reader@.taken, !reader@.parked, !reader@.front_parked,
        ensures
            receipt@.records(
                self.tagged_bounded_protocol().reader_parking_id(), reader.id(),
                ReaderProgress { parked: true, ..reader@ },
            ),
        opens_invariants [self.tagged_bounded_protocol().namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn return_tagged_bounded_reader(&self) {
        let _protocol = verus_exec_expr! { self.borrow_tagged_bounded_protocol() };
        proof_decl! {
            let tracked shared = _protocol.get().borrow_slots(self);
            let tracked receipt;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => spsc => {
                proof {
                    let tracked state = crate::queues::verus::growing_spsc::spsc_into_bounded(spsc, shared.spsc_key());
                    let tracked (next, parked) = park_reader(shared.constant(), state, reader);
                    spsc = crate::queues::verus::growing_spsc::spsc_bounded(shared.constant(), next);
                    receipt = parked;
                }
            });
        }};
        proof_with! { |= Tracked(receipt) }
        ()
    }
}
