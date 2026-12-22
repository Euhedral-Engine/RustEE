// verus: proven
//! A tagged rear stays EMPTY while the producer initializes its original value cell.

use super::TaggedSlot;
use crate::queues::core::Core;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    FULL,
    physical::{PublicationParts, TaggedBoundedState, records},
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::tagged_allocation::take_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress, park_reader};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::rear::lend_rear_vacancy;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T> TaggedSlot<T> {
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
            -> finished: (Tracked<RoleRight>, Ghost<(FrontMessage<u8>, PublicationParts<T>, AtomicPointsTo<u8>)>)
        requires
            protocol.matches_core(core), old(writer).id() == protocol.writer_id(), !old(writer)@.reserved,
            role.matches(&core.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(old(writer)@.seen), old(view)@.contains(protocol.initial_view()),
            2 * old(writer)@.end < old(writer)@.tickets.positions().epoch,
            ({
                let key = protocol.shared_key().window;
                let i = old(writer)@.end % key.cells.len() as int;
                &&& 0 <= i < protocol.binding().slot_values().len()
                &&& *self == protocol.binding().slot_values()[i]
            }),
        ensures
            final(writer).id() == old(writer).id(),
            final(writer)@ == (WriterProgress {
                end: old(writer)@.end + 1, reserved: false, seen: final(view)@, ..old(writer)@
            }),
            final(view)@.contains(old(view)@),
            finished.0@ == role,
            finished.1@.0.word == FULL,
            finished.1@.1.0.value().value() == value,
            final(view)@.contains(finished.1@.0.message),
            records(protocol.binding().slot_values(),
                (old(writer)@.end % protocol.shared_key().window.cells.len() as int) as usize,
                finished.1@.1, finished.1@.2, finished.1@.0),
        opens_invariants [protocol.namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn publish_bounded_payload(&self, core: &Core<T, Self>, value: T) {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(core);
            let tracked rear;
            let tracked vacancy;
            let ghost required;
            let ghost i = shared.constant().index(writer@.end);
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => live => {
                proof {
                    let tracked (reserved, right, empty, Ghost(floor)) =
                        lend_rear_vacancy(core, shared.constant(), live, writer, view@, role);
                    live = reserved;
                    rear = right;
                    vacancy = empty;
                    required = floor;
                }
            });
        }};
        proof_decl! {
            let ghost slots = protocol.binding().slot_values();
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
            self.bounded_word_is_tag();
        }
        {
            proof_with! {
                Tracked(protocol), Tracked(writer), Tracked(view), Tracked(rear), Tracked(staged)
                    => (Tracked(returned), Ghost(written))
            }
            self.state.release_bounded_tag(core, self);
        }
        proof_with! { |= (Tracked(returned), Ghost(written)) }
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
        requires
            !self.without_bounded_protocol(),
            self.tagged_bounded_protocol().matches_core(self),
            reader.id() == self.tagged_bounded_protocol().reader_id(),
            !reader@.claimed, !reader@.parked,
        opens_invariants [self.tagged_bounded_protocol().namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn return_tagged_bounded_reader(&self) {
        let _protocol = verus_exec_expr! { self.borrow_tagged_bounded_protocol() };
        proof_decl! { let tracked shared = _protocol.get().borrow_slots(self); }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                proof { state = park_reader(shared.constant(), state, reader); }
            });
        }};
        ()
    }
}
