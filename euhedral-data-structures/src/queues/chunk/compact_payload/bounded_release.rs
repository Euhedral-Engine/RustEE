// verus: proven
//! Compact publication into the actual bounded slot history.

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod transition;

use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::boxed_storage::compact_release_types::{Key, Live, Predicate, Request};
use crate::queues::core::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::physical::{CompactBoundedState, PublicationParts, packed_item, records};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::{PhysicalWriter, WriterProgress, park_reader};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::open_atomic_invariant;

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T: CompactPointer> PointerSlot<T> {
    /// Publishes the reserved rear item.
    ///
    /// # Safety
    ///
    /// The caller must own the producer role and the vacant rear slot of this
    /// fixed allocation. `self` must be that slot, and its pointer word must
    /// remain exclusively writable by this producer until publication.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the shared proof publishes an actual payload and returns its release receipt"
    )]
    #[verus_spec(
        with Tracked(protocol): Tracked<&CompactBoundedState<T>>,
            Tracked(writer): Tracked<PhysicalWriter>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(role): Tracked<RoleRight>
            -> finished: (Tracked<RoleRight>, Tracked<PhysicalWriter>,
                Ghost<(FrontMessage<*mut u8>, PublicationParts<T>, AtomicPointsTo<*mut u8>)>)
        requires
            protocol.matches_core(_core), !writer@.reserved, writer.id() == protocol.writer_id(),
            role.matches(&_core.role_fields().producer_flag()),
            old(view)@.contains(role.required_view()),
            old(view)@.contains(writer@.seen), old(view)@.contains(protocol.initial_view()),
            2 * writer@.end < writer@.tickets.positions().epoch,
            ({
                let key = protocol.window_key();
                let i = writer@.end % key.cells.len() as int;
                &&& 0 <= i < protocol.slot_values().len()
                &&& *self == protocol.slot_values()[i]
            }),
        ensures
            finished.1@.id() == writer.id(),
            finished.1@@ == (WriterProgress { end: writer@.end + 1, seen: final(view)@, ..writer@ }),
            final(view)@.contains(old(view)@),
            finished.0@ == role,
            packed_item(finished.2@.1) == value,
            finished.2@.0.word.addr() != 0,
            final(view)@.contains(finished.2@.0.message),
            records(protocol.slot_values(),
                (writer@.end % protocol.window_key().cells.len() as int) as usize,
                finished.2@.1, finished.2@.2, finished.2@.0),
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn publish_bounded_payload(
        &self,
        _core: &Core<T, Self>,
        value: T,
    ) {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(_core);
            let tracked owner;
        }
        let raw = {
            proof_with! { Tracked(view) => Tracked(owner) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost slots = protocol.slot_values();
            let ghost key = shared.constant();
            let ghost i = key.index(writer@.end);
            assert(self.bounded_word() == key.window.cells[i as int]);
            self.bounded_word_is_tag();
            let tracked request = transition::CompactWrite { core: _core, slots, writer, role, owner };
            let ghost staged = (self.ptr.loc(), raw, view@);
            let ghost pending = request;
            pending.prove_ready(key, staged);
        }
        let (_completed, _write) = verus_exec_expr! {
            self.ptr.release_for_peek_in::<
                Key<T>, Live<T>, Predicate, Request<'_, T>,
            >(raw, Tracked(view), Tracked(shared), Tracked(request))
        };
        proof_decl! {
            pending.project_completion(key, staged, _write@, _completed@, view@);
            let tracked (returned, next_writer, Ghost(records)) = _completed.get();
        }
        proof_with! { |= (Tracked(returned), Tracked(next_writer), Ghost(records)) }
        ()
    }
}

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the shared proof returns the existing consumer progress fragment"
    )]
    #[verus_spec(
        with Tracked(reader): Tracked<PhysicalReader>
        requires
            !self.without_bounded_protocol(),
            self.compact_bounded_protocol().matches_core(self),
            reader.id() == self.compact_bounded_protocol().reader_id(),
            !reader@.claimed(), !reader@.parked,
        opens_invariants [self.compact_bounded_protocol().namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn return_compact_bounded_reader(&self) {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
        proof_decl! { let tracked shared = _protocol.get().borrow_slots(self); }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.inner() => state => {
                proof { state = park_reader(shared.constant(), state, reader); }
            });
        }};
        ()
    }
}
