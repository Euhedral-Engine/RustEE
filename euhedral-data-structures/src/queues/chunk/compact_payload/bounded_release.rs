// verus: proven
//! Compact publication into the actual bounded slot history.

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod transition;

use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::boxed_storage::compact_release_types::{Key, Live, Predicate, Request};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::{EnqueuedPublication, Publication};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::physical::{CompactBoundedState, CompactCommit, PublicationParts};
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
                Ghost<CompactCommit<T>>, Tracked<EnqueuedPublication<PublicationParts<T>, *mut u8>>)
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
            Some(finished.3@.registry()) == protocol.shared_key().registry,
            finished.3@.record() == (Publication {
                ticket: writer@.end, cell: self.bounded_word(), message: finished.2@.history().message,
                payload: finished.2@.payload,
            }),
            finished.2@.appends(protocol.slot_values(),
                (writer@.end % protocol.window_key().cells.len() as int) as usize,
                value, old(view)@, final(view)@),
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
            let ghost key = Some(shared.spsc_key());
            let ghost pkey = shared.constant();
            let ghost i = pkey.index(writer@.end);
            assert(self.bounded_word() == pkey.window.cells[i as int]);
            self.bounded_word_is_tag();
            let tracked registry = protocol.publication_instance();
            let tracked request = transition::CompactWrite { core: _core, slots, writer, role, owner, registry };
            let ghost staged = (self.ptr.loc(), raw, view@);
            let ghost pending = request;
            pending.prove_ready(key, staged);
        }
        let (_completed, _write) = verus_exec_expr! {
            self.ptr.release_for_peek_in::<
                Key<T>, Live<T>, Predicate, Request<'_, T>,
            >(raw, Tracked(view), Tracked(shared.objective()), Tracked(request))
        };
        proof_decl! {
            pending.project_completion(key, staged, _write@, _completed@, view@);
            let tracked (returned, next_writer, Ghost(records), enqueued) = _completed.get();
        }
        proof_with! { |= (Tracked(returned), Tracked(next_writer), Ghost(records), Tracked(enqueued)) }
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
            -> receipt: Tracked<ParkedReceipt>
        requires
            !self.without_bounded_protocol(),
            self.compact_bounded_protocol().matches_core(self),
            reader.id() == self.compact_bounded_protocol().reader_id(),
            !reader@.claimed(), !reader@.taken, !reader@.parked, !reader@.front_parked,
        ensures
            receipt@.records(
                self.compact_bounded_protocol().reader_parking_id(), reader.id(),
                ReaderProgress { parked: true, ..reader@ },
            ),
        opens_invariants [self.compact_bounded_protocol().namespace()]
        no_unwind
    )]
    pub(in crate::queues::chunk) fn return_compact_bounded_reader(&self) {
        let _protocol = verus_exec_expr! { self.borrow_compact_bounded_protocol() };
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
