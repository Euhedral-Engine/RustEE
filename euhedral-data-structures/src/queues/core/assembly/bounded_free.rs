// verus: proven
//! Attachment of the original actors to initially free bounded role flags.

use super::Core;
#[cfg(verus_keep_ghost)]
use super::growing_protocol::BoundedSpscMeta;
use crate::queues::chunk::SlotStorage;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::WriterState;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};

#[cfg(verus_keep_ghost)]
use super::activation::{BoundedHandleStart, BoundedStart, bounded_slot_namespace};
#[cfg(verus_keep_ghost)]
use super::arc_adoption::Unpublished;

verus! {

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn starts_with_free_reader(
        &self, capacity: u64, attach: bool, startup: BoundedHandleStart<T, S>,
    ) -> bool {
        &&& self.starts_with_handles(capacity, attach, startup)
        &&& self.role_fields().consumer_flag().ready()
        &&& self.role_fields().producer_flag().ready()
        &&& if attach {
            let actors = startup.attached.unwrap();
            &&& self.reader_enrolled(actors.reader.id())
            &&& self.reader_parking_id() == S::parking_id(self.bounded_state())
            &&& S::parking_start_available(self.bounded_state())
            &&& self.writer_enrolled(actors.writer.id())
            &&& self.bounded_spsc_attached()
            &&& self.spsc_attached()
            &&& self.spsc_writer_id() == actors.writer.id()
            &&& self.role_fields().producer_flag().writer_head() == Some(actors.key@.head)
            &&& self.role_fields().consumer_flag().initial_reader_view() == Some(actors.slots_seen@)
            &&& self.role_fields().producer_flag().initial_reader_view() == Some(startup.producer_startup@)
            &&& startup.producer_startup@.contains(actors.slots_seen@)
            &&& startup.producer_startup@.contains(actors.words_seen@)
        } else {
            &&& self.without_reader_enrollment()
            &&& self.without_writer_enrollment()
            &&& self.role_fields().consumer_flag().initial_reader_view().is_none()
            &&& self.role_fields().producer_flag().initial_reader_view().is_none()
        }
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the caller carries the erased startup permissions"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(attach): Ghost<bool>,
            Tracked(start): Tracked<BoundedStart<T, S>>, Tracked(pending): Tracked<&Unpublished>
            -> prepared: Tracked<BoundedHandleStart<T, S>>
        requires
            old(self).without_bounded_protocol(), old(self).without_mp_protocols(),
            old(self).default_sentinel_namespaces(),
            old(self).without_reader_enrollment(), old(self).without_writer_enrollment(),
            old(self).accepts_adoption(*pending), old(self).starts_bounded(capacity, start),
            0 < capacity <= usize::MAX,
            old(self).role_fields().consumer_flag().needs_initial_reader() == attach,
            old(self).role_fields().producer_flag().needs_initial_writer() == attach,
            attach ==> old(self).role_fields().producer_flag().writer_head() == Some(old(self).head_counter().loc()),
            !attach ==> old(self).role_fields().consumer_flag().ready()
                && old(self).role_fields().consumer_flag().initial_reader_view().is_none()
                && old(self).role_fields().producer_flag().ready()
                && old(self).role_fields().producer_flag().initial_reader_view().is_none()
                && old(self).role_fields().producer_flag().initial_writer_start().is_none(),
        ensures
            final(self).shared_consumption() == old(self).shared_consumption(),
            final(self).mc_lock_spec() == old(self).mc_lock_spec(),
            final(self).starts_with_free_reader(capacity, attach, prepared@),

            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).role_fields().consumer_flag().checkout_id() == old(self).role_fields().consumer_flag().checkout_id(),
            final(self).without_mc_reader_enrollment() == old(self).without_mc_reader_enrollment(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn prepare_bounded_free(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let ghost old_start = start;
            let ghost head = self.head_counter().loc();
            let tracked (protocol, prepared, reader, writer) = if attach {
                let tracked (protocol, actors, reader) =
                    self.build_bounded_protocol(capacity, bounded_slot_namespace(), start);
                let ghost initial = actors;
                let tracked state = WriterState::new(actors.writer, actors.entry, actors.slots_seen@);
                let tracked observed = actors.words_seen.join(actors.slots_seen);
                let tracked (parked, producer_startup) = ViewAt::new_incl(state, observed);
                ThreadView::join_contains(actors.words_seen@, actors.slots_seen@);
                ThreadView::contains_trans(producer_startup@, observed@, actors.words_seen@);
                ThreadView::contains_trans(producer_startup@, observed@, actors.slots_seen@);
                let tracked prepared = BoundedHandleStart {
                    attached: Some(initial), checkout_seen: actors.slots_seen, words_seen: actors.words_seen,
                    allocation_seen: actors.allocation_seen, producer_startup, detached: None,
                    mp_bundle: None,
                };
                (Some(protocol), prepared, Some(reader), Some(parked))
            } else {
                let tracked prepared = BoundedHandleStart {
                    attached: None, checkout_seen: ViewSeen::new(), words_seen: ViewSeen::new(), allocation_seen: ViewSeen::new(),
                    producer_startup: ViewSeen::new(), detached: Some(start), mp_bundle: None,
                };
                (None, prepared, None, None)
            };
            let ghost parking_id = if protocol.is_some() { S::parking_id(protocol.unwrap()) } else { None };
        }
        let _receipt = verus_exec_expr! {
            self.shared.0.roles.prepare_free_reader(Ghost(head), Ghost(parking_id), Tracked(reader))
        };
        let _writer_receipt = verus_exec_expr! {
            self.shared.0.roles.prepare_free_writer(Tracked(writer))
        };
        proof! {
            use_type_invariant(&*self);
            *self.bounded_writer_enrollment.borrow_mut() = _writer_receipt.get();
            use_type_invariant(&*self);
            *self.bounded_protocol.borrow_mut() = protocol;
            *self.bounded_reader_enrollment.borrow_mut() = _receipt.get();
            if attach {
                let ghost actors = prepared.attached.unwrap();
                self.bounded_meta = Ghost(Some(BoundedSpscMeta {
                    binding: actors.binding@,
                    key: actors.key@,
                    reader: actors.reader.id(),
                    writer: actors.writer.id(),
                    initial: actors.slots_seen@,
                }));
                self.expose_bounded_meta();
                self.retain_pending_adoption(&prior, pending);
                self.expose_bounded_state();
                self.bind_reader_enrollment(actors.reader.id(), parking_id);
                self.bind_writer_enrollment(actors.writer.id());
                assert(self.starts_with_handles(capacity, attach, prepared));
                assert(self.role_fields().consumer_flag().ready());
                assert(self.role_fields().consumer_flag().initial_reader_view() == Some(actors.slots_seen@));
            } else {
                self.retain_pending_adoption(&prior, pending);
                self.expose_bounded_state();
                prior.starts_bounded_slot_mode(capacity, old_start);
                self.preserve_starts_bounded(&prior, capacity, old_start, prepared.detached.unwrap());
                assert(self.starts_with_handles(capacity, attach, prepared));
                assert(self.role_fields().consumer_flag().ready());
                assert(self.without_reader_enrollment());
                assert(self.role_fields().consumer_flag().initial_reader_view().is_none());
            }
        }
        proof_with! { |= Tracked(prepared) }
        ()
    }
}
