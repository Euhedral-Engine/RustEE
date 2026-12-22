// verus: proven
//! Attachment of the original reader to an initially free bounded consumer flag.

use super::Core;
use crate::queues::chunk::SlotStorage;
use vstd::prelude::*;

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
        &&& if attach {
            let actors = startup.attached.unwrap();
            &&& self.reader_enrolled(actors.reader.id())
            &&& self.role_fields().consumer_flag().initial_reader_view() == Some(actors.slots_seen@)
        } else {
            &&& self.without_reader_enrollment()
            &&& self.role_fields().consumer_flag().initial_reader_view().is_none()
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
            old(self).without_bounded_protocol(), old(self).without_reader_enrollment(),
            old(self).accepts_adoption(*pending), old(self).starts_bounded(capacity, start),
            0 < capacity <= usize::MAX,
            old(self).role_fields().consumer_flag().needs_initial_reader() == attach,
            !attach ==> old(self).role_fields().consumer_flag().ready()
                && old(self).role_fields().consumer_flag().initial_reader_view().is_none(),
        ensures
            final(self).starts_with_free_reader(capacity, attach, prepared@),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn prepare_bounded_free(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let ghost head = self.head_counter().loc();
            let tracked (protocol, prepared, reader) = if attach {
                let tracked (protocol, actors, reader) =
                    self.build_bounded_protocol(capacity, bounded_slot_namespace(), start);
                (Some(protocol), BoundedHandleStart { attached: Some(actors), detached: None }, Some(reader))
            } else {
                (None, BoundedHandleStart { attached: None, detached: Some(start) }, None)
            };
        }
        let _receipt = verus_exec_expr! {
            self.shared.0.roles.prepare_free_reader(Ghost(head), Tracked(reader))
        };
        proof! {
            use_type_invariant(&*self);
            *self.bounded_protocol.borrow_mut() = protocol;
            *self.bounded_reader_enrollment.borrow_mut() = _receipt.get();
            self.retain_pending_adoption(&prior, pending);
            self.expose_bounded_state();
            assert(self.starts_with_handles(capacity, attach, prepared));
            assert(self.role_fields().consumer_flag().ready());
            if attach {
                let ghost actors = prepared.attached.unwrap();
                self.bind_reader_enrollment(actors.reader.id());
                assert(self.role_fields().consumer_flag().initial_reader_view() == Some(actors.slots_seen@));
            } else {
                assert(self.without_reader_enrollment());
                assert(self.role_fields().consumer_flag().initial_reader_view().is_none());
            }
        }
        proof_with! { |= Tracked(prepared) }
        ()
    }
}
