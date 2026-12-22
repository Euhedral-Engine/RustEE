// verus: proven
//! Persistent typed slot custody attached to the bounded Core before sharing.

use super::Core;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::activation::BoundedStart;
#[cfg(verus_keep_ghost)]
use super::arc_adoption::Unpublished;
use crate::queues::chunk::TaggedSlot;
use crate::queues::chunk::tagged_payload::TaggedBoundedState;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryCache;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

use crate::queues::chunk::compact_payload::CompactBoundedState;
use crate::queues::chunk::{CompactPointer, PointerSlot};

verus! {

impl<T> Core<T, TaggedSlot<T>> {
    pub(in crate::queues) closed spec fn tagged_bounded_protocol(&self) -> TaggedBoundedState<T>
        recommends !self.without_bounded_protocol(),
    {
        self.bounded_protocol@.unwrap()
    }

    #[inline(always)]
    #[allow(dead_code, reason = "bounded proof callers borrow the erased shared invariant")]
    pub(in crate::queues) fn borrow_tagged_bounded_protocol(&self)
        -> (protocol: Tracked<&TaggedBoundedState<T>>)
        requires !self.without_bounded_protocol(),
        ensures *protocol@ == self.tagged_bounded_protocol(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.bounded_protocol.borrow().tracked_borrow())
    }

}

} // verus!

#[verus_verify]
impl<T> Core<T, TaggedSlot<T>> {
    /// Installs the typed permissions before sharing this Core.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the explicit activation is used by verifier clients"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(namespace): Ghost<int>,
            Tracked(start): Tracked<BoundedStart<T, TaggedSlot<T>>>, Tracked(pending): Tracked<&Unpublished>
            -> aux: Tracked<(PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter)>
        requires
            old(self).without_bounded_protocol(), old(self).accepts_adoption(*pending),
            old(self).starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            !final(self).without_bounded_protocol(),
            final(self).tagged_bounded_protocol().matches_core(final(self)),
            final(self).tagged_bounded_protocol().reader_id() == aux@.0.id(),
            final(self).tagged_bounded_protocol().initial_view() == aux@.4@,
            final(self).tagged_bounded_protocol().writer_id() == aux@.5.id(),
            aux@.5@.end == 0, !aux@.5@.reserved, aux@.5@.seen == aux@.2@, aux@.5@.floor == aux@.1.origin(),
            aux@.5@.tickets.valid(), aux@.5@.tickets.visible(aux@.2@),
            aux@.5@.tickets.positions().tail == 0,
            aux@.5@.tickets.positions().epoch == 2 * capacity,
            aux@.0@ == (ReaderProgress { ticket: 0, claimed: false, parked: false, seen: aux@.4@ }),
            final(self).initial_allocation_view() == Some(aux@.3@),
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).entry_cache_id() == old(self).entry_cache_id(),
            aux@.1 == start.entry_cache(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn attach_tagged_bounded_protocol(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let tracked (protocol, reader, entry, words, allocation, seen, writer) =
                TaggedBoundedState::activate(&*self, capacity, namespace, start);
            *self.bounded_protocol.borrow_mut() = Some(protocol);
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked((reader, entry, words, allocation, seen, writer)) }
        ()
    }
}

verus! {

impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    pub(in crate::queues) closed spec fn compact_bounded_protocol(&self) -> CompactBoundedState<T>
        recommends !self.without_bounded_protocol(),
    {
        self.bounded_protocol@.unwrap()
    }

    #[inline(always)]
    #[allow(dead_code, reason = "bounded proof callers borrow the erased shared invariant")]
    pub(in crate::queues) fn borrow_compact_bounded_protocol(&self)
        -> (protocol: Tracked<&CompactBoundedState<T>>)
        requires !self.without_bounded_protocol(),
        ensures *protocol@ == self.compact_bounded_protocol(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.bounded_protocol.borrow().tracked_borrow())
    }

}

} // verus!

#[verus_verify]
impl<T: CompactPointer> Core<T, PointerSlot<T>> {
    /// Installs the typed permissions before sharing this Core.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        dead_code,
        reason = "the explicit activation is used by verifier clients"
    )]
    #[verus_spec(
        with Ghost(capacity): Ghost<u64>, Ghost(namespace): Ghost<int>,
            Tracked(start): Tracked<BoundedStart<T, PointerSlot<T>>>, Tracked(pending): Tracked<&Unpublished>
            -> aux: Tracked<(PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter)>
        requires
            old(self).without_bounded_protocol(), old(self).accepts_adoption(*pending),
            old(self).starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            !final(self).without_bounded_protocol(),
            final(self).compact_bounded_protocol().matches_core(final(self)),
            final(self).compact_bounded_protocol().reader_id() == aux@.0.id(),
            final(self).compact_bounded_protocol().initial_view() == aux@.4@,
            final(self).compact_bounded_protocol().writer_id() == aux@.5.id(),
            aux@.5@.end == 0, !aux@.5@.reserved, aux@.5@.seen == aux@.2@, aux@.5@.floor == aux@.1.origin(),
            aux@.5@.tickets.valid(), aux@.5@.tickets.visible(aux@.2@),
            aux@.5@.tickets.positions().tail == 0,
            aux@.5@.tickets.positions().epoch == 2 * capacity,
            aux@.0@ == (ReaderProgress { ticket: 0, claimed: false, parked: false, seen: aux@.4@ }),
            final(self).initial_allocation_view() == Some(aux@.3@),
            final(self).role_fields() == old(self).role_fields(),
            final(self).ring_layout() == old(self).ring_layout(),
            final(self).bounded_capacity() == old(self).bounded_capacity(),
            final(self).entry_cache_id() == old(self).entry_cache_id(),
            aux@.1 == start.entry_cache(),
            final(self).accepts_adoption(*pending), final(self).has_adoption_phase(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn attach_compact_bounded_protocol(&mut self) {
        proof_decl! {
            use_type_invariant(&*self);
            let ghost prior = *self;
            let tracked (protocol, reader, entry, words, allocation, seen, writer) =
                CompactBoundedState::activate(&*self, capacity, namespace, start);
            *self.bounded_protocol.borrow_mut() = Some(protocol);
            self.retain_pending_adoption(&prior, pending);
        }
        proof_with! { |= Tracked((reader, entry, words, allocation, seen, writer)) }
        ()
    }
}
