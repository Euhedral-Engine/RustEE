// verus: proven
#![cfg(verus_keep_ghost)]
//! Access to the private byte tag for the drained-predecessor handoff fixture.

use crate::queues::chunk::link_clear::{LinkWord, expose_tagged_link_words};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication};
use crate::queues::chunk::{Chunk, EMPTY, LINK, TaggedSlot};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, load_acquire};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result =>
    with Tracked(point): Tracked<&AtomicPointsTo<u8>>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(publication): Tracked<&LinkPublication<Chunk<u64>, u8>>
        -> observed: (Tracked<Option<LinkHandoff<Chunk<u64>>>>, Ghost<LoadData>)
    requires
        TaggedSlot::<u64>::physical_cell(*slot) == point.loc(),
        publication.recorded_by(*point),
    ensures
        TaggedSlot::<u64>::link_vacancy() == EMPTY,
        TaggedSlot::<u64>::is_link(LINK),
        load_acquire(*point, old(view)@, final(view)@, result,
            observed.1@.timestamp, observed.1@.message_view),
        observed.0@.is_some() == (observed.1@.timestamp == publication.receipt().timestamp),
        observed.0@ matches Some(handoff) ==> {
            &&& result == publication.marker()
            &&& handoff.receipt() == observed.1@
            &&& handoff.acquired_from(publication, final(view)@)
        },
    opens_invariants none
    no_unwind
)]
pub(in crate::queues) fn acquire_boundary_link(slot: &TaggedSlot<u64>) -> u8 {
    proof_decl! {
        expose_tagged_link_words(slot, LINK);
        TaggedSlot::<u64>::physical_is_link_word(*slot);
        let tracked handoff;
        let ghost read;
    }
    let word = {
        proof_with! { Tracked(point), Tracked(view), Tracked(Some(publication))
        => (Tracked(handoff), Ghost(read)) }
        slot.state.observe_link::<Chunk<u64>>()
    };
    proof_with! { |= (Tracked(handoff), Ghost(read)) }
    word
}
