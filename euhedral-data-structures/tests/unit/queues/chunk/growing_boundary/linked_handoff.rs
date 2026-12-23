// verus: proven
#![cfg(verus_keep_ghost)]
//! Access to the private byte tag for the drained-predecessor handoff fixture.

use crate::queues::chunk::link_clear::{LinkWord, expose_tagged_link_words};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::successor::verus::exchange::{Acquired, Exchange, Progress, claim_for};
use crate::queues::chunk::{Chunk, EMPTY, LINK, TaggedSlot};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{LoadData, load_acquire};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result =>
    with Tracked(shared): Tracked<&Exchange<Chunk<u64>, u8>>, Tracked(reader): Tracked<&mut Progress<Chunk<u64>, u8>>,
        Tracked(view): Tracked<&mut ViewSeen>, Ghost(vacant): Ghost<nat>
        -> observed: (Tracked<Option<Acquired<Chunk<u64>, u8>>>, Ghost<LoadData>)
    requires
        slot.link_location() == shared.constant().prior.loc(),
        shared.constant().link == (|marker| TaggedSlot::<u64>::is_link(marker)),
        old(reader).id() == shared.constant().receiver, old(reader)@.is_none(),
        sees_latest(shared.constant().prior, old(view)@, vacant),
        shared.constant().prior.hist().get_value(vacant) == Some(TaggedSlot::<u64>::link_vacancy()),
    ensures
        TaggedSlot::<u64>::link_vacancy() == EMPTY, TaggedSlot::<u64>::is_link(LINK),
        final(view)@.contains(old(view)@), final(reader).id() == old(reader).id(),
        result == EMPTY || result == LINK,
        observed.0@.is_some() == (result == LINK),
        result == EMPTY ==> final(reader)@.is_none() && observed.1@.timestamp == vacant,
        result == EMPTY ==> load_acquire(shared.constant().prior, old(view)@, final(view)@,
            result, observed.1@.timestamp, observed.1@.message_view),
        observed.0@ matches Some((point, publication, link, token)) ==> {
            &&& final(reader)@ == Some((publication, point))
            &&& publication.recorded_by(point) && publication.marker() == LINK
            &&& link.receipt() == observed.1@ && link.acquired_from(&publication, final(view)@)
            &&& sees_latest(point, final(view)@, observed.1@.timestamp)
            &&& load_acquire(point, old(view)@, final(view)@, result, observed.1@.timestamp, observed.1@.message_view)
            &&& token.is_some() == shared.constant().marker.is_some()
            &&& token matches Some(found) ==> claim_for(found, shared.constant().marker.unwrap(), publication)
        },
    opens_invariants [shared.namespace()]
    no_unwind
)]
pub(in crate::queues) fn acquire_boundary_link(slot: &TaggedSlot<u64>) -> u8 {
    proof_decl! {
        expose_tagged_link_words(slot, LINK);
        assert forall |word| #[trigger] (shared.constant().link)(word) implies word == LINK by {
            expose_tagged_link_words(slot, word);
        };
        TaggedSlot::<u64>::physical_is_link_word(*slot);
        let tracked handoff;
        let ghost read;
    }
    let word = {
        proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Ghost(vacant)
        => (Tracked(handoff), Ghost(read)) }
        slot.state.acquire_boundary::<Chunk<u64>>()
    };
    proof_with! { |= (Tracked(handoff), Ghost(read)) }
    word
}
