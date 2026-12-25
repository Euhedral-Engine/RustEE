// verus: proven
#![cfg(verus_keep_ghost)]
//! A delayed winner publishes into the same invariant the consumer opens at Acquire.

use crate::queues::chunk::empty_slots::tagged_physical_cell_matches;
use crate::queues::chunk::linked_handoff::begin_tagged_life;
use crate::queues::chunk::raw_owner::{ChunkLease, borrow_raw};
use crate::queues::chunk::retirement::verus::{Cell, Record, TaggedLife, tagged_key};
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::tagged_allocation::{
    TaggedInitialization, initialized_tagged, project_initial_tag, take_tagged_vacancy,
};
use crate::queues::chunk::tagged_payload::PublishedValue;
use crate::queues::chunk::tagged_payload::physical::{PublicationParts, TaggedCell};
use crate::queues::chunk::{Chunk, EMPTY, FULL, TaggedSlot};
use crate::queues::sp_access::verus::multi_producer::custody::SlotGrant;
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, PosState, Reader};
use crate::queues::verus::growing_physical::loan::{self, Loan};
use crate::queues::verus::growing_physical::parts::{LifeContext, LifeParts, SharedLife};
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use crate::queues::verus::sp_credit::{published_latest, sees_latest};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) closed spec fn initial_key(
    slots: Seq<TaggedSlot<u64>>, initial: ThreadView, registry: vstd::tokens::InstanceId, reader: Loc,
) -> LifeKey<PublicationParts<u64>, TaggedCell<u64>, u8> {
    tagged_key(slots, 0, initial, registry, reader)
}

/// Expose the first physical cell and its initial credit to the winning-ticket client.
pub(in crate::queues) proof fn first_life(
    tracked initial: TaggedInitialization<u64>, tracked seen: &mut ViewSeen, tracked owner: ChunkLease<u64>,
) -> (tracked out: (TaggedLife<u64>, Ghost<LifeKey<PublicationParts<u64>, TaggedCell<u64>, u8>>, Frac<ChunkLease<u64>>, GhostVar<Reader<Record<u64>, Cell<u64>>>))
    requires
        2 <= owner.chunk_value().slot_values().len() <= usize::MAX, old(seen)@.contains(initial.1@),
        initialized_tagged(owner.chunk_value().slot_values(), initial.0, initial.1@),
    ensures
        final(seen)@.contains(old(seen)@),
        out.2.resource() == owner, out.0.valid(), out.0.key == guarded_key(out.1@, owner, out.2.id()),
        out.1@.slots() == owner.chunk_value().slot_values().len(), out.1@.first == 0, out.1@.initial == final(seen)@,
        forall |i: int| 0 <= i < out.1@.slots() ==> #[trigger] out.1@.cells[i]
            == TaggedSlot::<u64>::physical_cell(owner.chunk_value().slot_values()[i]),
        out.0.end == 0, out.0.consumed == 0, out.0.frozen.is_none(),
        <TaggedSlot<u64> as crate::queues::chunk::returned::Payload<u64>>::accepts(
            out.1@, owner.chunk_value().slot_values()),
        out.1@ == initial_key(owner.chunk_value().slot_values(), final(seen)@, out.0.key.registry, out.3.id()),
        out.3.id() == out.0.key.reader, out.3@.floor == final(seen)@, out.3@.hold == Hold::Free, out.3@.consumed == 0,
        sees_latest(out.0.points[0], final(seen)@, out.0.empties[0]),
        out.0.points[0].hist().value(out.0.empties[0]) == EMPTY,
{
    let ghost slots = owner.chunk_value().slot_values();
    project_initial_tag(slots, initial, 0);
    let tracked (life, reader, consumer) = begin_tagged_life(slots, initial, seen, owner, 0);
    assert forall |i: int| 0 <= i < slots.len() implies #[trigger] TaggedSlot::<u64>::physical_cell(slots[i]) == slots[i].state.loc() by {
        tagged_physical_cell_matches(slots[i]);
        slots[i].bounded_word_is_tag();
    };
    ThreadView::contains_trans(seen@, old(seen)@, initial.1@);
    life.points[0].get_timestamp_monotonic(seen@, initial.1@);
    let key = tagged_key(slots, 0, seen@, life.key.registry, reader.id());
    crate::queues::chunk::returned::tagged_accepts(key, slots);
    (life, Ghost(key), consumer, reader)
}

type Share = Frac<ChunkLease<u64>>;
type Occurrence = (Loc, vstd::cell::CellId, u64);
// The constant records the winning mark, physical slot, share and offered value.
type Key = (TaggedLife<u64>, Share, u64, Loc);
type Authority = GhostVarAuth<Option<TaggedLife<u64>>>;
type Context = LifeContext<Record<u64>, Cell<u64>, u8, Authority>;
type Shared = (LifeParts<Record<u64>, Cell<u64>, u8>, Authority);
type Exchange = ObjectiveInvariant<Context, Shared, SharedLife>;
type Sender = GhostVar<Option<TaggedLife<u64>>>;
type Consumer = GhostVar<Reader<Record<u64>, Cell<u64>>>;

pub(in crate::queues) proof fn start(
    tracked life: TaggedLife<u64>, share: Share, value: u64,
) -> (tracked out: (Exchange, Sender, TicketInstance))
    requires life.valid(), life.consumed == 0, life.marks.contains_key(0), life.state(0) == PosState::Claimed,
    ensures
        out.0.constant() == context((life, share, value, out.1.id())),
        out.1@.is_none(), out.2 == life.instance,
{
    let tracked instance = life.instance.clone();
    let tracked (auth, sent) = GhostVarAuth::new(None::<TaggedLife<u64>>);
    let ghost key = context((life, share, value, sent.id()));
    let tracked shared = Exchange::new(key, life.share(key, auth), 0);
    (shared, sent, instance)
}

pub(in crate::queues) closed spec fn context(key: Key) -> Context {
    (key.0.key, key.0.instance, |live: TaggedLife<u64>, sent: Authority| delivery(key, live, sent))
}

closed spec fn delivery(key: Key, live: TaggedLife<u64>, sent: Authority) -> bool {
    let (before, share, value, id) = key;
    &&& sent.id() == id
    &&& live.marks.contains_key(0) && live.marks[0].id() == before.marks[0].id()
    &&& live.valid() && live.key == before.key && live.consumed == 0
    &&& if live.state(0) == PosState::Loaned {
        sent@.is_some()
    } else if sent@.is_some() {
        &&& sent@ == Some(live)
        &&& live.state(0) == PosState::Published
        &&& live.records[0].0.0.value().value() == value
        &&& loan::value(live.records[0].1) == share
        &&& live.points[0].hist().get_value(live.stamp(0)) == Some(FULL)
        &&& live.points[0].hist().is_max_timestamp(live.stamp(0))
    } else { live == before }
}

}

#[verus_verify]
#[verus_spec(
    with Tracked(grant): Tracked<SlotGrant<ChunkLease<u64>>>,
        Ghost(life): Ghost<TaggedLife<u64>>, Tracked(shared): Tracked<&Exchange>, Tracked(instance): Tracked<TicketInstance>,
        Tracked(sent): Tracked<&mut Sender>, Tracked(cell): Tracked<TaggedCell<u64>>, Tracked(seen): Tracked<&mut ViewSeen>
    requires
        shared.constant() == context((life, grant.share(), value, old(sent).id())), old(sent)@.is_none(),
        instance == life.instance,
        life.valid(), life.consumed == 0,
        life.key == guarded_key(initial_key(grant.share().resource().chunk_value().slot_values(),
            life.key.initial, life.key.registry, life.key.reader), grant.share().resource(), grant.share().id()),
        grant.share().resource().chunk_value().slot_values().len() == 2,
        grant.share().valid(grant.share().id(), remaining(1)),
        grant.share().resource().binds(pointer), old(seen)@.contains(grant.share().resource().initialized_at()),
        grant.right().position == 0, grant.right().ticket.instance_id() == life.key.registry,
        grant.right().mark@.granted == old(seen)@, grant.right().mark@.seen == life.key.initial,
        old(seen)@.contains(life.key.initial),
        (initial_key(grant.share().resource().chunk_value().slot_values(),
            life.key.initial, life.key.registry, life.key.reader).vacant)(0, cell, life.key.initial),
        sees_latest(life.points[0], old(seen)@, life.empties[0]),
        life.points[0].hist().value(life.empties[0]) == EMPTY,
    ensures
        final(sent).id() == old(sent).id(), final(sent)@.is_some(), final(seen)@.contains(old(seen)@),
        final(sent)@ matches Some(out) ==> {
            &&& out.valid() && out.key == life.key && out.consumed == 0 && out.state(0) == PosState::Published
            &&& out.records[0].0.0.value().value() == value && loan::value(out.records[0].1) == grant.share()
            &&& out.points.contains_key(0)
            &&& out.points[0].hist().get_value(out.stamp(0)) == Some(FULL)
            &&& sees_latest(out.points[0], final(seen)@, out.stamp(0))
        },
)]
pub(in crate::queues) fn publish_claimed(pointer: *mut Chunk<u64>, value: u64) {
    proof_decl! {
        let ghost slots = grant.share().resource().chunk_value().slot_values();
        let ghost before = life;
        let ghost base = seen@;
        let tracked (right, share) = grant.into_parts();
        let tracked mut permission = take_tagged_vacancy(slots, 0, cell, before.key.initial, *seen);
        let tracked loan = Loan::start(share, seen);
        ThreadView::contains_trans(seen@, base, share.resource().initialized_at());
    }
    // SAFETY: The winning producer holds its slot's share through the tag store.
    let chunk = verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(loan.borrow().borrow()), Tracked(&*seen)) } };
    let slot = verus_exec_expr! { unsafe { chunk.slot_by_index(0) } };
    {
        proof_with! { Tracked(&mut permission) }
        slot.value.put(value);
    }
    proof_decl! {
        let tracked (staged, written) = ViewAt::new_incl(permission, *seen);
        *seen = written;
        let ghost start = seen@;
        let ghost target = *slot;
    }
    verus_exec_expr! {{
        open_atomic_invariant!(shared.inner() => state => {
            let tracked (mut live, mut authority) = Life::open_shared(shared.constant(), state, instance.clone());
            proof {
                authority.agree(sent);
                assert(live == before);
                live.slot_words(0);
            }
            let tracked mut point = live.extract_word(0);
            let Tracked(seal) = slot.state.publish_tag(Tracked(&mut point), Tracked(&mut *seen));
            proof {
                // End the final borrow and deposit the share in the same atomic step.
                let tracked returned = loan.finish();
                let tracked filled = PublishedValue::from_tag_release(&target, point, staged, seal);
                let tracked parts = filled.pack_recorded(slots, 0, point);
                let ghost release = filled.receipt();
                ThreadView::contains_trans(start, returned.0.thread_view(), base);
                ThreadView::contains_trans(start, base, before.key.initial);
                ThreadView::contains_trans(release.message_view, start, returned.0.thread_view());
                before.points[0].get_timestamp_monotonic(start, base);
                published_latest(before.points[0], point, start, seen@, FULL, before.empties[0], release);
                live.publish(before, right, (parts, returned), point, FULL, release, start, seen@);
                ThreadView::contains_trans(seen@, start, base);
                authority.update(sent, Some(live));
                state = live.share(shared.constant(), authority);
            }
        });
    }};
}

#[verus_verify]
#[verus_spec(observed =>
    with Tracked(shared): Tracked<&Exchange>, Tracked(instance): Tracked<TicketInstance>,
        Tracked(reader): Tracked<Consumer>, Tracked(seen): Tracked<ViewSeen>,
        Ghost(delivery): Ghost<Key>, Tracked(known): Tracked<Option<&Sender>>
        -> got: Tracked<Option<(Share, Ghost<Occurrence>)>>
    requires
        shared.constant() == context(delivery), delivery.0.instance == instance, delivery.0.marks.contains_key(0),
        delivery.0.state(0) == PosState::Claimed,
        delivery.0.key == guarded_key(initial_key(delivery.1.resource().chunk_value().slot_values(),
            delivery.0.key.initial, delivery.0.key.registry, reader.id()), delivery.1.resource(), delivery.1.id()),
        reader@.consumed == 0, reader@.hold == Hold::Free, seen@.contains(reader@.floor),
        delivery.1.resource().chunk_value().slot_values().len() == 2,
        *slot == delivery.1.resource().chunk_value().slot_values()[0],
        known matches Some(w) ==> w.id() == delivery.3 && w@.is_some()
            && w@.unwrap().points.contains_key(0)
            && sees_latest(w@.unwrap().points[0], seen@, w@.unwrap().stamp(0)),
    ensures
        observed == FULL ==> got@ == Some((delivery.1, Ghost((
            delivery.0.marks[0].id(), delivery.0.key.cells[0], delivery.2,
        )))),
        observed != FULL ==> got@.is_none(),
        known.is_some() ==> observed == FULL,
    opens_invariants [shared.namespace()]
)]
pub(in crate::queues) fn receive_claim(slot: &TaggedSlot<u64>) -> u8 {
    proof_decl! {
        let tracked mut reader = reader;
        let tracked mut view = seen;
        let tracked received;
    }
    let observed = verus_exec_expr! {{
        let observed;
        open_atomic_invariant!(shared.inner() => state => {
            let tracked (mut live, authority) = Life::open_shared(shared.constant(), state, instance);
            proof {
                live.agree_reader(&reader);
                assert(live.end > 0);
                assert(live.state(0) != PosState::Loaned);
                live.slot_words(0);
            }
            let tracked point = live.points.tracked_borrow(0);
            let (word, (_, Ghost(read))) = slot.state.observe_link::<Chunk<u64>>(
                Tracked(point), Tracked(&mut view), Tracked(None),
            );
            observed = word;
            proof {
                if let Some(witness) = known {
                    authority.agree(witness);
                    assert(word == FULL);
                }
                if word == FULL {
                    let ghost slots = delivery.1.resource().chunk_value().slot_values();
                    let ghost prior = live;
                    let tracked (parts, guard) = live.lend(&mut reader, read, seen@, view@, word);
                    assert(prior.state(0) == PosState::Published);
                    assert(loan::value(guard) == delivery.1);
                    let ghost message = live.messages[0].unwrap();
                    ThreadView::contains_trans(view@, message.message, guard.0.thread_view());
                    let tracked share = loan::receive(guard, view);
                    let tracked full = PublishedValue::unpack_recorded(slots, 0, parts, live.points[0], message);
                    ThreadView::contains_trans(view@, message.message, parts.0.thread_view());
                    let tracked packed = full.pack_recorded(slots, 0, live.points[0]);
                    let tracked permission = packed.0.into_inner(view);
                    received = Some((share, permission, Ghost((
                        prior.marks[0].id(), prior.points[0].loc(), permission.value(),
                    ))));
                } else {
                    received = None;
                }
                state = live.share(shared.constant(), authority);
            }
        });
        observed
    }};
    proof_decl! { let tracked got; }
    if observed == FULL {
        proof_decl! {
            let tracked (share, permission, occurrence) = received.tracked_unwrap();
            got = Some((share, occurrence));
        }
        let item = {
            proof_with! { Tracked(&permission) }
            slot.value.borrow()
        };
        proof! { assert(*item == delivery.2); }
    } else {
        proof! { got = None; }
    }
    proof_with! { |= Tracked(got) }
    observed
}
