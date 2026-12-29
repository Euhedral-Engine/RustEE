// verus: proven
//! One owner checks each sink outcome and the next poll after a refusal.

use crate::queues::chunk::compact_payload::{CompactPublication, physical as compact};
use crate::queues::chunk::tagged_payload::{PublishedValue, physical as tagged};
use crate::queues::chunk::{
    CompactPointer, EMPTY, FULL, LINK, LINK_ADDRESS, PointerSlot, TaggedSlot,
};
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, Reader};
use crate::queues::verus::growing_physical::tickets::empty_tickets;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
#[verus_spec(result =>
    with -> snapshot: Ghost<Result<(), T>>
    requires push.requires((value,)),
    ensures
        push.ensures((value,), snapshot@),
        match snapshot@ { Ok(()) => result.is_none(), Err(returned) => result == Some(returned) },
        snapshot@ == Err(value) ==> result == Some(value),
)]
fn a_tagged_slot_republishes_the_sink_return<T>(
    value: T,
    push: impl FnOnce(T) -> Result<(), T>,
) -> Option<T> {
    proof_decl! {
        let tracked cell;
        let tracked point;
        let tracked initial;
        let ghost stamp;
    }
    let slot = {
        proof_with! { => (Tracked(cell), Tracked(point), Tracked(initial), Ghost(stamp)) }
        TaggedSlot::<T>::initialize_payload()
    };
    proof_decl! {
        let tracked (vacancy, mut view) = ViewAt::new_incl(cell, initial);
        point.covers_initial(stamp, EMPTY, initial@, view@);
        let tracked (tickets, next) = empty_tickets(0);
        let tracked (auth, mut reader) = GhostVarAuth::new(Reader {
            consumed: 0, hold: Hold::Free, floor: view@,
            lent: None::<tagged::PublicationParts<T>>, taken: None::<tagged::TaggedCell<T>>,
        });
        let ghost slots = seq![slot];
        let ghost key = LifeKey {
            cells: seq![slot.state.loc()], first: 0, initial: view@, registry: tickets.id(),
            reader: reader.id(), empty: EMPTY, full: |v: u8| v == FULL, link: LINK,
            vacant: |i: usize, e: tagged::TaggedCell<T>, seen: ThreadView| {
                &&& i == 0 && e.value().id() == slot.value.id() && e.value().is_uninit()
                &&& seen.contains(e.thread_view())
            },
            records: |i, record, point, msg| tagged::records(slots, i, record, point, msg),
            link_records: |_, _, _, _| false,
        };
        let tracked mut vacant = Map::tracked_empty();
        let tracked mut points = Map::tracked_empty();
        vacant.tracked_insert(0usize, vacancy);
        points.tracked_insert(0usize, point);
        let ghost empties = Map::empty().insert(0usize, stamp);
        let tracked mut life = Life::begin(key, tickets, next, auth, vacant, points, empties);
        life.first_round_seen();
        let tracked (right, vacancy) = life.claim(view@);
    }
    proof_decl! {
        let tracked cell = vacancy.into_inner(view);
        let ghost before = life;
        let tracked mut point = life.extract_word(0);
        let tracked published;
    }
    {
        proof_with! { Tracked(cell), Tracked(&mut point), Tracked(&mut view), Ghost(before.empties[0]) => Tracked(published) }
        slot.publish_payload(value);
    }
    proof_decl! {
        let tracked record = published.pack_recorded(slots, 0, point);
        life.publish(before, right, record, point, FULL,
            published.receipt(), published.staged_view(), view@);
        let ghost start = view@;
        let tracked point = life.points.tracked_borrow(0);
        let tracked handoff;
        let ghost load;
    }
    let (observed, (token, observed_load)) = verus_exec_expr! {
        slot.state.observe_link::<u8>(Tracked(point), Tracked(&mut view), Tracked(None))
    };
    proof! {
        handoff = token.get();
        load = observed_load@;
    }
    proof_decl! {
        assert(observed == FULL);
        let tracked record = life.lend(&mut reader, load, start, view@, observed);
        let tracked publication = PublishedValue::unpack_recorded(
            slots, 0, record, life.points[0], life.messages[0].unwrap(),
        );
        let tracked readable = publication.access(&slot, life.points[0], view);
        let ghost loaned = life;
        let tracked mut point = life.extract_word(0);
        let ghost start = view@;
        let tracked empty;
        let ghost clear;
        let ghost cleared;
    }
    let offered = {
        proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut view)
        => (Tracked(empty), Ghost(clear), Ghost(cleared)) }
        slot.take_payload()
    };
    proof_decl! {
        assert(offered == value);
        let tracked vacancy = life.take(loaned, &mut reader, empty, point, clear, start, cleared, view@);
    }
    let outcome = push(offered);
    let delivery = if outcome.is_ok() {
        proof! { life.retire(&mut reader, vacancy); }
        None
    } else {
        let returned = outcome.unwrap_err();
        proof_decl! {
            let tracked cell = vacancy.into_inner(view);
            let ghost before = life;
            let tracked mut point = life.extract_word(0);
            let tracked published;
        }
        {
            proof_with! { Tracked(cell), Tracked(&mut point), Tracked(&mut view), Ghost(before.empties[0]) => Tracked(published) }
            slot.publish_payload(returned);
        }
        proof_decl! {
            let tracked record = published.pack_recorded(slots, 0, point);
            life.republish(before, &mut reader, record, point, FULL,
                published.receipt(), published.staged_view(), view@);
            let ghost start = view@;
            let tracked point = life.points.tracked_borrow(0);
            let tracked handoff;
            let ghost load;
        }
        let (observed, (token, observed_load)) = verus_exec_expr! {
            slot.state.observe_link::<u8>(Tracked(point), Tracked(&mut view), Tracked(None))
        };
        proof! {
            handoff = token.get();
            load = observed_load@;
        }
        proof_decl! {
            assert(observed == FULL);
            let tracked record = life.lend(&mut reader, load, start, view@, observed);
            let tracked publication = PublishedValue::unpack_recorded(
                slots, 0, record, life.points[0], life.messages[0].unwrap(),
            );
            let tracked readable = publication.access(&slot, life.points[0], view);
            let ghost loaned = life;
            let tracked mut point = life.extract_word(0);
            let ghost start = view@;
            let tracked empty;
            let ghost clear;
            let ghost cleared;
        }
        let delivered = {
            proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut view)
            => (Tracked(empty), Ghost(clear), Ghost(cleared)) }
            slot.take_payload()
        };
        proof_decl! {
            assert(outcome == Err(delivered));
            let tracked vacancy = life.take(loaned, &mut reader, empty, point, clear, start, cleared, view@);
        }
        proof! { life.retire(&mut reader, vacancy); }
        Some(delivered)
    };
    proof_with! { |= Ghost(outcome) }
    delivery
}

#[verus_verify]
#[verus_spec(result =>
    with -> snapshot: Ghost<Result<(), T>>
    requires link.addr() == LINK_ADDRESS, push.requires((value,)),
    ensures
        push.ensures((value,), snapshot@),
        match snapshot@ { Ok(()) => result.is_none(), Err(returned) => result == Some(returned) },
        snapshot@ == Err(value) ==> result == Some(value),
)]
fn a_compact_slot_republishes_the_sink_return<T: CompactPointer>(
    value: T,
    push: impl FnOnce(T) -> Result<(), T>,
    link: *mut u8,
) -> Option<T> {
    proof_decl! {
        let tracked point;
        let tracked initial;
        let ghost stamp;
    }
    let slot = {
        proof_with! { => (Tracked(point), Tracked(initial), Ghost(stamp)) }
        PointerSlot::<T>::initialize_payload()
    };
    proof_decl! {
        let tracked mut view = initial;
        point.covers_initial(stamp, ptr::null_mut::<u8>(), initial@, view@);
        let tracked (tickets, next) = empty_tickets(0);
        let tracked (auth, mut reader) = GhostVarAuth::new(Reader {
            consumed: 0, hold: Hold::Free, floor: view@,
            lent: None::<compact::PublicationParts<T>>, taken: None::<()>,
        });
        let ghost slots = seq![slot];
        let ghost key = LifeKey {
            cells: seq![slot.ptr.loc()], first: 0, initial: view@, registry: tickets.id(),
            reader: reader.id(), empty: ptr::null_mut(), full: |v: *mut u8| v.addr() != 0 && v.addr() != LINK_ADDRESS, link: link,
            vacant: |i: usize, _: (), _| i == 0,
            records: |i, record, point, msg| compact::records(slots, i, record, point, msg),
            link_records: |_, _, _, _| false,
        };
        let tracked mut vacant = Map::tracked_empty();
        let tracked mut points = Map::tracked_empty();
        vacant.tracked_insert(0usize, ());
        points.tracked_insert(0usize, point);
        let ghost empties = Map::empty().insert(0usize, stamp);
        let tracked mut life = Life::begin(key, tickets, next, auth, vacant, points, empties);
        life.first_round_seen();
        let tracked (right, vacancy) = life.claim(view@);
    }
    proof_decl! {
        let ghost before = life;
        let tracked mut point = life.extract_word(0);
        let tracked published;
    }
    {
        proof_with! { Tracked(&mut point), Tracked(&mut view), Ghost(before.empties[0]) => Tracked(published) }
        slot.publish_payload(value);
    }
    proof_decl! {
        let tracked record = published.pack_recorded(slots, 0, point);
        life.publish(before, right, record, point, published.raw(),
            published.receipt(), published.staged_view(), view@);
        let ghost start = view@;
        let tracked point = life.points.tracked_borrow(0);
        let tracked handoff;
        let ghost load;
    }
    let observed = {
        proof_with! { Tracked(point), Tracked(&mut view), Tracked(None) => (Tracked(handoff), Ghost(load)) }
        slot.ptr.observe_link::<u8>()
    };
    proof_decl! {
        assert(observed == published.raw());
        let tracked record = life.lend(&mut reader, load, start, view@, observed);
        let tracked publication = CompactPublication::unpack_recorded(
            slots, 0, record, life.points[0], life.messages[0].unwrap(),
        );
        let tracked readable = publication.access(&slot, life.points[0], view);
        let ghost loaned = life;
        let tracked mut point = life.extract_word(0);
        let ghost start = view@;
        let ghost read;
        let ghost clear;
        let ghost loaded;
    }
    let offered = {
        proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut view)
        => (Ghost(clear), Ghost(read), Ghost(loaded)) }
        slot.take_payload()
    };
    proof_decl! {
        assert(offered == value);
        let tracked vacancy = life.take(loaned, &mut reader, (), point, clear, loaded, view@, view@);
    }
    let outcome = push(offered);
    let delivery = if outcome.is_ok() {
        proof! { life.retire(&mut reader, vacancy); }
        None
    } else {
        let returned = outcome.unwrap_err();
        proof_decl! {
            let ghost before = life;
            let tracked mut point = life.extract_word(0);
            let tracked published;
        }
        {
            proof_with! { Tracked(&mut point), Tracked(&mut view), Ghost(before.empties[0]) => Tracked(published) }
            slot.publish_payload(returned);
        }
        proof_decl! {
            let tracked record = published.pack_recorded(slots, 0, point);
            life.republish(before, &mut reader, record, point, published.raw(),
                published.receipt(), published.staged_view(), view@);
            let ghost start = view@;
            let tracked point = life.points.tracked_borrow(0);
            let tracked handoff;
            let ghost load;
        }
        let observed = {
            proof_with! { Tracked(point), Tracked(&mut view), Tracked(None) => (Tracked(handoff), Ghost(load)) }
            slot.ptr.observe_link::<u8>()
        };
        proof_decl! {
            assert(observed == published.raw());
            let tracked record = life.lend(&mut reader, load, start, view@, observed);
            let tracked publication = CompactPublication::unpack_recorded(
                slots, 0, record, life.points[0], life.messages[0].unwrap(),
            );
            let tracked readable = publication.access(&slot, life.points[0], view);
            let ghost loaned = life;
            let tracked mut point = life.extract_word(0);
            let ghost start = view@;
            let ghost read;
            let ghost clear;
            let ghost loaded;
        }
        let delivered = {
            proof_with! { Tracked(readable), Tracked(&mut point), Tracked(&mut view)
            => (Ghost(clear), Ghost(read), Ghost(loaded)) }
            slot.take_payload()
        };
        proof_decl! {
            assert(outcome == Err(delivered));
            let tracked vacancy = life.take(loaned, &mut reader, (), point, clear, loaded, view@, view@);
        }
        proof! { life.retire(&mut reader, vacancy); }
        Some(delivered)
    };
    proof_with! { |= Ghost(outcome) }
    delivery
}
