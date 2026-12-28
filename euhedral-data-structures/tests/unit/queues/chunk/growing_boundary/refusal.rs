// verus: proven
//! Exercises the slot ledger with one linear payload permission and a real weak atomic word.

use crate::queues::chunk::{EMPTY, FULL, LINK, LINK_ADDRESS};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_physical::life::{Hold, Life, LifeKey, Reader};
use crate::queues::verus::growing_physical::parts::{LifeContext, LifeParts, SharedLife};
use crate::queues::verus::growing_physical::tickets::empty_tickets;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, PAtomicWeakPtr, PAtomicWeakU8, group_view_history,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};
use std::ptr;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_thread_view_axioms, group_view_history};

type Payload = ViewAt<GhostVarAuth<Option<*mut u8>>>;
type PayloadLife = Life<Payload, Payload, *mut u8>;

spec fn payload_records(cell: Loc)
    -> spec_fn(usize, Payload, AtomicPointsTo<*mut u8>, FrontMessage<*mut u8>) -> bool {
    |index: usize, record: Payload, _, message: FrontMessage<*mut u8>|
        index == 0 && record.value().id() == cell && record.value()@ == Some(message.word) && message.message.contains(record.thread_view())
}

type Parts = LifeParts<Payload, Payload, *mut u8>;
type Observation = GhostVarAuth<Option<FrontMessage<*mut u8>>>;
type SharedKey = LifeContext<Payload, Payload, *mut u8, Observation>;
type SharedState = (Parts, Observation);

fn refusal_preserves_the_sink_return(first: *mut u8, second: *mut u8, link: *mut u8, outcome: Result<(), *mut u8>)
    requires link.addr() == LINK_ADDRESS, first.addr() > 1, second.addr() > 1, first.addr() != second.addr(),
        outcome matches Err(returned) && returned.addr() > 1,
{
    let empty = ptr::null_mut::<u8>();
    let (word, Tracked(point), Tracked(mut view), Ghost(empty_stamp)) =
        PAtomicWeakPtr::new(empty);
    let ghost created = view@;
    let tracked (vacancy, mut payload) = GhostVarAuth::new(None::<*mut u8>);
    let tracked (vacancy, mut view) = ViewAt::new_incl(vacancy, view);
    let tracked (tickets, next) = empty_tickets(0);
    let ghost initial_view = view@;
    proof { point.covers_initial(empty_stamp, empty, created, initial_view); }
    let tracked (auth, mut reader) = GhostVarAuth::new(
        Reader { consumed: 0, floor: initial_view, hold: Hold::Free, taken: None::<Payload>, lent: None::<Payload> },
    );
    let ghost payload_id = payload.id();
    let ghost key = LifeKey {
        cells: seq![word.loc()], first: 0, initial: initial_view, registry: tickets.id(),
        reader: reader.id(), empty: ptr::null_mut(), full: |v: *mut u8| v.addr() > 1, link,
        vacant: |i: usize, e: Payload, seen: ThreadView| seen.contains(e.thread_view()) && i == 0 && e.value().id() == payload_id && e.value()@.is_none(),
        records: payload_records(payload_id),
        link_records: |_, _, _, _| false,
    };
    let tracked mut vacant = Map::tracked_empty();
    let tracked mut points = Map::tracked_empty();
    proof {
        vacant.tracked_insert(0usize, vacancy);
        points.tracked_insert(0usize, point);
    }
    let ghost empties = Map::empty().insert(0usize, empty_stamp);
    let tracked mut life = Life::begin(key, tickets.clone(), next, auth, vacant, points, empties);
    proof { life.first_round_seen(); }
    let tracked (right, vacant) = life.claim(view@);
    let tracked mut permission = vacant.into_inner(view);
    assert(permission@ == None::<*mut u8>);
    assert(key.index(right.position) == 0);
    proof { permission.update(&mut payload, Some(first)); }
    let tracked (permission, mut view) = ViewAt::new_incl(permission, view);
    proof { life.slot_words(0); }
    let tracked (publication, mut latest) = GhostVarAuth::new(life.messages[0]);
    let ghost observer = latest.id();
    let ghost context = (key, tickets, |ledger: PayloadLife, record: Observation|
        ledger.frozen.is_none() && record.id() == observer && record@ == ledger.messages[0]);
    let tracked shared = ObjectiveInvariant::<SharedKey, SharedState, SharedLife>::new(
        context, life.share(context, publication), 0,
    );
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost claimed = life;
        let tracked mut slot = life.extract_word(0);
        let ghost start = view@;
        let Ghost(store) = word.store(first, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
        proof { life.publish(claimed, right, permission, slot, first, store, start, view@); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });

    let tracked record;
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost start = view@;
        let tracked slot = life.points.tracked_borrow(0);
        let (observed, Ghost(load)) = word.load(Ordering::Acquire, Tracked(&mut view), Tracked(slot));
        proof {
            assert(start.contains(life.floor));
            assert(observed == first);
        }
        proof { record = life.lend(&mut reader, load, start, view@, observed); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });

    let tracked mut permission = record.into_inner(view);
    assert(permission@ == Some(first));
    let ghost offered = permission@.unwrap();
    assert(offered == first);
    proof { permission.update(&mut payload, None); }
    let tracked (permission, mut view) = ViewAt::new_incl(permission, view);
    let tracked vacant;
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost loaned = life;
        let tracked mut slot = life.extract_word(0);
        let ghost start = view@;
        let Ghost(clear) = word.store(empty, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut slot));
        proof { vacant = life.take(loaned, &mut reader, permission, slot, clear, start, view@, view@); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });

    let tracked mut permission = vacant.into_inner(view);
    assert(permission@ == None::<*mut u8>);

    let returned = match outcome {
        Err(item) => item,
        Ok(()) => return,
    };
    proof { permission.update(&mut payload, Some(returned)); }
    let tracked (permission, mut view) = ViewAt::new_incl(permission, view);
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost taken = life;
        let tracked mut slot = life.extract_word(0);
        let ghost start = view@;
        let Ghost(store) = word.store(returned, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
        proof { life.republish(taken, &mut reader, permission, slot, returned, store, start, view@); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });

    let tracked record;
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost start = view@;
        let tracked slot = life.points.tracked_borrow(0);
        let (observed, Ghost(load)) = word.load(Ordering::Acquire, Tracked(&mut view), Tracked(slot));
        assert(observed == returned);
        proof { record = life.lend(&mut reader, load, start, view@, observed); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });

    let tracked mut permission = record.into_inner(view);
    assert(permission@ == Some(returned));
    let ghost delivered = permission@.unwrap();
    assert(outcome == Err(delivered));
    assert(outcome == Err(offered) ==> delivered == first);
    proof { permission.update(&mut payload, None); }
    let tracked (permission, mut view) = ViewAt::new_incl(permission, view);
    let tracked held;
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut publication) = PayloadLife::open_shared(context, state, tickets.clone());
        proof {
            life.slot_words(0);
            publication.agree(&latest);
            life.agree_reader(&reader);
        }
        let ghost loaned = life;
        let tracked mut slot = life.extract_word(0);
        let ghost start = view@;
        let Ghost(clear) = word.store(empty, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut slot));
        proof { held = life.take(loaned, &mut reader, permission, slot, clear, start, view@, view@); }
        proof {
            publication.update(&mut latest, life.messages[0]);
            state = life.share(context, publication);
        }
    });
    let tracked (mut life, _) = PayloadLife::open_shared(context, shared.into_inner(), tickets);
    proof {
        life.agree_reader(&reader);
        assert(life.floor == view@);
        assert(life.end == 1);
        life.retire(&mut reader, held);
        assert(life.next_seen() == view@);
    }

    proof { life.next_slot_is_vacant(); }
    let tracked (right, vacant) = life.claim(view@);
    let tracked mut permission = vacant.into_inner(view);
    assert(permission@ == None::<*mut u8>);
    proof { permission.update(&mut payload, Some(second)); }
    let tracked (permission, mut view) = ViewAt::new_incl(permission, view);
    let ghost claimed = life;
    let tracked mut slot = life.extract_word(0);
    let ghost start = view@;
    let Ghost(store) = word.store(second, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
    proof {
        life.publish(claimed, right, permission, slot, second, store, start, view@);
        assert(life.message(1).unwrap().word == second);
    }
}

fn tagged_link_transfers_the_frozen_position() {
    let (word, Tracked(point), Tracked(mut view), Ghost(empty_stamp)) = PAtomicWeakU8::new(EMPTY);
    proof { point.covers_initial(empty_stamp, EMPTY, view@, view@); }
    let tracked (tickets, next) = empty_tickets(0);
    let ghost initial = view@;
    let tracked (auth, reader) = GhostVarAuth::new(
        Reader { consumed: 0, floor: initial, hold: Hold::Free, taken: None::<()>, lent: None::<()> },
    );
    let ghost key = LifeKey {
        cells: seq![word.loc()], first: 0, initial, registry: tickets.id(), reader: reader.id(),
        empty: EMPTY, full: |v: u8| v == FULL, link: LINK,
        vacant: |i: usize, _: (), _| i == 0,
        records: |_, _: (), _, message: FrontMessage<u8>| message.word == FULL,
        link_records: |i: usize, _: (), _, message: FrontMessage<u8>| i == 0 && message.word == LINK,
    };
    let tracked mut vacant = Map::tracked_empty();
    let tracked mut points = Map::tracked_empty();
    proof {
        vacant.tracked_insert(0usize, ());
        points.tracked_insert(0usize, point);
    }
    let ghost empties = Map::empty().insert(0usize, empty_stamp);
    let tracked mut life = Life::begin(key, tickets, next, auth, vacant, points, empties);
    proof { life.first_round_seen(); }
    let tracked (right, vacant) = life.claim(view@);
    let tracked frozen = life.freeze(right);
    let ghost before = life;
    let tracked mut slot = life.extract_word(0);
    let ghost start = view@;
    let Ghost(store) = word.store(LINK, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
    proof {
        life.link(before, frozen, vacant, slot, LINK, store, start, view@);
        assert(life.marks[0]@.granted == initial);
        assert(life.marks[0]@.seen == initial);
    }
    let ghost start = view@;
    let tracked slot = life.points.tracked_borrow(0);
    let (observed, Ghost(load)) = word.load(Ordering::Acquire, Tracked(&mut view), Tracked(slot));
    assert(observed == LINK);
    let tracked handoff = life.read_link(&reader, load, start, view@, observed);
    assert(handoff.position == 0);
    assert(handoff.stamp == store.timestamp);
}

type Item = GhostVarAuth<int>;
type TaggedLife = Life<Item, (), u8>;
type Progress = GhostVarAuth<int>;
type TaggedContext = LifeContext<Item, (), u8, Progress>;
type TaggedState = (LifeParts<Item, (), u8>, Progress);

fn producers_preserve_the_outstanding_loan() {
    let (front, Tracked(p0), Tracked(v0), Ghost(t0)) = PAtomicWeakU8::new(EMPTY);
    let (back, Tracked(p1), Tracked(v1), Ghost(t1)) = PAtomicWeakU8::new(EMPTY);
    let (last, Tracked(p2), Tracked(v2), Ghost(t2)) = PAtomicWeakU8::new(EMPTY);
    let tracked mut view = v0.join(v1).join(v2);
    let ghost initial = view@;
    proof {
        p0.get_timestamp_monotonic(initial, v0@);
        p1.get_timestamp_monotonic(initial, v1@);
        p2.get_timestamp_monotonic(initial, v2@);
        p0.covers_initial(t0, EMPTY, v0@, initial);
        p1.covers_initial(t1, EMPTY, v1@, initial);
        p2.covers_initial(t2, EMPTY, v2@, initial);
    }
    let tracked (tickets, next) = empty_tickets(0);
    let tracked (auth, mut reader) = GhostVarAuth::new(
        Reader { consumed: 0, floor: initial, hold: Hold::Free, taken: None::<()>, lent: None::<Item> },
    );
    let ghost key = LifeKey {
        cells: seq![front.loc(), back.loc(), last.loc()], first: 0, initial, registry: tickets.id(), reader: reader.id(),
        empty: EMPTY, full: |v: u8| v == FULL, link: LINK,
        vacant: |_, _: (), _| true,
        records: |_, _: Item, _, message: FrontMessage<u8>| message.word == FULL,
        link_records: |_, _: Item, _, message: FrontMessage<u8>| message.word == LINK,
    };
    let tracked mut vacant = Map::tracked_empty();
    let tracked mut points = Map::tracked_empty();
    proof {
        vacant.tracked_insert(0usize, ());
        vacant.tracked_insert(1usize, ());
        vacant.tracked_insert(2usize, ());
        points.tracked_insert(0usize, p0);
        points.tracked_insert(1usize, p1);
        points.tracked_insert(2usize, p2);
    }
    let ghost empties = Map::empty().insert(0usize, t0).insert(1usize, t1).insert(2usize, t2);
    let tracked mut life = Life::begin(key, tickets.clone(), next, auth, vacant, points, empties);
    proof { life.first_round_seen(); }
    let tracked (right, _) = life.claim(view@);
    let tracked (item, _) = GhostVarAuth::new(10int);
    let ghost claimed = life;
    let tracked mut slot = life.extract_word(0);
    let ghost start = view@;
    let Ghost(store) = front.store(FULL, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
    proof { life.publish(claimed, right, item, slot, FULL, store, start, view@); }
    let ghost start = view@;
    let tracked point = life.points.tracked_borrow(0);
    let (observed, Ghost(load)) = front.load(Ordering::Acquire, Tracked(&mut view), Tracked(point));
    let tracked record = life.lend(&mut reader, load, start, view@, observed);
    let ghost loan = life.reader@;
    assert(loan.lent == Some(item));

    // Only the outer invariant identifies the consumer's loan during the producer steps.
    let tracked (progress, mut end) = GhostVarAuth::new(1int);
    let ghost counter = end.id();
    let ghost context = (key, tickets, |ledger: TaggedLife, progress: Progress|
        ledger.reader@ == loan && progress.id() == counter && progress@ == ledger.end
            && (ledger.end < 3 ==> ledger.frozen.is_none()));
    let tracked shared = ObjectiveInvariant::<TaggedContext, TaggedState, SharedLife>::new(
        context, life.share(context, progress), 0,
    );
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut progress) = TaggedLife::open_shared(context, state, tickets.clone());
        proof { progress.agree(&end); life.first_round_seen(); }
        let tracked (right, _) = life.claim(view@);
        assert(life.reader@ == loan);
        let tracked (next, _) = GhostVarAuth::new(11int);
        let ghost claimed = life;
        let tracked mut slot = life.extract_word(1);
        let ghost start = view@;
        let Ghost(store) = back.store(FULL, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
        proof {
            life.publish(claimed, right, next, slot, FULL, store, start, view@);
            progress.update(&mut end, life.end);
            state = life.share(context, progress);
        }
    });
    open_atomic_invariant!(shared.inner() => state => {
        let tracked (mut life, mut progress) = TaggedLife::open_shared(context, state, tickets.clone());
        proof { progress.agree(&end); life.first_round_seen(); }
        let tracked (right, _) = life.claim(view@);
        assert(life.reader@ == loan);
        let tracked right = life.freeze(right);
        assert(life.reader@ == loan);
        let tracked (next, _) = GhostVarAuth::new(12int);
        let ghost claimed = life;
        let tracked mut slot = life.extract_word(2);
        let ghost start = view@;
        let Ghost(store) = last.store(LINK, Ordering::Release, Tracked(&mut view), Tracked(&mut slot));
        proof {
            life.link(claimed, right, next, slot, LINK, store, start, view@);
            progress.update(&mut end, life.end);
            state = life.share(context, progress);
        }
    });
    let tracked (mut life, _) = TaggedLife::open_shared(context, shared.into_inner(), tickets);
    assert(life.reader@.lent == Some(record));
    proof { life.give_back(&mut reader, record); }
    assert(life.records[0] == item);
}

} // verus!
