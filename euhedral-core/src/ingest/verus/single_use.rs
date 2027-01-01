// verus: proven
//! A retained frame can be requested through a published execution terminal.

use super::downstream_publication::{Finish, Notice, Post, Publication, Writer, order};
use super::generic_defaults::forward;
use super::slot::{Cursor, Outcome, Slot, fired};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {

proof fn stopped_pull_then_request<T, R>(
    frame: T, demand: u64, slot: &Slot<T>, cursor: &&mut Tracked<Cursor>, retry: &&mut Tracked<Cursor>,
    test: impl FnOnce(T) -> (T, bool), consume: impl FnOnce(T),
    lookup: impl FnOnce() -> Option<R>, push: impl FnOnce(R, T), run: impl Fn(T),
    complete: impl Fn(), dispose: impl Fn(T, bool), fire: impl Fn(),
    pulled: Outcome<u64>, pushed: Outcome<bool>,
    receiver: R, publication: &Publication, writer: Writer, rank: order::Rank,
    installing: &&mut ViewSeen, finishing: &&mut ViewSeen,
    reading: &&mut ViewSeen,
    tracked observed: (bool, (Ghost<(AtomicPointsTo<bool>, LoadData, Option<(nat, ThreadView)>)>,
        Tracked<Option<order::Stamp>>)),
    tracked posted: (bool, (Ghost<Post>, Tracked<Option<Notice>>, Tracked<order::Stamp>)),
    finished: (Option<bool>, (Ghost<Finish>, Tracked<Option<Notice>>, Tracked<Option<order::Stamp>>)),
)
    requires
        demand > 0,
        call_ensures(Slot::new, (frame, Ghost(true)), (*slot, mut_ref_current(*cursor))),
        test.requires((frame,)), consume.requires((frame,)),
        forall|out: (T, bool)| #[trigger] test.ensures((frame,), out) ==> out == (frame, true),
        complete.requires(()), dispose.requires((frame, true)), dispose.requires((frame, false)), fire.requires(()),
        call_ensures(Slot::pull, (slot, *cursor, demand, test, consume, (complete, dispose, fire)), pulled),
        mut_ref_current(*retry) == mut_ref_future(*cursor),
        lookup.requires(()), observed.0,
        lookup.ensures((), None) ==> !observed.0,
        forall|r: R| #[trigger] lookup.ensures((), Some(r)) ==> r == receiver,
        push.requires((receiver, frame)), run.requires((frame,)),
        push.ensures((receiver, frame), ()) ==> call_ensures(forward, (frame, run), ()),
        call_ensures(Slot::request, (slot, *retry, demand, lookup, push, (complete, dispose, fire)), pushed),
        writer.id() == publication.writer(), writer@.is_none(),
        call_ensures(Publication::_VERUS_VERIFIED_publish, (publication, Tracked(writer), Tracked(*installing)), posted),
        call_ensures(Publication::_VERUS_VERIFIED_observe, (publication, Tracked(*reading)), observed),
        complete.ensures((), ()) ==>
            call_ensures(Publication::_VERUS_VERIFIED_finish, (publication, Tracked(*finishing)), finished),
    ensures
        mut_ref_future(*reading)@.contains(posted.1.0@.4),
        pulled.0 == 0 && pulled.1@.is_none(),
        pushed.0 && pushed.1@.is_some() && run.ensures((frame,), ()),
        complete.ensures((), ()) && fired(mut_ref_future(*retry)@) && fire.ensures((), ()),
        finished.0.is_some() && order::consistent(publication, rank, posted.1.0@, finished.1.0@)
            ==> posted.1.1@.is_some() != finished.1.1@.is_some(),
{
    assert(call_requires(Publication::_VERUS_VERIFIED_publish, (publication, Tracked(writer), Tracked(*installing))));
    assert(call_requires(Publication::_VERUS_VERIFIED_observe, (publication, Tracked(*reading))));
    order::acquired(publication, posted.1.2.borrow(), observed.1.1.borrow().tracked_borrow());
    assert(call_requires(Slot::new, (frame, Ghost(true))));
    assert(call_requires(Slot::pull, (slot, *cursor, demand, test, consume, (complete, dispose, fire))));
    assert(pulled.0 == 0);
    assert(call_requires(Slot::request, (slot, *retry, demand, lookup, push, (complete, dispose, fire))));
    assert(pushed.0 && push.ensures((receiver, frame), ()));
    assert(call_requires(forward, (frame, run)));
    assert(complete.ensures((), ()));
    if finished.0.is_some() && order::consistent(publication, rank, posted.1.0@, finished.1.0@) {
        order::notification_owner(publication, rank, writer, installing, finishing, posted, finished);
    }
}

} // verus!
