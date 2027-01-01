// verus: proven
//! SC reads see the last preceding write in one total order.

use super::{Finish, Notice, Post, Publication, Writer};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, EventKind};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub type Rank = spec_fn(Event) -> int;

pub open spec fn before(rank: Rank, first: Event, second: Event) -> bool {
    rank(first) < rank(second)
}

/// A flag begins false, has one true write, and at most one intervening clear.
pub open spec fn sample(rank: Rank, set: Event, clear: Option<Event>, read: Event, value: bool) -> bool {
    &&& rank(set) != rank(read)
    &&& clear matches Some(c) ==> rank(c) != rank(set) && rank(c) != rank(read)
    &&& value == (before(rank, set, read)
        && !(clear matches Some(c) && before(rank, set, c) && before(rank, c, read)))
}

/// Project the order onto the SC accesses to the two flags. A failed CAS reads only.
pub open spec fn consistent(rank: Rank, post: Post, finish: Finish) -> bool {
    let (set, check, observed, attempt, _) = post;
    let (closed, exchange, message) = finish;
    let swap = exchange.unwrap();
    let clear = match attempt {
        Some(c) if c.kind() is Write => Some(c),
        _ => None,
    };
    &&& exchange.is_some()
    &&& before(rank, set, check)
    &&& before(rank, closed, swap)
    &&& sample(rank, closed, None, check, observed)
    &&& sample(rank, set, clear, swap, message.is_some())
    &&& attempt matches Some(c) ==> before(rank, check, c)
        && sample(rank, set, Some(swap), c, c.kind() is Write)
}

/// Both calls returned, the receiver was installed and this finish won completion.
pub proof fn single_notification(slot: &Publication, rank: Rank, post: Post, finish: Finish,
    publisher: bool, closer: bool)
    requires
        slot.posted(post, publisher),
        slot.finished(finish, Some(closer)),
        consistent(rank, post, finish),
    ensures publisher != closer,
{
    let swap = finish.1.unwrap();
    if post.3.is_some() {
        let attempt = post.3.unwrap();
        assert((attempt.kind() is Write) == publisher);
        if publisher {
            assert(before(rank, attempt, swap) || before(rank, swap, post.0));
        }
    } else {
        assert(before(rank, post.1, finish.0));
    }
}


/// Compose the actual return values with their SC receipts.
pub proof fn notification_owner(
    slot: &Publication, rank: Rank, writer: Writer,
    attaching: &&mut ViewSeen, completing: &&mut ViewSeen,
    published: (bool, (Ghost<Post>, Tracked<Option<Notice>>)),
    finished: (Option<bool>, (Ghost<Finish>, Tracked<Option<Notice>>)),
)
    requires
        writer.id() == slot.writer(), writer@.is_none(),
        call_ensures(Publication::_VERUS_VERIFIED_publish, (slot, Tracked(writer), Tracked(*attaching)), published),
        call_ensures(Publication::_VERUS_VERIFIED_finish, (slot, Tracked(*completing)), finished),
        finished.0.is_some(),
        consistent(rank, published.1.0@, finished.1.0@),
    ensures
        published.0 != finished.0.unwrap(),
        published.1.1@.is_some() != finished.1.1@.is_some(),
        published.1.1@ matches Some(n) ==> n.id() == slot.notice(),
        finished.1.1@ matches Some(n) ==> n.id() == slot.notice(),
{
    assert(call_requires(Publication::_VERUS_VERIFIED_publish, (slot, Tracked(writer), Tracked(*attaching))));
    assert(call_requires(Publication::_VERUS_VERIFIED_finish, (slot, Tracked(*completing))));
    single_notification(slot, rank, published.1.0@, finished.1.0@, published.0, finished.0.unwrap());
}

} // verus!
