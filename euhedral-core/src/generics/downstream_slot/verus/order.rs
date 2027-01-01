// verus: proven
//! SC reads see the last preceding write in one total order.

use super::{Access, Finish, Notice, Post, Posted, Publication, Writer};
pub use super::{Seal, Stamp};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, EventKind};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;

verus! {

pub type Rank = spec_fn(Event) -> int;

pub open spec fn before(rank: Rank, first: Event, second: Event) -> bool {
    rank(first) < rank(second)
}

pub open spec fn written(event: Event) -> nat {
    match event.kind() {
        EventKind::Write { timestamp, .. } => timestamp,
        _ => 0,
    }
}

pub open spec fn source(event: Event) -> nat {
    match event.kind() {
        EventKind::Write { timestamp, .. } => (timestamp - 1) as nat,
        EventKind::Load { source, .. } => source,
        EventKind::FailedCas { source, .. } => source,
        _ => 0,
    }
}

/// A read and its source write refer to one entry in the same location's history.
pub open spec fn reads(write: Access, read: Access) -> bool {
    &&& source(read.0) == written(write.0)
    &&& read.1.get(source(read.0)) == write.1.get(written(write.0))
}

/// Project the SC order onto one read and the other live-flag writes.
pub open spec fn sample(rank: Rank, start: nat, set: Access, clear: Option<Access>, read: Access) -> bool {
    &&& rank(set.0) != rank(read.0)
    &&& clear matches Some(c) ==> rank(c.0) != rank(set.0) && rank(c.0) != rank(read.0)
    &&& if before(rank, set.0, read.0) {
        if clear matches Some(c) && before(rank, set.0, c.0) && before(rank, c.0, read.0) {
            reads(clear.unwrap(), read)
        } else {
            reads(set, read)
        }
    } else if clear matches Some(c) && before(rank, c.0, read.0) {
        reads(clear.unwrap(), read)
    } else {
        source(read.0) == start
    }
}

pub open spec fn consistent(slot: &Publication, rank: Rank, post: Post, finish: Finish) -> bool {
    let (set, check, _, attempt, _) = post;
    let (closed, exchange, _) = finish;
    let swap = exchange.unwrap();
    let clear = match attempt {
        Some(c) if c.0.kind() is Write => Some(c),
        _ => None,
    };
    &&& exchange.is_some()
    &&& before(rank, set.0, check)
    &&& before(rank, closed, swap.0)
    &&& rank(closed) != rank(check)
    &&& source(check) == (if before(rank, closed, check) { written(closed) } else { slot.completion_start() })
    &&& sample(rank, slot.live_start(), set, clear, swap)
    &&& attempt matches Some(c) ==> before(rank, check, c.0)
        && sample(rank, slot.live_start(), set, Some(swap), c)
}

/// Both calls returned, the receiver was installed and this finish won completion.
pub proof fn single_notification(slot: &Publication, rank: Rank, post: Post, finish: Finish,
    publisher: bool, closer: bool)
    requires
        slot.posted(post, publisher),
        slot.finished(finish, Some(closer)),
        consistent(slot, rank, post, finish),
    ensures publisher != closer,
{
    let swap = finish.1.unwrap();
    if post.3.is_some() {
        let attempt = post.3.unwrap();
        assert((attempt.0.kind() is Write) == publisher);
        if publisher {
            assert(before(rank, attempt.0, swap.0) || before(rank, swap.0, post.0.0));
        }
    } else {
        assert(before(rank, post.1, finish.0));
    }
}

pub open spec fn seal(posted: Posted) -> Seal {
    match posted {
        Some((t, v)) => Seal::Published(t, v),
        None => Seal::Fresh,
    }
}

pub(super) proof fn fresh() -> (tracked stamp: Stamp)
    ensures stamp.value() == Seal::Fresh,
{
    Stamp::alloc(Seal::Fresh)
}

pub proof fn copy(tracked stamp: &Stamp) -> (tracked receipt: Stamp)
    requires stamp.value() is Published,
    ensures receipt.loc() == stamp.loc(), receipt.value() == stamp.value(),
{
    stamp.duplicate_previous(stamp.value())
}

pub(super) proof fn publish(tracked stamp: &mut Stamp, t: nat, view: ThreadView) -> (tracked receipt: Stamp)
    requires old(stamp).value() == Seal::Fresh,
    ensures
        final(stamp).loc() == old(stamp).loc(), final(stamp).value() == Seal::Published(t, view),
        receipt.loc() == old(stamp).loc(), receipt.value() == Seal::Published(t, view),
{
    let a = Seal::Fresh;
    let b = Seal::Published(t, view);
    assert forall|c: Option<Seal>| #[trigger] Option::<Seal>::op(Some(a), c).valid()
        implies Option::<Seal>::op(Some(b), c).valid() by {
        assert(c.is_none());
    }
    *stamp = stamp.extract().update(b);
    copy(stamp)
}

/// A successful reader and the publisher agree on the timestamp and the entire release view.
pub proof fn acquired(slot: &Publication, tracked sent: &Stamp, tracked got: &Stamp)
    requires sent.loc() == slot.publication(), got.loc() == slot.publication(),
    ensures sent.value() == got.value(),
{
    sent.join_shared(got).validate();
}

/// Compose the actual return values with their SC receipts.
pub proof fn notification_owner(
    slot: &Publication, rank: Rank, writer: Writer,
    attaching: &&mut ViewSeen, completing: &&mut ViewSeen,
    published: (bool, (Ghost<Post>, Tracked<Option<Notice>>, Tracked<Stamp>)),
    finished: (Option<bool>, (Ghost<Finish>, Tracked<Option<Notice>>, Tracked<Option<Stamp>>)),
)
    requires
        writer.id() == slot.writer(), writer@.is_none(),
        call_ensures(Publication::_VERUS_VERIFIED_publish, (slot, Tracked(writer), Tracked(*attaching)), published),
        call_ensures(Publication::_VERUS_VERIFIED_finish, (slot, Tracked(*completing)), finished),
        finished.0.is_some(),
        consistent(slot, rank, published.1.0@, finished.1.0@),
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
