// verus: proven
//! The epoch a producer reads after its tail read covers that tail write and is within one
//! window of it.
//!
//! Every unfrozen tail write names an epoch write that authorized it: that epoch's logical
//! position is at least the tail write's, and the tail write's message carries a view that has
//! seen the epoch write. A producer that acquires a tail write and then loads the epoch reads
//! that authorizing epoch write or a later one. Every epoch write sits at most one window
//! above the latest tail write. A latest tail write therefore sees an epoch in
//! `[tail, tail + window]`.

use crate::queues::sp_access::verus::TicketEvidence;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, UpdateData, group_view_history, load_acquire, load_timestamp_in_view,
    store_insert_history, update_success,
};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

use super::{MpEpochHistory, MpTailHistory};
use crate::queues::queue_utils::RESIZING;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

broadcast use group_view_history;

/// A view has seen the epoch write at stamp `c` or a later one.
pub(in crate::queues) open spec fn seen_by(point: AtomicPointsTo<i64>, view: ThreadView, c: nat) -> bool {
    point.get_timestamp(view) matches Some(seen) && c <= seen
}

/// No tail write above `s` carries the resizing bit.
pub(in crate::queues) closed spec fn all_unfrozen_after(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, s: nat,
) -> bool {
    forall |t: nat| #![trigger tails.positions().contains_key(t)]
        s < t && tails.positions().contains_key(t) ==> tail.hist().value(t) & RESIZING == 0
}

/// No epoch write has a smaller stamp than `e`.
pub(in crate::queues) closed spec fn first_install(epochs: MpEpochHistory, e: nat) -> bool {
    forall |x: nat| #![trigger epochs.positions().contains_key(x)]
        epochs.positions().contains_key(x) ==> e <= x
}

/// No epoch write sits right below `e`: the write is an install, or the first one.
pub(in crate::queues) closed spec fn gap_before(epochs: MpEpochHistory, e: nat) -> bool {
    e == 0 || !epochs.positions().contains_key((e - 1) as nat)
}

/// An install in the sense the tail writes track: the latest one, or one with no write right
/// below it.
pub(in crate::queues) closed spec fn install_stamp(epochs: MpEpochHistory, e: nat) -> bool {
    gap_before(epochs, e) || e == epochs.installed()
}

/// What every tail write has seen of the installs.
///
/// The first epoch write is seen by every tail write. A later install `e` sits one window
/// above the logical tail the resizer froze, so its frozen tail write is at one above
/// `epochs.positions()[e] - window`, and every tail write above that frozen write has seen `e`.
pub(in crate::queues) closed spec fn installs_seen(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int,
) -> bool {
    &&& forall |e: nat, s: nat| #![trigger epochs.positions().contains_key(e), tails.positions().contains_key(s)]
        epochs.positions().contains_key(e) && first_install(epochs, e) && tails.positions().contains_key(s)
            ==> seen_by(epoch, tail.hist().thread_view(s), e)
    &&& forall |e: nat, s: nat| #![trigger epochs.positions().contains_key(e), tails.positions().contains_key(s)]
        epochs.positions().contains_key(e) && install_stamp(epochs, e) && !first_install(epochs, e)
        && tails.positions().contains_key(s)
        && tails.positions()[s] > epochs.positions()[e] - window + 1
            ==> seen_by(epoch, tail.hist().thread_view(s), e)
    &&& forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && install_stamp(epochs, e) && !first_install(epochs, e)
            ==> exists |f: nat| #![trigger tails.positions()[f]]
                tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
                && tails.positions()[f] == epochs.positions()[e] - window + 1
}

/// A view has seen the first epoch write and every install.
pub(in crate::queues) closed spec fn sees_all_installs(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView,
) -> bool {
    forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && (first_install(epochs, e) || install_stamp(epochs, e))
            ==> seen_by(epoch, view, e)
}

/// The tail and epoch histories agree on credit.
///
/// The upper bound is the head floor: an epoch is a sampled head plus the window, or a new
/// chunk's first tail plus the window, and a sampled head is never ahead of the tail.
pub(in crate::queues) closed spec fn coherent(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int,
) -> bool {
    &&& forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
            ==> exists |c: nat| #![trigger epochs.positions()[c]]
                epochs.positions().contains_key(c)
                && tails.positions()[s] <= epochs.positions()[c]
                && seen_by(epoch, tail.hist().thread_view(s), c)
    &&& forall |e: nat| #![trigger epochs.positions()[e]]
        epochs.positions().contains_key(e)
            ==> epochs.positions()[e] <= tails.positions()[tails.tip()] + window
    &&& forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
            ==> tails.positions()[s] % 2 == 0
    &&& forall |e: nat| #![trigger epochs.positions()[e]]
        epochs.positions().contains_key(e) ==> epochs.positions()[e] % 2 == 0
    // A tail write of the current open stretch (unfrozen, with no frozen write above it) carries
    // a view that has seen the latest install: the reopening store publishes the installer's
    // view, and every claim or freeze after it takes over the view of the write it read.
    &&& forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
        && all_unfrozen_after(tails, tail, s)
            ==> seen_by(epoch, tail.hist().thread_view(s), epochs.installed())
    &&& installs_seen(tails, tail, epochs, epoch, window)
}

/// A view that has seen a tail write of the current open stretch has seen the latest install.
pub(in crate::queues) proof fn open_stretch_sees_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, s: nat, view: ThreadView,
)
    requires
        coherent(tails, tail, epochs, epoch, window),
        tails.positions().contains_key(s), tail.hist().value(s) & RESIZING == 0,
        all_unfrozen_after(tails, tail, s), view.contains(tail.hist().thread_view(s)),
    ensures epochs.sees_install(epoch, view),
{
    epoch.get_timestamp_monotonic(view, tail.hist().thread_view(s));
}

/// The latest tail write, when unfrozen, is in the open stretch.
pub(in crate::queues) proof fn tip_sees_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, view: ThreadView,
)
    requires
        tails.valid(tail), coherent(tails, tail, epochs, epoch, window),
        tail.hist().value(tails.tip()) & RESIZING == 0,
        view.contains(tail.hist().thread_view(tails.tip())),
    ensures epochs.sees_install(epoch, view),
{
    tails.positions_cover(tail);
    assert forall |t: nat| #![trigger tails.positions().contains_key(t)]
        tails.tip() < t && tails.positions().contains_key(t)
        implies tail.hist().value(t) & RESIZING == 0 by {
        assert(tail.hist().contains_timestamp(t));
    };
    assert(all_unfrozen_after(tails, tail, tails.tip()));
    open_stretch_sees_install(tails, tail, epochs, epoch, window, tails.tip(), view);
}

/// The latest tail write, when unfrozen, has seen every install.
pub(in crate::queues) proof fn unfrozen_tip_sees_all(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, view: ThreadView,
)
    requires
        tails.valid(tail), coherent(tails, tail, epochs, epoch, window),
        tail.hist().value(tails.tip()) & RESIZING == 0,
        view.contains(tail.hist().thread_view(tails.tip())),
    ensures sees_all_installs(epochs, epoch, view),
{
    tails.positions_cover(tail);
    let t = tails.tip();
    assert(tails.positions().contains_key(t));
    assert forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && (first_install(epochs, e) || install_stamp(epochs, e))
        implies seen_by(epoch, view, e)
    by {
        epoch.get_timestamp_monotonic(view, tail.hist().thread_view(t));
        if first_install(epochs, e) {
            assert(seen_by(epoch, tail.hist().thread_view(t), e));
        } else {
            let f = choose |f: nat| #![trigger tails.positions()[f]]
                tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
                && tails.positions()[f] == epochs.positions()[e] - window + 1;
            assert(tail.hist().contains_timestamp(f));
            assert(f <= t);
            assert(f != t);
            assert(tails.positions()[f] < tails.positions()[t]);
            assert(seen_by(epoch, tail.hist().thread_view(t), e));
        }
    };
}

/// An unfrozen tail write names the epoch write that authorized it, and has seen it.
pub(in crate::queues) proof fn tail_write_credit(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, s: nat,
) -> (credit: nat)
    requires
        coherent(tails, tail, epochs, epoch, window),
        tails.positions().contains_key(s), tail.hist().value(s) & RESIZING == 0,
    ensures
        epochs.positions().contains_key(credit),
        tails.positions()[s] <= epochs.positions()[credit],
        seen_by(epoch, tail.hist().thread_view(s), credit),
{
    choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[s] <= epochs.positions()[c]
        && seen_by(epoch, tail.hist().thread_view(s), c)
}

/// The install that closes a free place: the first epoch write above `read` that has no
/// write right below it.
pub(in crate::queues) proof fn install_above_free(
    epochs: MpEpochHistory, read: nat, later: nat,
) -> (install: nat)
    requires
        epochs.positions().contains_key(read), !epochs.positions().contains_key(read + 1),
        read < later, epochs.positions().contains_key(later),
    ensures
        read < install <= later, epochs.positions().contains_key(install),
        gap_before(epochs, install), install_stamp(epochs, install), !first_install(epochs, install),
    decreases later - read,
{
    assert(later != read + 1);
    if !epochs.positions().contains_key((later - 1) as nat) {
        assert(!first_install(epochs, later));
        later
    } else {
        install_above_free(epochs, read, (later - 1) as nat)
    }
}

/// A delayed epoch write into a free place below `later` sits below an install, and every
/// unfrozen tail write above the logical tail of that install has seen it.
pub(in crate::queues) proof fn renewal_sees_install(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, read: nat, later: nat,
) -> (install: nat)
    requires
        tails.valid(tail), coherent(tails, tail, epochs, epoch, window),
        epochs.positions().contains_key(read), !epochs.positions().contains_key(read + 1),
        read < later, epochs.positions().contains_key(later),
    ensures
        read < install <= later, epochs.positions().contains_key(install),
        forall |s: nat| #![trigger tails.positions().contains_key(s)]
            tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
            && tails.positions()[s] > epochs.positions()[install] - window
                ==> seen_by(epoch, tail.hist().thread_view(s), install),
{
    let install = install_above_free(epochs, read, later);
    let f = choose |f: nat| #![trigger tails.positions()[f]]
        tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
        && tails.positions()[f] == epochs.positions()[install] - window + 1;
    tails.positions_cover(tail);
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
        && tails.positions()[s] > epochs.positions()[install] - window
        implies seen_by(epoch, tail.hist().thread_view(s), install)
    by {
        assert(s != f);
        if s < f {
            assert(tails.positions()[s] < tails.positions()[f]);
        }
        assert(tails.positions()[s] > epochs.positions()[install] - window + 1);
    };
    install
}

/// A view that has seen the latest install has seen every install.
pub(in crate::queues) proof fn latest_install_sees_all(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView, credit: nat,
)
    requires
        epochs.valid(epoch), epochs.positions().contains_key(credit), epochs.installed() <= credit,
        seen_by(epoch, view, credit),
    ensures sees_all_installs(epochs, epoch, view),
{
    epochs.positions_cover(epoch);
    assert forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && (first_install(epochs, e) || install_stamp(epochs, e))
        implies seen_by(epoch, view, e)
    by {
        if first_install(epochs, e) {
            assert(e <= credit);
        } else if e == epochs.installed() {
        } else {
            assert(gap_before(epochs, e));
            assert(epoch.hist().contains_timestamp(e));
            assert(e <= epochs.tip());
            if epochs.installed() < e {
                assert(epoch.hist().contains_timestamp((e - 1) as nat));
                assert(epochs.positions().contains_key((e - 1) as nat));
            }
            assert(e <= epochs.installed());
        }
    };
}

/// A tail write whose view has seen every install keeps the install facts.
pub(in crate::queues) proof fn installs_seen_after_tail_write(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, after_tails: MpTailHistory,
    after: AtomicPointsTo<i64>, write: nat, position: int, message: ThreadView,
)
    requires
        installs_seen(tails, tail, epochs, epoch, window),
        after_tails.positions() == tails.positions().insert(write, position),
        !tails.positions().contains_key(write),
        after.hist().thread_view(write) == message,
        forall |s: nat| #![trigger tails.positions().contains_key(s)]
            tails.positions().contains_key(s) ==> {
                &&& after.hist().thread_view(s) == tail.hist().thread_view(s)
                &&& after.hist().value(s) == tail.hist().value(s)
            },
        sees_all_installs(epochs, epoch, message),
    ensures installs_seen(after_tails, after, epochs, epoch, window),
{
    assert forall |e: nat, s: nat| #![trigger epochs.positions().contains_key(e), after_tails.positions().contains_key(s)]
        epochs.positions().contains_key(e) && first_install(epochs, e)
        && after_tails.positions().contains_key(s)
        implies seen_by(epoch, after.hist().thread_view(s), e)
    by {
        if s != write {
            assert(tails.positions().contains_key(s));
        } else {
            assert(seen_by(epoch, message, e));
        }
    };
    assert forall |e: nat, s: nat| #![trigger epochs.positions().contains_key(e), after_tails.positions().contains_key(s)]
        epochs.positions().contains_key(e) && install_stamp(epochs, e) && !first_install(epochs, e)
        && after_tails.positions().contains_key(s)
        && after_tails.positions()[s] > epochs.positions()[e] - window + 1
        implies seen_by(epoch, after.hist().thread_view(s), e)
    by {
        if s != write {
            assert(tails.positions().contains_key(s));
        } else {
            assert(seen_by(epoch, message, e));
        }
    };
    assert forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && install_stamp(epochs, e) && !first_install(epochs, e)
        implies exists |f: nat| #![trigger after_tails.positions()[f]]
            after_tails.positions().contains_key(f) && after.hist().value(f) & RESIZING != 0
            && after_tails.positions()[f] == epochs.positions()[e] - window + 1
    by {
        let f = choose |f: nat| #![trigger tails.positions()[f]]
            tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
            && tails.positions()[f] == epochs.positions()[e] - window + 1;
        assert(tails.positions().contains_key(f));
        assert(after_tails.positions().contains_key(f));
        assert(after_tails.positions()[f] == tails.positions()[f]);
        assert(after.hist().value(f) == tail.hist().value(f));
    };
}

/// A later view has seen what an earlier one has.
pub(in crate::queues) proof fn sees_all_later(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView, later: ThreadView,
)
    requires sees_all_installs(epochs, epoch, view), later.contains(view),
    ensures sees_all_installs(epochs, epoch, later),
{
    assert forall |e: nat| #![trigger epochs.positions().contains_key(e)]
        epochs.positions().contains_key(e) && (first_install(epochs, e) || install_stamp(epochs, e))
        implies seen_by(epoch, later, e)
    by {
        epoch.get_timestamp_monotonic(later, view);
    };
}

/// The first state: one unfrozen tail write whose view has seen the one epoch write.
pub(in crate::queues) proof fn coherent_initial(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, tail_stamp: nat, epoch_stamp: nat,
)
    requires
        tails.valid(tail), epochs.valid(epoch),
        tails.tip() == tail_stamp, epochs.tip() == epoch_stamp, epochs.installed() == epoch_stamp,
        tails.positions().dom() == set![tail_stamp], epochs.positions().dom() == set![epoch_stamp],
        tail.hist().value(tail_stamp) & RESIZING == 0,
        tails.positions()[tail_stamp] % 2 == 0, epochs.positions()[epoch_stamp] % 2 == 0,
        tails.positions()[tail_stamp] <= epochs.positions()[epoch_stamp],
        epochs.positions()[epoch_stamp] <= tails.positions()[tail_stamp] + window,
        seen_by(epoch, tail.hist().thread_view(tail_stamp), epoch_stamp),
    ensures coherent(tails, tail, epochs, epoch, window),
{
    assert(first_install(epochs, epoch_stamp)) by {
        assert forall |x: nat| #![trigger epochs.positions().contains_key(x)]
            epochs.positions().contains_key(x) implies epoch_stamp <= x by {
            assert(x == epoch_stamp);
        };
    };
    assert(installs_seen(tails, tail, epochs, epoch, window)) by {
        assert forall |e: nat, s: nat| #![trigger epochs.positions().contains_key(e), tails.positions().contains_key(s)]
            epochs.positions().contains_key(e) && first_install(epochs, e)
            && tails.positions().contains_key(s)
            implies seen_by(epoch, tail.hist().thread_view(s), e)
        by {
            assert(e == epoch_stamp && s == tail_stamp);
        };
    };
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
        implies exists |c: nat| #![trigger epochs.positions()[c]]
            epochs.positions().contains_key(c)
            && tails.positions()[s] <= epochs.positions()[c]
            && seen_by(epoch, tail.hist().thread_view(s), c)
    by {
        assert(s == tail_stamp);
        assert(epochs.positions().contains_key(epoch_stamp));
    };
}

/// Every epoch position is even and at most one window above the latest tail position.
pub(in crate::queues) proof fn coherent_epoch_bounds(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, e: nat,
)
    requires coherent(tails, tail, epochs, epoch, window), epochs.positions().contains_key(e),
    ensures
        epochs.positions()[e] <= tails.positions()[tails.tip()] + window,
        epochs.positions()[e] % 2 == 0,
{
}

/// After an acquire of an unfrozen tail write, a later load of the epoch is covered by that write.
pub(in crate::queues) proof fn read_in_range(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, tail_stamp: nat, epoch_stamp: nat, mid: ThreadView, after: ThreadView,
)
    requires
        tails.valid(tail), epochs.valid(epoch), coherent(tails, tail, epochs, epoch, window),
        tail.hist().contains_timestamp(tail_stamp), tail.hist().value(tail_stamp) & RESIZING == 0,
        mid.contains(tail.hist().thread_view(tail_stamp)),
        load_timestamp_in_view(epoch, mid, after, epoch_stamp),
        epoch.hist().contains_timestamp(epoch_stamp),
    ensures
        tails.positions()[tail_stamp] <= epochs.positions()[epoch_stamp],
        tail.hist().is_max_timestamp(tail_stamp)
            ==> epochs.positions()[epoch_stamp] <= tails.positions()[tail_stamp] + window,
{
    tails.positions_cover(tail);
    epochs.positions_cover(epoch);
    assert(tails.positions().contains_key(tail_stamp));
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[tail_stamp] <= epochs.positions()[c]
        && seen_by(epoch, tail.hist().thread_view(tail_stamp), c);
    epoch.get_timestamp_monotonic(mid, tail.hist().thread_view(tail_stamp));
    assert(c <= epoch_stamp);
    assert(epochs.positions().contains_key(epoch_stamp));
    if c < epoch_stamp {
        assert(epochs.positions()[c] <= epochs.positions()[epoch_stamp]);
    }
    if tail.hist().is_max_timestamp(tail_stamp) {
        assert(tails.tip() == tail_stamp);
    }
}

/// A claim's tail write is authorized by the epoch write its credit named.
pub(in crate::queues) proof fn unfrozen_append_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, after_tails: MpTailHistory, after: AtomicPointsTo<i64>,
    stored: i64, write: nat, message: ThreadView, position: int, credit: nat, carried: ThreadView,
)
    requires
        tails.valid(tail), epochs.valid(epoch), after_tails.valid(after),
        coherent(tails, tail, epochs, epoch, window),
        store_insert_history(tail, after, stored, write, message),
        after_tails.tip() == write, tails.tip() < write,
        after_tails.positions() == tails.positions().insert(write, position),
        stored & RESIZING == 0,
        epochs.positions().contains_key(credit), position <= epochs.positions()[credit],
        position % 2 == 0,
        message.contains(carried),
        seen_by(epoch, carried, credit),
        tail.hist().value(tails.tip()) & RESIZING == 0
            ==> message.contains(tail.hist().thread_view(tails.tip())),
        tail.hist().value(tails.tip()) & RESIZING != 0 ==> epochs.installed() <= credit,
    ensures coherent(after_tails, after, epochs, epoch, window),
{
    tails.positions_cover(tail);
    after_tails.positions_cover(after);
    assert(tail.hist().contains_timestamp(tails.tip()));
    assert(after.hist().contains_timestamp(write));
    assert(after_tails.positions().contains_key(tails.tip()));
    assert(after_tails.positions()[tails.tip()] < after_tails.positions()[write]);
    assert forall |s: nat| #![trigger after_tails.positions().contains_key(s)]
        after_tails.positions().contains_key(s) && after.hist().value(s) & RESIZING == 0
        implies exists |c: nat| #![trigger epochs.positions()[c]]
            epochs.positions().contains_key(c)
            && after_tails.positions()[s] <= epochs.positions()[c]
            && seen_by(epoch, after.hist().thread_view(s), c)
    by {
        if s == write {
            epoch.get_timestamp_monotonic(message, carried);
            assert(after.hist().thread_view(write) == message);
            assert(epochs.positions().contains_key(credit));
        } else {
            assert(tails.positions().contains_key(s));
            assert(after.hist().value(s) == tail.hist().value(s));
            assert(after.hist().thread_view(s) == tail.hist().thread_view(s));
        }
    };
    assert forall |s: nat| #![trigger after_tails.positions().contains_key(s)]
        after_tails.positions().contains_key(s) && after.hist().value(s) & RESIZING == 0
        && all_unfrozen_after(after_tails, after, s)
        implies seen_by(epoch, after.hist().thread_view(s), epochs.installed())
    by {
        if s == write {
            assert(after.hist().thread_view(write) == message);
            if tail.hist().value(tails.tip()) & RESIZING == 0 {
                assert(tails.positions().contains_key(tails.tip()));
                assert(all_unfrozen_after(tails, tail, tails.tip())) by {
                    assert forall |t: nat| #![trigger tails.positions().contains_key(t)]
                        tails.tip() < t && tails.positions().contains_key(t)
                        implies tail.hist().value(t) & RESIZING == 0 by {
                        assert(tail.hist().contains_timestamp(t));
                    };
                };
                epoch.get_timestamp_monotonic(message, tail.hist().thread_view(tails.tip()));
            } else {
                epoch.get_timestamp_monotonic(message, carried);
            }
        } else {
            assert(tails.positions().contains_key(s));
            assert(after.hist().value(s) == tail.hist().value(s));
            assert(after.hist().thread_view(s) == tail.hist().thread_view(s));
            assert(all_unfrozen_after(tails, tail, s)) by {
                assert forall |t: nat| #![trigger tails.positions().contains_key(t)]
                    s < t && tails.positions().contains_key(t)
                    implies tail.hist().value(t) & RESIZING == 0 by {
                    assert(after_tails.positions().contains_key(t));
                    assert(after.hist().value(t) == tail.hist().value(t));
                };
            };
        }
    };
    assert(!tails.positions().contains_key(write));
    assert(sees_all_installs(epochs, epoch, message)) by {
        if tail.hist().value(tails.tip()) & RESIZING == 0 {
            unfrozen_tip_sees_all(tails, tail, epochs, epoch, window, message);
        } else {
            latest_install_sees_all(epochs, epoch, carried, credit);
            sees_all_later(epochs, epoch, carried, message);
        }
    };
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) implies {
            &&& after.hist().thread_view(s) == tail.hist().thread_view(s)
            &&& after.hist().value(s) == tail.hist().value(s)
        } by {};
    installs_seen_after_tail_write(
        tails, tail, epochs, epoch, window, after_tails, after, write, position, message,
    );
}

/// No unfrozen tail position is above the latest epoch position.
pub(in crate::queues) proof fn unfrozen_below_epoch_tip(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, write: nat,
)
    requires
        tails.valid(tail), epochs.valid(epoch), coherent(tails, tail, epochs, epoch, window),
        tails.positions().contains_key(write), tail.hist().value(write) & RESIZING == 0,
    ensures tails.positions()[write] <= epochs.positions()[epochs.tip()],
{
    epochs.positions_cover(epoch);
    let c = choose |c: nat| #![trigger epochs.positions()[c]]
        epochs.positions().contains_key(c)
        && tails.positions()[write] <= epochs.positions()[c]
        && seen_by(epoch, tail.hist().thread_view(write), c);
    assert(epoch.hist().contains_timestamp(c));
}

/// A view that has seen the latest tail write has not wrapped.
pub(in crate::queues) proof fn tail_no_wrap_at_tip(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, view: ThreadView, stamp: nat,
)
    requires
        tails.valid(tail), tails.tip() == stamp,
        tail.get_timestamp(view) matches Some(floor) && stamp <= floor,
    ensures tail_no_wrap(tails, tail, view),
{
    tails.positions_cover(tail);
    assert(tails.before_recurrence(stamp));
}

/// A view that has seen the latest epoch write has not wrapped.
pub(in crate::queues) proof fn epoch_no_wrap_at_tip(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView, stamp: nat,
)
    requires
        epochs.valid(epoch), epochs.tip() == stamp,
        epoch.get_timestamp(view) matches Some(floor) && stamp <= floor,
    ensures epoch_no_wrap(epochs, epoch, view),
{
    epochs.positions_cover(epoch);
    assert(epochs.before_recurrence(stamp));
}

/// An epoch write below the tip leaves the no-wrap premise of a later view.
pub(in crate::queues) proof fn epoch_no_wrap_after_gap_write(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, after_epochs: MpEpochHistory,
    after: AtomicPointsTo<i64>, before_view: ThreadView, after_view: ThreadView,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        epochs.valid(epoch), after_epochs.valid(after), epoch_no_wrap(epochs, epoch, before_view),
        after_view.contains(before_view),
        after_epochs.positions() == epochs.positions().insert(write, position),
        after_epochs.tip() == epochs.tip(), !epochs.positions().contains_key(write),
        store_insert_history(epoch, after, stored, write, message),
    ensures epoch_no_wrap(after_epochs, after, after_view),
{
    epoch.get_timestamp_loc(after, before_view);
    epoch.get_timestamp_loc(after, after_view);
    after.get_timestamp_monotonic(after_view, before_view);
    let oldest = choose |oldest: nat| #![trigger epochs.before_recurrence(oldest)]
        epochs.before_recurrence(oldest) && match epoch.get_timestamp(before_view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    epochs.positions_cover(epoch);
    assert(epochs.positions().contains_key(oldest));
    assert(epochs.positions().contains_key(epochs.tip()));
    assert(oldest != write);
    assert(epochs.tip() != write);
    assert(after_epochs.positions().contains_key(oldest));
    assert(after_epochs.positions()[epochs.tip()] == epochs.positions()[epochs.tip()]);
    assert(after_epochs.before_recurrence(oldest));
}

/// A freeze write needs no authorization: producers never claim from a frozen value.
pub(in crate::queues) proof fn frozen_append_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, after_tails: MpTailHistory, after: AtomicPointsTo<i64>,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        tails.valid(tail), after_tails.valid(after), coherent(tails, tail, epochs, epoch, window),
        store_insert_history(tail, after, stored, write, message),
        after_tails.tip() == write, tails.tip() < write,
        after_tails.positions() == tails.positions().insert(write, position),
        stored & RESIZING != 0,
        tail.hist().value(tails.tip()) & RESIZING == 0,
        message.contains(tail.hist().thread_view(tails.tip())),
    ensures coherent(after_tails, after, epochs, epoch, window),
{
    tails.positions_cover(tail);
    after_tails.positions_cover(after);
    assert(tail.hist().contains_timestamp(tails.tip()));
    assert(after.hist().contains_timestamp(write));
    assert(after_tails.positions().contains_key(tails.tip()));
    assert(after_tails.positions()[tails.tip()] < after_tails.positions()[write]);
    assert forall |s: nat| #![trigger after_tails.positions().contains_key(s)]
        after_tails.positions().contains_key(s) && after.hist().value(s) & RESIZING == 0
        implies exists |c: nat| #![trigger epochs.positions()[c]]
            epochs.positions().contains_key(c)
            && after_tails.positions()[s] <= epochs.positions()[c]
            && seen_by(epoch, after.hist().thread_view(s), c)
    by {
        assert(s != write);
        assert(tails.positions().contains_key(s));
        assert(after.hist().value(s) == tail.hist().value(s));
        assert(after.hist().thread_view(s) == tail.hist().thread_view(s));
    };
    assert forall |s: nat| #![trigger after_tails.positions().contains_key(s)]
        after_tails.positions().contains_key(s) && after.hist().value(s) & RESIZING == 0
        && all_unfrozen_after(after_tails, after, s)
        implies seen_by(epoch, after.hist().thread_view(s), epochs.installed())
    by {
        assert(s != write);
        assert(s < write) by {
            assert(tails.positions().contains_key(s));
            tails.positions_cover(tail);
            assert(tail.hist().contains_timestamp(s));
            assert(s <= tails.tip());
        };
        assert(after_tails.positions().contains_key(write));
        assert(after.hist().value(write) & RESIZING != 0);
    };
    assert(!tails.positions().contains_key(write));
    unfrozen_tip_sees_all(tails, tail, epochs, epoch, window, message);
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) implies {
            &&& after.hist().thread_view(s) == tail.hist().thread_view(s)
            &&& after.hist().value(s) == tail.hist().value(s)
        } by {};
    installs_seen_after_tail_write(
        tails, tail, epochs, epoch, window, after_tails, after, write, position, message,
    );
}

/// An epoch write keeps the install facts: a renewal lands right above a write that exists, and
/// an install lands above every write, one window above the logical tail that was frozen.
pub(in crate::queues) proof fn installs_seen_after_epoch_write(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory,
    epoch: AtomicPointsTo<i64>, window: int, after_epochs: MpEpochHistory,
    after: AtomicPointsTo<i64>, write: nat, position: int, anchor: nat, install: bool,
)
    requires
        tails.valid(tail), epochs.valid(epoch), installs_seen(tails, tail, epochs, epoch, window),
        after_epochs.positions() == epochs.positions().insert(write, position),
        after_epochs.installed() == if install { write } else { epochs.installed() },
        !epochs.positions().contains_key(write),
        epochs.positions().contains_key(anchor), anchor < write,
        forall |view: ThreadView, e: nat| #![trigger seen_by(after, view, e)]
            seen_by(epoch, view, e) ==> seen_by(after, view, e),
        if install {
            &&& forall |x: nat| #![trigger epochs.positions().contains_key(x)]
                epochs.positions().contains_key(x) ==> x < write
            &&& tail.hist().value(tails.tip()) & RESIZING != 0
            &&& tails.positions()[tails.tip()] == position - window + 1
        } else {
            write == anchor + 1
        },
    ensures installs_seen(tails, tail, after_epochs, after, window),
{
    tails.positions_cover(tail);
    epochs.positions_cover(epoch);
    assert forall |e: nat, s: nat| #![trigger after_epochs.positions().contains_key(e), tails.positions().contains_key(s)]
        after_epochs.positions().contains_key(e) && first_install(after_epochs, e)
        && tails.positions().contains_key(s)
        implies seen_by(after, tail.hist().thread_view(s), e)
    by {
        assert(after_epochs.positions().contains_key(anchor));
        assert(e != write);
        assert(epochs.positions().contains_key(e));
        assert(first_install(epochs, e)) by {
            assert forall |x: nat| #![trigger epochs.positions().contains_key(x)]
                epochs.positions().contains_key(x) implies e <= x by {
                assert(after_epochs.positions().contains_key(x));
            };
        };
        assert(seen_by(epoch, tail.hist().thread_view(s), e));
    };
    assert forall |e: nat, s: nat| #![trigger after_epochs.positions().contains_key(e), tails.positions().contains_key(s)]
        after_epochs.positions().contains_key(e) && install_stamp(after_epochs, e)
        && !first_install(after_epochs, e) && tails.positions().contains_key(s)
        && tails.positions()[s] > after_epochs.positions()[e] - window + 1
        implies seen_by(after, tail.hist().thread_view(s), e)
    by {
        if e == write {
            if install {
                assert(tail.hist().contains_timestamp(s));
                assert(s <= tails.tip());
                assert(tails.positions().contains_key(tails.tip()));
                if s < tails.tip() {
                    assert(tails.positions()[s] < tails.positions()[tails.tip()]);
                }
            } else {
                assert(after_epochs.positions().contains_key((write - 1) as nat));
                assert(epochs.positions().contains_key(epochs.installed()));
                assert(write != epochs.installed());
            }
        } else {
            assert(epochs.positions().contains_key(e));
            assert(install_stamp(epochs, e)) by {
                if e == after_epochs.installed() {
                    assert(!install);
                } else if e != 0 {
                    assert(!after_epochs.positions().contains_key((e - 1) as nat));
                    assert(!epochs.positions().contains_key((e - 1) as nat));
                }
            };
            assert(!first_install(epochs, e)) by {
                if first_install(epochs, e) {
                    assert(e <= anchor);
                    assert forall |x: nat| #![trigger after_epochs.positions().contains_key(x)]
                        after_epochs.positions().contains_key(x) implies e <= x by {
                        if x != write {
                            assert(epochs.positions().contains_key(x));
                        }
                    };
                }
            };
            assert(seen_by(epoch, tail.hist().thread_view(s), e));
        }
    };
    assert forall |e: nat| #![trigger after_epochs.positions().contains_key(e)]
        after_epochs.positions().contains_key(e) && install_stamp(after_epochs, e)
        && !first_install(after_epochs, e)
        implies exists |f: nat| #![trigger tails.positions()[f]]
            tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
            && tails.positions()[f] == after_epochs.positions()[e] - window + 1
    by {
        if e == write {
            assert(after_epochs.positions()[write] == position);
            if install {
                assert(tails.positions().contains_key(tails.tip()));
            } else {
                assert(after_epochs.positions().contains_key((write - 1) as nat));
                assert(epochs.positions().contains_key(epochs.installed()));
                assert(write != epochs.installed());
            }
        } else {
            assert(epochs.positions().contains_key(e));
            assert(install_stamp(epochs, e)) by {
                if e == after_epochs.installed() {
                    assert(!install);
                } else if e != 0 {
                    assert(!epochs.positions().contains_key((e - 1) as nat));
                }
            };
            assert(!first_install(epochs, e)) by {
                if first_install(epochs, e) {
                    assert(e <= anchor);
                    assert forall |x: nat| #![trigger after_epochs.positions().contains_key(x)]
                        after_epochs.positions().contains_key(x) implies e <= x by {
                        if x != write {
                            assert(epochs.positions().contains_key(x));
                        }
                    };
                }
            };
            let f = choose |f: nat| #![trigger tails.positions()[f]]
                tails.positions().contains_key(f) && tail.hist().value(f) & RESIZING != 0
                && tails.positions()[f] == epochs.positions()[e] - window + 1;
            assert(after_epochs.positions()[e] == epochs.positions()[e]);
        }
    };
}

/// An epoch write at or below one window above the latest tail write keeps the histories coherent.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn epoch_append_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, after_epochs: MpEpochHistory, after: AtomicPointsTo<i64>,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        tails.valid(tail), epochs.valid(epoch), after_epochs.valid(after),
        coherent(tails, tail, epochs, epoch, window),
        store_insert_history(epoch, after, stored, write, message),
        after_epochs.positions() == epochs.positions().insert(write, position),
        position <= tails.positions()[tails.tip()] + window, position % 2 == 0,
        after_epochs.installed() == epochs.installed()
            ==> 1 <= write && epochs.positions().contains_key((write - 1) as nat),
        after_epochs.installed() != epochs.installed() ==> {
            &&& after_epochs.installed() == write
            &&& epochs.tip() < write
            &&& tails.positions()[tails.tip()] == position - window + 1
        },
        after_epochs.installed() == epochs.installed()
            || tail.hist().value(tails.tip()) & RESIZING != 0,
    ensures coherent(tails, tail, after_epochs, after, window),
{
    epochs.positions_cover(epoch);
    after_epochs.positions_cover(after);
    assert(!epoch.hist().contains_timestamp(write));
    tails.positions_cover(tail);
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
        implies exists |c: nat| #![trigger after_epochs.positions()[c]]
            after_epochs.positions().contains_key(c)
            && tails.positions()[s] <= after_epochs.positions()[c]
            && seen_by(after, tail.hist().thread_view(s), c)
    by {
        let c = choose |c: nat| #![trigger epochs.positions()[c]]
            epochs.positions().contains_key(c)
            && tails.positions()[s] <= epochs.positions()[c]
            && seen_by(epoch, tail.hist().thread_view(s), c);
        epoch.get_timestamp_loc(after, tail.hist().thread_view(s));
        assert(after_epochs.positions().contains_key(c));
        assert(after_epochs.positions()[c] == epochs.positions()[c]);
    };
    assert forall |e: nat| #![trigger after_epochs.positions().contains_key(e)]
        after_epochs.positions().contains_key(e)
        implies after_epochs.positions()[e] <= tails.positions()[tails.tip()] + window
    by {
        if e != write {
            assert(epochs.positions().contains_key(e));
        }
    };
    assert forall |s: nat| #![trigger tails.positions().contains_key(s)]
        tails.positions().contains_key(s) && tail.hist().value(s) & RESIZING == 0
        && all_unfrozen_after(tails, tail, s)
        implies seen_by(after, tail.hist().thread_view(s), after_epochs.installed())
    by {
        if after_epochs.installed() == epochs.installed() {
            epoch.get_timestamp_loc(after, tail.hist().thread_view(s));
        } else {
            assert(s < tails.tip()) by {
                tails.positions_cover(tail);
            assert(tail.hist().contains_timestamp(s));
            assert(s <= tails.tip());
            };
            assert(tails.positions().contains_key(tails.tip()));
            assert(tail.hist().value(tails.tip()) & RESIZING != 0);
        }
    };
    assert forall |view: ThreadView, e: nat| #![trigger seen_by(after, view, e)]
        seen_by(epoch, view, e) implies seen_by(after, view, e)
    by {
        epoch.get_timestamp_loc(after, view);
    };
    if after_epochs.installed() == epochs.installed() {
        installs_seen_after_epoch_write(
            tails, tail, epochs, epoch, window, after_epochs, after, write, position,
            (write - 1) as nat, false,
        );
    } else {
        assert(epochs.positions().contains_key(epochs.installed()));
        assert(epoch.hist().contains_timestamp(epochs.installed()));
        assert forall |x: nat| #![trigger epochs.positions().contains_key(x)]
            epochs.positions().contains_key(x) implies x < write by {
            assert(epoch.hist().contains_timestamp(x));
        };
        installs_seen_after_epoch_write(
            tails, tail, epochs, epoch, window, after_epochs, after, write, position,
            epochs.installed(), true,
        );
    }
}

/// Positions in a window below one period that carry the same ticket are equal.
pub(in crate::queues) proof fn same_ticket_same_position(value: i64, a: int, b: int)
    requires represents(value, a), represents(value, b), -TICKET_PERIOD < a - b < TICKET_PERIOD,
    ensures a == b,
{
    lemma_fundamental_div_mod(a - value as int, TICKET_PERIOD);
    lemma_fundamental_div_mod(b - value as int, TICKET_PERIOD);
    let qa = (a - value as int) / TICKET_PERIOD;
    let qb = (b - value as int) / TICKET_PERIOD;
    assert(a - b == TICKET_PERIOD * (qa - qb)) by (nonlinear_arith)
        requires
            a - value as int == TICKET_PERIOD * qa,
            b - value as int == TICKET_PERIOD * qb;
    assert(qa == qb) by (nonlinear_arith)
        requires
            a - b == TICKET_PERIOD * (qa - qb),
            -TICKET_PERIOD < a - b < TICKET_PERIOD,
            TICKET_PERIOD > 0;
}

/// Within the no-wrap bound, every epoch write that holds one value has one logical position.
///
/// A renewal can write the same value again with the same position while the tail is frozen, so
/// the stamp is not unique. The position is.
pub(in crate::queues) proof fn epoch_value_fixes_position(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView, value: i64, a: nat, b: nat,
)
    requires
        epochs.valid(epoch), epoch_no_wrap(epochs, epoch, view),
        epoch.hist().get_value(a) == Some(value), epoch.hist().get_value(b) == Some(value),
        epoch.get_timestamp(view) matches Some(floor) ==> floor <= a && floor <= b,
    ensures epochs.positions()[a] == epochs.positions()[b],
{
    epochs.positions_cover(epoch);
    let oldest = choose |oldest: nat| #![trigger epochs.before_recurrence(oldest)]
        epochs.before_recurrence(oldest) && match epoch.get_timestamp(view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(oldest <= a && oldest <= b);
    assert(epoch.hist().contains_timestamp(a) && epoch.hist().contains_timestamp(b));
    assert(epoch.hist().contains_timestamp(epochs.tip()));
    if oldest < a { assert(epochs.positions()[oldest] <= epochs.positions()[a]); }
    if oldest < b { assert(epochs.positions()[oldest] <= epochs.positions()[b]); }
    if a < epochs.tip() { assert(epochs.positions()[a] <= epochs.positions()[epochs.tip()]); }
    if b < epochs.tip() { assert(epochs.positions()[b] <= epochs.positions()[epochs.tip()]); }
    assert(epoch.hist().value(a) == value && epoch.hist().value(b) == value);
    same_ticket_same_position(value, epochs.positions()[a], epochs.positions()[b]);
}

/// Two epoch writes of one value at or above a stamp within one period of the tip share a
/// logical position.
pub(in crate::queues) proof fn epoch_value_fixes_position_from(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, value: i64, a: nat, b: nat,
)
    requires
        epochs.valid(epoch), epochs.before_recurrence(a), a <= b,
        epoch.hist().get_value(a) == Some(value), epoch.hist().get_value(b) == Some(value),
    ensures epochs.positions()[a] == epochs.positions()[b],
{
    epochs.positions_cover(epoch);
    assert(epoch.hist().contains_timestamp(a) && epoch.hist().contains_timestamp(b));
    assert(epoch.hist().contains_timestamp(epochs.tip()));
    if a < b { assert(epochs.positions()[a] <= epochs.positions()[b]); }
    if b < epochs.tip() { assert(epochs.positions()[b] <= epochs.positions()[epochs.tip()]); }
    assert(epoch.hist().value(a) == value && epoch.hist().value(b) == value);
    same_ticket_same_position(value, epochs.positions()[a], epochs.positions()[b]);
}

/// What a producer knows about its tail read and the epoch it read next.
///
/// The tail position is even, the epoch position is even and at least the tail's, and for the
/// latest tail write it is at most one window above.
pub(in crate::queues) proof fn read_credit(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, tail_read: TicketEvidence, epoch_read: TicketEvidence,
    mid: ThreadView, after: ThreadView, epoch_load: LoadData,
)
    requires
        tails.valid(tail), epochs.valid(epoch), coherent(tails, tail, epochs, epoch, window),
        tail_read.recorded(tail, mid), tail_read.observation().ticket & RESIZING == 0,
        load_acquire(epoch, mid, after, epoch_read.observation().ticket, epoch_load.timestamp,
            epoch_load.message_view),
        epoch_read.observation().stamp == epoch_load.timestamp,
    ensures
        tails.positions()[tail_read.observation().stamp] % 2 == 0,
        epochs.positions()[epoch_read.observation().stamp] % 2 == 0,
        tails.positions()[tail_read.observation().stamp] <= epochs.positions()[epoch_read.observation().stamp],
        tail.hist().is_max_timestamp(tail_read.observation().stamp)
            ==> epochs.positions()[epoch_read.observation().stamp]
                <= tails.positions()[tail_read.observation().stamp] + window,
{
    let stamp = tail_read.observation().stamp;
    tails.positions_cover(tail);
    epochs.positions_cover(epoch);
    assert(tail.hist().contains_timestamp(stamp));
    assert(tail.hist().value(stamp) == tail_read.observation().ticket);
    ThreadView::contains_trans(mid, tail_read.observation().seen, tail_read.observation().message);
    assert(tail.hist().thread_view(stamp) == tail_read.observation().message);
    assert(epoch.hist().contains_timestamp(epoch_load.timestamp));
    read_in_range(
        tails, tail, epochs, epoch, window, stamp, epoch_load.timestamp, mid, after,
    );
}

/// A ticket pair that differ and sit within one window of each other are not at one position.
pub(in crate::queues) proof fn distinct_tickets_differ_in_position(
    tail_ticket: i64, epoch_ticket: i64, tail_position: int, epoch_position: int, window: int,
)
    requires
        represents(tail_ticket, tail_position), represents(epoch_ticket, epoch_position),
        tail_position <= epoch_position <= tail_position + window, 0 < window < TICKET_PERIOD,
        tail_ticket != epoch_ticket,
    ensures tail_position < epoch_position,
{
    if tail_position == epoch_position {
        lemma_fundamental_div_mod(tail_position - (tail_ticket as int), TICKET_PERIOD);
        lemma_fundamental_div_mod(tail_position - (epoch_ticket as int), TICKET_PERIOD);
        let tt = tail_ticket as int;
        let et = epoch_ticket as int;
        let qa = (tail_position - tt) / TICKET_PERIOD;
        let qb = (tail_position - et) / TICKET_PERIOD;
        assert(et - tt == TICKET_PERIOD * (qa - qb)) by (nonlinear_arith)
            requires
                tail_position - tt == TICKET_PERIOD * qa,
                tail_position - et == TICKET_PERIOD * qb;
        assert(qa == qb) by (nonlinear_arith)
            requires
                et - tt == TICKET_PERIOD * (qa - qb),
                -TICKET_PERIOD < et - tt, et - tt < TICKET_PERIOD,
                TICKET_PERIOD > 0;
    }
}

/// A claim's CAS success appends an unfrozen tail write that the credit epoch authorizes.
pub(in crate::queues) proof fn claim_keeps(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>,
    window: int, after_tails: MpTailHistory, after: AtomicPointsTo<i64>,
    old_view: ThreadView, new_view: ThreadView, current: i64, stored: i64, event: UpdateData,
    credit: TicketEvidence, position: int,
)
    requires
        tails.valid(tail), epochs.valid(epoch), after_tails.valid(after),
        coherent(tails, tail, epochs, epoch, window),
        update_success(tail, after, old_view, new_view, current, stored, Ordering::AcqRel, event),
        tails.tip() == event.load_timestamp,
        after_tails.tip() == event.load_timestamp + 1,
        after_tails.positions() == tails.positions().insert(event.load_timestamp + 1, position),
        stored & RESIZING == 0, position % 2 == 0,
        credit.recorded(epoch, old_view), epochs.positions().contains_key(credit.observation().stamp),
        position <= epochs.positions()[credit.observation().stamp],
        current & RESIZING == 0,
    ensures coherent(after_tails, after, epochs, epoch, window),
{
    assert(tail.hist().value(tails.tip()) == current);
    assert(tail.hist().thread_view(tails.tip()) == event.load_message_view);
    assert(event.store_message_view.contains(event.load_message_view));
    assert(event.store_message_view.contains(new_view));
    ThreadView::contains_strict_contains(new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(event.store_message_view, new_view, event.intermediate_thread_view);
    ThreadView::contains_trans(event.store_message_view, event.intermediate_thread_view, old_view);
    unfrozen_append_keeps(
        tails, tail, epochs, epoch, window, after_tails, after, stored, event.load_timestamp + 1,
        event.store_message_view, position, credit.observation().stamp, old_view,
    );
}

/// Every stamp a load from this view may read is within one period of the latest tail write.
///
/// A load reads the view's floor for the word or a later write. The oldest write it can read
/// is therefore a recorded stamp no later than the floor, and that stamp is within a period.
pub(in crate::queues) closed spec fn tail_no_wrap(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, view: ThreadView,
) -> bool {
    exists |oldest: nat| #![trigger tails.before_recurrence(oldest)]
        tails.before_recurrence(oldest) && match tail.get_timestamp(view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        }
}

/// The same for the epoch history.
pub(in crate::queues) closed spec fn epoch_no_wrap(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView,
) -> bool {
    exists |oldest: nat| #![trigger epochs.before_recurrence(oldest)]
        epochs.before_recurrence(oldest) && match epoch.get_timestamp(view) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        }
}

/// A tail stamp loaded from a view that has not wrapped is within one period of the tip.
pub(in crate::queues) proof fn tail_load_before_recurrence(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, before: ThreadView, after: ThreadView, stamp: nat,
)
    requires
        tails.valid(tail), tail.hist().contains_timestamp(stamp),
        tail_no_wrap(tails, tail, before), load_timestamp_in_view(tail, before, after, stamp),
    ensures tails.before_recurrence(stamp),
{
    tails.positions_cover(tail);
    let oldest = choose |oldest: nat| #![trigger tails.before_recurrence(oldest)]
        tails.before_recurrence(oldest) && match tail.get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(oldest <= stamp);
    assert(tails.positions().contains_key(stamp));
    if oldest < stamp {
        assert(tails.positions()[oldest] < tails.positions()[stamp]);
    }
}

/// An epoch stamp loaded from a view that has not wrapped is within one period of the tip.
pub(in crate::queues) proof fn epoch_load_before_recurrence(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, before: ThreadView, after: ThreadView, stamp: nat,
)
    requires
        epochs.valid(epoch), epoch.hist().contains_timestamp(stamp),
        epoch_no_wrap(epochs, epoch, before), load_timestamp_in_view(epoch, before, after, stamp),
    ensures epochs.before_recurrence(stamp),
{
    epochs.positions_cover(epoch);
    let oldest = choose |oldest: nat| #![trigger epochs.before_recurrence(oldest)]
        epochs.before_recurrence(oldest) && match epoch.get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(oldest <= stamp);
    assert(epochs.positions().contains_key(stamp));
    if oldest < stamp {
        assert(epochs.positions()[oldest] <= epochs.positions()[stamp]);
    }
}

/// A later view keeps the guarantee while the history has not grown.
pub(in crate::queues) proof fn tail_no_wrap_later(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, before: ThreadView, after: ThreadView,
)
    requires tail_no_wrap(tails, tail, before), after.contains(before),
    ensures tail_no_wrap(tails, tail, after),
{
    tail.get_timestamp_monotonic(after, before);
    let oldest = choose |oldest: nat| #![trigger tails.before_recurrence(oldest)]
        tails.before_recurrence(oldest) && match tail.get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(tails.before_recurrence(oldest));
}

/// A later view keeps the guarantee while the history has not grown.
pub(in crate::queues) proof fn epoch_no_wrap_later(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, before: ThreadView, after: ThreadView,
)
    requires epoch_no_wrap(epochs, epoch, before), after.contains(before),
    ensures epoch_no_wrap(epochs, epoch, after),
{
    epoch.get_timestamp_monotonic(after, before);
    let oldest = choose |oldest: nat| #![trigger epochs.before_recurrence(oldest)]
        epochs.before_recurrence(oldest) && match epoch.get_timestamp(before) {
            Some(floor) => oldest <= floor,
            None => oldest == 0,
        };
    assert(epochs.before_recurrence(oldest));
}

/// A view that sees the latest write has not wrapped.
pub(in crate::queues) proof fn tail_no_wrap_latest(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, view: ThreadView,
)
    requires
        tails.valid(tail), tail.get_timestamp(view) matches Some(floor) && floor == tails.tip(),
    ensures tail_no_wrap(tails, tail, view),
{
    tails.positions_cover(tail);
    assert(tails.before_recurrence(tails.tip()));
}

/// A view that sees the latest write has not wrapped.
pub(in crate::queues) proof fn epoch_no_wrap_latest(
    epochs: MpEpochHistory, epoch: AtomicPointsTo<i64>, view: ThreadView,
)
    requires
        epochs.valid(epoch), epoch.get_timestamp(view) matches Some(floor) && floor == epochs.tip(),
    ensures epoch_no_wrap(epochs, epoch, view),
{
    epochs.positions_cover(epoch);
    assert(epochs.before_recurrence(epochs.tip()));
}

} // verus!
