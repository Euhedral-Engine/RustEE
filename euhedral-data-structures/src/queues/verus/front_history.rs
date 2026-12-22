// verus: proven
//! Which publication an acquire at the FIFO head can observe.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct FrontMessage<V> {
    pub(in crate::queues) stamp: nat,
    pub(in crate::queues) word: V,
    pub(in crate::queues) message: ThreadView,
}

pub(in crate::queues) open spec fn front_history<V>(
    point: AtomicPointsTo<V>, empty: nat, vacancy: V, published: Option<FrontMessage<V>>,
) -> bool {
    &&& point.hist().get_value(empty) == Some(vacancy)
    &&& match published {
        None => point.hist().is_max_timestamp(empty),
        Some(full) => {
            &&& empty < full.stamp
            &&& point.hist().is_max_timestamp(full.stamp)
            &&& point.hist().get(full.stamp) == Some((full.word, full.message))
            &&& forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                && empty < stamp ==> stamp == full.stamp
        },
    }
}

/// The currently selected cell may still yield the preceding EMPTY.
pub(in crate::queues) proof fn classify_acquire<V>(
    point: AtomicPointsTo<V>, start: ThreadView, after: ThreadView, empty: nat, vacancy: V,
    published: Option<FrontMessage<V>>, observed: V, read: LoadData,
)
    requires
        front_history(point, empty, vacancy, published),
        point.get_timestamp(start) matches Some(stamp) && empty <= stamp,
        read.order == Ordering::Acquire,
        load_acquire(point, start, after, observed, read.timestamp, read.message_view),
    ensures
        read.timestamp == empty ==> observed == vacancy,
        read.timestamp != empty ==> (published matches Some(full)
            && read.timestamp == full.stamp && observed == full.word
            && read.message_view == full.message && after.contains(full.message)),
{
    assert(point.hist().contains_timestamp(read.timestamp));
    assert(empty <= read.timestamp);
    if read.timestamp != empty {
        match published {
            None => {
                assert(read.timestamp <= empty);
                assert(false);
            },
            Some(full) => {
                assert(point.hist().contains_timestamp(read.timestamp) && empty < read.timestamp);
                assert(read.timestamp == full.stamp);
            },
        }
    }
}

pub(in crate::queues) proof fn record_publication<V>(
    prior: AtomicPointsTo<V>, after: AtomicPointsTo<V>, empty: nat, vacancy: V, full: FrontMessage<V>,
)
    requires
        front_history(prior, empty, vacancy, None),
        store_insert_history(prior, after, full.word, full.stamp, full.message),
        after.hist().is_max_timestamp(full.stamp),
    ensures front_history(after, empty, vacancy, Some(full)),
{
    assert(prior.hist().contains_timestamp(empty));
    assert(empty != full.stamp);
    assert(after.hist().contains_timestamp(empty));
    assert(empty < full.stamp);
    assert forall |stamp: nat| #[trigger] after.hist().contains_timestamp(stamp)
        && empty < stamp implies stamp == full.stamp by {
        if stamp != full.stamp {
            assert(prior.hist().contains_timestamp(stamp));
            assert(stamp <= empty);
        }
    };
}

/// The exact clear records the vacancy for the next generation of this slot.
pub(in crate::queues) proof fn record_retirement<V>(
    prior: AtomicPointsTo<V>, after: AtomicPointsTo<V>, full: nat, vacancy: V, clear: StoreData,
)
    requires
        prior.hist().is_max_timestamp(full),
        clear.order == Ordering::Relaxed,
        store_insert_history(prior, after, vacancy, clear.timestamp, clear.message_view),
        after.hist().is_max_timestamp(clear.timestamp),
    ensures
        full < clear.timestamp,
        front_history(after, clear.timestamp, vacancy, None),
{
    assert(after.hist().contains_timestamp(full));
    assert(full != clear.timestamp);
    assert(after.hist().get(clear.timestamp) == Some((vacancy, clear.message_view)));
}

} // verus!
