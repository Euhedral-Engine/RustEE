// verus: proven
//! Verified [`Sink`] proof contracts and standard collection push implementations.

#[cfg(verus_keep_ghost)]
mod spec;
mod trait_def;

#[cfg(verus_keep_ghost)]
pub use spec::{
    TransferBound, mp_producer_transfer_published_views, mp_producer_transfer_publishes,
    plain_queue_transfer_appends, producer_transfer_advances, producer_transfer_published_views,
    vec_deque_transfer_appends, vec_transfer_appends,
};
pub use trait_def::Sink;
#[cfg(verus_keep_ghost)]
pub use trait_def::SinkPush;

use euhedral_weak_memory::thread_view::ThreadView;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

/// Proof-only transfer destination contract paired with [`Sink`].
#[allow(dead_code, reason = "proof-only sink contract erased from native builds")]
pub trait SinkSpec<T>: Sized {
    spec fn sink_ready(&self, view: ThreadView) -> bool;

    /// Remaining push budget, or `None` when the sink has no step budget limit.
    open spec fn sink_budget(&self) -> Option<nat> {
        None
    }

    spec fn sink_always_accepts(&self) -> bool;

    spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool;

    spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        item: T,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool;

    proof fn sink_ready_later(&self, before: ThreadView, after: ThreadView)
        requires
            self.sink_ready(before),
            after.contains(before),
        ensures
            self.sink_ready(after);
}

/// Whether `sink` has sufficient budget for at least `steps` more pushes.
pub open spec fn sink_has_budget<T, K: SinkSpec<T>>(sink: &K, steps: nat) -> bool {
    match sink.sink_budget() {
        None => true,
        Some(rem) => steps <= rem,
    }
}

/// Ghost outcome of a single transfer iteration.
#[allow(dead_code, reason = "transfer step trace is proof-only")]
#[verifier::reject_recursive_types(T)]
pub(in crate::queues) ghost enum TransferStep<T> {
    Empty,
    Accepted { accepted_before: ThreadView, accepted_after: ThreadView },
    Refused { refused_item: T, refused_before: ThreadView, refused_after: ThreadView },
}

/// Ghost record of the sink transitions performed during a single-consumer transfer.
#[allow(dead_code, reason = "transfer trace is proof-only")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(K)]
pub ghost struct TransferTrace<T, K> {
    pub states: Seq<K>,
    pub step_views: Seq<(ThreadView, ThreadView)>,
    pub refused: Option<(T, ThreadView, ThreadView)>,
}

/// Witness that `sink` transitioned from `initial` to `final_sink` by accepting `items` in order
/// via [`SinkSpec::sink_accepted`], stopping optionally on a single [`SinkSpec::sink_refused`].
pub open spec fn sink_transferred<T, K: SinkSpec<T>>(
    initial: K,
    final_sink: K,
    items: Seq<T>,
    trace: TransferTrace<T, K>,
) -> bool {
    &&& trace.states.len() == items.len() + 1
    &&& trace.step_views.len() == items.len()
    &&& trace.states[0] == initial
    &&& forall |i: int| 0 <= i < items.len() ==> {
        let step_view = #[trigger] trace.step_views[i];
        &&& step_view.1.contains(step_view.0)
        &&& K::sink_accepted(
            &trace.states[i], &trace.states[i + 1], items[i], step_view.0, step_view.1,
        )
    }
    &&& forall |i: int, j: int| 0 <= i < j < items.len() ==>
        (#[trigger] trace.step_views[j]).0.contains((#[trigger] trace.step_views[i]).1)
    &&& match trace.refused {
        None => trace.states[items.len() as int] == final_sink,
        Some((item, v0, v1)) => {
            &&& v1.contains(v0)
            &&& forall |i: int| 0 <= i < items.len() ==> v0.contains((#[trigger] trace.step_views[i]).1)
            &&& K::sink_refused(&trace.states[items.len() as int], &final_sink, item, v0, v1)
        }
    }
}

/// Existential witness that `final_sink` transitioned from `initial` by accepting `items` in order.
pub open spec fn sink_transferred_from<T, K: SinkSpec<T>>(
    initial: K,
    final_sink: K,
    items: Seq<T>,
) -> bool {
    exists |trace: TransferTrace<T, K>|
        #[trigger] sink_transferred(initial, final_sink, items, trace)
}

} // verus!

#[inline]
#[verus_spec(result =>
    ensures
        result == Ok::<(), T>(()),
        final(vec)@ == old(vec)@.push(item),
    opens_invariants any
)]
pub(super) fn push_vec<T>(vec: &mut Vec<T>, item: T) -> Result<(), T> {
    Vec::push(vec, item);
    Ok(())
}

#[inline]
#[verus_spec(result =>
    ensures
        result == Ok::<(), T>(()),
        final(deque)@ == old(deque)@.push(item),
    opens_invariants any
)]
pub(super) fn push_vec_deque<T>(deque: &mut VecDeque<T>, item: T) -> Result<(), T> {
    deque.push_back(item);
    Ok(())
}
