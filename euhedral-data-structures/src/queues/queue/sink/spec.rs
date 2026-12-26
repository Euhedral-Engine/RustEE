// verus: proven
//! `SinkSpec` implementations for standard collections, `PlainQueue`, and queue producers.

use super::{SinkSpec, TransferTrace, sink_transferred, sink_transferred_from};
use crate::queues::plain_queue::PlainQueue;
use crate::queues::queue::{Multi, Producer, Single, SlotStorage};
use euhedral_weak_memory::thread_view::ThreadView;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

impl<T> SinkSpec<T> for Vec<T> {
    open spec fn sink_ready(&self, _view: ThreadView) -> bool {
        true
    }

    open spec fn sink_always_accepts(&self) -> bool {
        true
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        new_self@ == old_self@.push(item)
    }

    open spec fn sink_refused(
        _old_self: &Self,
        _new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        false
    }

    proof fn sink_ready_later(&self, _before: ThreadView, _after: ThreadView) {}
}

impl<T> SinkSpec<T> for VecDeque<T> {
    open spec fn sink_ready(&self, _view: ThreadView) -> bool {
        true
    }

    open spec fn sink_always_accepts(&self) -> bool {
        true
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        new_self@ == old_self@.push(item)
    }

    open spec fn sink_refused(
        _old_self: &Self,
        _new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        false
    }

    proof fn sink_ready_later(&self, _before: ThreadView, _after: ThreadView) {}
}

impl<T> SinkSpec<T> for PlainQueue<T> {
    open spec fn sink_ready(&self, _view: ThreadView) -> bool {
        self.well_formed()
    }

    open spec fn sink_always_accepts(&self) -> bool {
        false
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& new_self.limit() == old_self.limit()
        &&& old_self.contents().len() < old_self.limit()
        &&& new_self.contents() == old_self.contents().push(item)
    }

    open spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& old_self.contents().len() >= old_self.limit()
        &&& *new_self == *old_self
    }

    proof fn sink_ready_later(&self, _before: ThreadView, _after: ThreadView) {}
}

impl<T, S: SlotStorage<T>> SinkSpec<T> for Producer<T, Single, S> {
    open spec fn sink_ready(&self, view: ThreadView) -> bool {
        self.spsc_attached_at(view)
    }

    open spec fn sink_always_accepts(&self) -> bool {
        self.requested_bounded_capacity().is_none()
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& new_self.spsc_registry() == old_self.spsc_registry()
        &&& new_self.spsc_ticket() == old_self.spsc_ticket() + 1
    }

    open spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& new_self.spsc_registry() == old_self.spsc_registry()
        &&& new_self.spsc_ticket() == old_self.spsc_ticket()
    }

    proof fn sink_ready_later(&self, before: ThreadView, after: ThreadView) {
        self.spsc_attached_later(before, after);
    }
}

impl<T, S: SlotStorage<T>> SinkSpec<T> for Producer<T, Multi, S> {
    open spec fn sink_ready(&self, _view: ThreadView) -> bool {
        true
    }

    open spec fn sink_always_accepts(&self) -> bool {
        false
    }

    open spec fn sink_accepted(
        _old_self: &Self,
        _new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        true
    }

    open spec fn sink_refused(
        _old_self: &Self,
        _new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        true
    }

    proof fn sink_ready_later(&self, _before: ThreadView, _after: ThreadView) {}
}

/// Transfers into a [`Vec`] append every moved item in FIFO order.
pub proof fn vec_transfer_appends<T>(
    initial: Vec<T>,
    final_sink: Vec<T>,
    items: Seq<T>,
)
    requires
        sink_transferred_from(initial, final_sink, items),
    ensures
        final_sink@ == initial@ + items,
{
    let trace = choose |trace: TransferTrace<T, Vec<T>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    vec_transfer_appends_trace(initial, final_sink, items, trace);
}

proof fn vec_transfer_appends_trace<T>(
    initial: Vec<T>,
    final_sink: Vec<T>,
    items: Seq<T>,
    trace: TransferTrace<T, Vec<T>>,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink@ == initial@ + items,
    decreases items.len(),
{
    if items.len() == 0 {
        assert(trace.refused.is_none());
        assert(final_sink@ =~= initial@ + items);
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(Vec::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        vec_transfer_appends_trace(initial, trace.states[n], items.subrange(0, n), prefix);
        assert(trace.refused.is_none());
        assert(final_sink@ =~= initial@ + items);
    }
}

/// Transfers into a [`VecDeque`] append every moved item in FIFO order.
pub proof fn vec_deque_transfer_appends<T>(
    initial: VecDeque<T>,
    final_sink: VecDeque<T>,
    items: Seq<T>,
)
    requires
        sink_transferred_from(initial, final_sink, items),
    ensures
        final_sink@ == initial@ + items,
{
    let trace = choose |trace: TransferTrace<T, VecDeque<T>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    vec_deque_transfer_appends_trace(initial, final_sink, items, trace);
}

proof fn vec_deque_transfer_appends_trace<T>(
    initial: VecDeque<T>,
    final_sink: VecDeque<T>,
    items: Seq<T>,
    trace: TransferTrace<T, VecDeque<T>>,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink@ == initial@ + items,
    decreases items.len(),
{
    if items.len() == 0 {
        assert(trace.refused.is_none());
        assert(final_sink@ =~= initial@ + items);
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(VecDeque::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        vec_deque_transfer_appends_trace(initial, trace.states[n], items.subrange(0, n), prefix);
        assert(trace.refused.is_none());
        assert(final_sink@ =~= initial@ + items);
    }
}

/// Transfers into a [`PlainQueue`] append every moved item in FIFO order and preserve its limit.
pub proof fn plain_queue_transfer_appends<T>(
    initial: PlainQueue<T>,
    final_sink: PlainQueue<T>,
    items: Seq<T>,
)
    requires
        sink_transferred_from(initial, final_sink, items),
    ensures
        final_sink.limit() == initial.limit(),
        final_sink.contents() == initial.contents() + items,
{
    let trace = choose |trace: TransferTrace<T, PlainQueue<T>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    plain_queue_transfer_appends_trace(initial, final_sink, items, trace);
}

proof fn plain_queue_transfer_appends_trace<T>(
    initial: PlainQueue<T>,
    final_sink: PlainQueue<T>,
    items: Seq<T>,
    trace: TransferTrace<T, PlainQueue<T>>,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink.limit() == initial.limit(),
        final_sink.contents() == initial.contents() + items,
    decreases items.len(),
{
    if items.len() == 0 {
        assert(final_sink == initial);
        assert(final_sink.contents() =~= initial.contents() + items);
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(PlainQueue::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        plain_queue_transfer_appends_trace(initial, trace.states[n], items.subrange(0, n), prefix);
        assert(final_sink == trace.states[n + 1]);
        assert(final_sink.contents() =~= initial.contents() + items);
    }
}

/// Transfers into a single-producer [`Producer`] preserve handle identity and advance its ticket by `items.len()`.
pub proof fn producer_transfer_advances<T, S: SlotStorage<T>>(
    initial: Producer<T, Single, S>,
    final_sink: Producer<T, Single, S>,
    items: Seq<T>,
)
    requires
        sink_transferred_from(initial, final_sink, items),
    ensures
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        final_sink.spsc_registry() == initial.spsc_registry(),
        final_sink.spsc_ticket() == initial.spsc_ticket() + items.len(),
{
    let trace = choose |trace: TransferTrace<T, Producer<T, Single, S>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    producer_transfer_advances_trace(initial, final_sink, items, trace);
}

proof fn producer_transfer_advances_trace<T, S: SlotStorage<T>>(
    initial: Producer<T, Single, S>,
    final_sink: Producer<T, Single, S>,
    items: Seq<T>,
    trace: TransferTrace<T, Producer<T, Single, S>>,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        final_sink.spsc_registry() == initial.spsc_registry(),
        final_sink.spsc_ticket() == initial.spsc_ticket() + items.len(),
    decreases items.len(),
{
    if items.len() == 0 {
        if trace.refused.is_none() {
            initial.same_handle_refl();
        }
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(Producer::<T, Single, S>::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        producer_transfer_advances_trace(initial, trace.states[n], items.subrange(0, n), prefix);
        trace.states[n + 1].same_handle_trans(&trace.states[n], &initial);
        if trace.refused.is_some() {
            final_sink.same_handle_trans(&trace.states[n + 1], &initial);
        }
    }
}

} // verus!
