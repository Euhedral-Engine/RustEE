// verus: proven
//! `SinkSpec` implementations for standard collections, `PlainQueue`, and queue producers.

use super::{SinkSpec, TransferTrace, sink_transferred, sink_transferred_from};
use crate::queues::chunk::spsc_ops_types::SpscClaimed;
use crate::queues::plain_queue::PlainQueue;
use crate::queues::queue::{Consumer, Core, Multi, Producer, Single, SlotStorage};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id,
};
use crate::queues::sp_access::verus::multi_producer::live::CycleFloorTok;
use crate::queues::verus::sp_credit::TICKET_PERIOD;
use crate::queues::{SpscEnqueueMap, WriterState};
use euhedral_weak_memory::thread_view::ThreadView;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

/// Borrowed source rights limit how far the tail can advance during a transfer.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct TransferBound<'a, T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked recorder: Option<(&'a SpscEnqueueMap<T, S>, Ghost<vstd::tokens::InstanceId>)>,
    pub(in crate::queues) tracked writer: Option<&'a WriterState>,
    pub(in crate::queues) tracked cycle: Option<(&'a CycleFloorTok, &'a CycleBudgetTok)>,
    pub(in crate::queues) ghost first: int,
    pub(in crate::queues) ghost end: int,
}

impl<'a, T, S: SlotStorage<T>> TransferBound<'a, T, S> {
    pub(in crate::queues) open spec fn bounds(
        self, core: &Core<T, S>, start: int,
    ) -> bool {
        &&& self.first == start
        &&& if core.spsc_attached() {
            &&& self.recorder matches Some((_, registry))
            &&& registry@ == core.spsc_registry_id()
            &&& self.writer matches Some(state)
            &&& state.valid()
            &&& state.writer().id() == core.spsc_writer_id()
            &&& self.end == state.writer()@.end
        } else {
            let key = core.mp_live_shared().constant();
            &&& core.mp_attached()
            &&& self.cycle matches Some((head, budget))
            &&& head.id() == key.cycle_floor_id
            &&& 0 <= head@
            &&& budget_id(*budget) == key.cycle.id()
            &&& self.end == (head@ + TICKET_PERIOD - 1 - key.words.window() - budget_count(*budget) as int) / 2
        }
    }

    /// The source and starting ticket for which these rights were borrowed.
    pub closed spec fn matches_source(self, source: &Consumer<T, Single, S>) -> bool {
        self.bounds(&*source.arc(), if source.arc().spsc_attached() {
            source.spsc_ticket()
        } else {
            source.mp_consumed()
        })
    }

    pub(in crate::queues) proof fn expose_source(self, source: &Consumer<T, Single, S>)
        ensures self.matches_source(source) == self.bounds(&*source.arc(), if source.arc().spsc_attached() {
            source.spsc_ticket()
        } else {
            source.mp_consumed()
        }),
    {}

    /// Peeking does not spend any of the source tickets reserved for transfer.
    pub proof fn after_mp_peek(
        self, prior: &Consumer<T, Single, S>, tracked source: &Consumer<T, Single, S>, view: ThreadView,
    )
        requires
            self.matches_source(prior),
            source.same_handle_as(prior),
            source.mp_attached_at(view),
            source.mp_consumed() == prior.mp_consumed(),
        ensures self.matches_source(source),
    {
        source.bind_arc();
        source.expose_mp_attached(view);
        source.bind_same_handle(prior);
        (&*source.core).expose_consumer_mode();
    }

    /// The borrowed writer may have published this ticket itself. A writer
    /// checked out later need not have a receipt for an earlier publication.
    pub closed spec fn recorded_item(self, offset: int) -> Option<T> {
        match self.recorder {
            Some((entries, registry)) => {
                let ticket = self.first + offset;
                let offer = entries[ticket];
                if entries.contains_key(ticket) && offer.registry() == registry@ && offer.ticket() == ticket {
                    Some(offer.item())
                } else {
                    None
                }
            },
            None => None,
        }
    }

    /// Match both the registry and the ticket when projecting a writer's receipt.
    pub open spec fn published_by(producer: &Producer<T, Single, S>, ticket: int) -> Option<T> {
        match producer.enqueued_ticket(ticket) {
            Some(offer) if offer.registry() == producer.spsc_registry() && offer.ticket() == ticket =>
                Some(offer.item()),
            _ => None,
        }
    }

    pub(in crate::queues::queue) proof fn expose_recorder(self, producer: &Producer<T, Single, S>)
        requires
            self.recorder matches Some((entries, registry))
                && *entries == producer.enqueues@ && registry@ == producer.spsc_registry(),
        ensures
            forall |i: int| #[trigger] self.recorded_item(i) == Self::published_by(producer, self.first + i),
    {
        producer.bind_custody();
        assert forall |i: int| #[trigger] self.recorded_item(i) == Self::published_by(producer, self.first + i) by {
            let ticket = self.first + i;
            assert(producer.enqueued_ticket(ticket) == if producer.enqueues@.contains_key(ticket) {
                Some(producer.enqueues@[ticket])
            } else {
                None
            });
        };
    }

    /// Check the item while the claimed slot is still in the consumer's custody.
    pub(in crate::queues) proof fn check_recorded_item(
        tracked &self, tracked claim: &SpscClaimed<S>, offset: int,
    )
        requires
            self.recorder matches Some((_, registry)) && registry@ == claim.registry(),
            claim.record().ticket == self.first + offset,
        ensures
            self.recorded_item(offset) matches Some(item) ==> item == S::item(claim.record().payload),
    {
        if self.recorded_item(offset).is_some() {
            let tracked entries = self.recorder.tracked_borrow().0;
            let tracked offer = entries.tracked_borrow(self.first + offset);
            claim.agrees_with(offer.borrow_inner());
        }
    }

    /// Maximum number of sink calls, including a final refused push.
    pub closed spec fn available(self) -> nat { (self.end - self.first) as nat }

    pub open spec fn steps(source: Option<&Self>, limit: u64) -> nat {
        match source {
            Some(bound) if bound.available() < limit => bound.available(),
            _ => limit as nat,
        }
    }

    pub(in crate::queues) proof fn expose_available(self)
        ensures self.available() == (self.end - self.first) as nat,
    {}

    pub(in crate::queues) proof fn permits_push(self, limit: u64, taken: u64)
        requires taken < limit, self.first + (taken as int) < self.end,
        ensures taken < self.available(),
    {}
}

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
        item: T,
        _old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool {
        &&& new_self.full_observation().is_none()
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& (old_self.requested_bounded_capacity().is_some() ==>
            old_self.spsc_head_floor() <= new_self.spsc_head_floor())
        &&& new_self.spsc_registry() == old_self.spsc_registry()
        &&& new_self.spsc_ticket() == old_self.spsc_ticket() + 1
        &&& (forall |t: int| t != old_self.spsc_ticket() ==>
            #[trigger] new_self.enqueued_ticket(t) == old_self.enqueued_ticket(t))
        &&& new_self.enqueued_ticket(old_self.spsc_ticket()) matches Some(enq) && {
            &&& enq.registry() == old_self.spsc_registry()
            &&& enq.ticket() == old_self.spsc_ticket()
            &&& enq.item() == item
            &&& new_view.contains(enq.published_view())
        }
    }

    open spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool {
        &&& old_self.requested_bounded_capacity().is_some()
        &&& new_self.observed_full(old_view, new_view)
        &&& new_self.full_observation() matches Some((tail, head)) && {
            &&& head == new_self.spsc_head_floor()
            &&& tail == 2 * new_self.spsc_ticket()
            &&& tail - head == 2 * old_self.requested_bounded_capacity().unwrap() as int
        }
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& (old_self.requested_bounded_capacity().is_some() ==>
            old_self.spsc_head_floor() <= new_self.spsc_head_floor())
        &&& new_self.spsc_registry() == old_self.spsc_registry()
        &&& new_self.spsc_ticket() == old_self.spsc_ticket()
        &&& (forall |t: int| #[trigger] new_self.enqueued_ticket(t)
            == old_self.enqueued_ticket(t))
    }

    proof fn sink_ready_later(&self, before: ThreadView, after: ThreadView) {
        self.spsc_attached_later(before, after);
    }
}

impl<T, S: SlotStorage<T>> SinkSpec<T> for Producer<T, Multi, S> {
    open spec fn sink_ready(&self, view: ThreadView) -> bool {
        self.mp_sink_ready(view)
    }

    open spec fn sink_budget(&self) -> Option<nat> {
        if self.mp_sink_attached() {
            Some(self.mp_sink_budget() / 2)
        } else {
            Some(0)
        }
    }

    open spec fn sink_always_accepts(&self) -> bool {
        self.mp_sink_attached() && !self.mp_sink_session().is_bounded()
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool {
        &&& old_self.mp_sink_attached()
        &&& new_self.mp_sink_attached()
        &&& new_self.mp_sink_refusal().is_none()
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& new_self.mp_sink_session() == old_self.mp_sink_session()
        &&& new_self.mp_sink_observer() == old_self.mp_sink_observer()
        &&& old_self.mp_sink_budget() >= 2
        &&& new_self.mp_sink_budget() == (old_self.mp_sink_budget() - 2) as nat
        &&& new_self.mp_sink_count() == old_self.mp_sink_count() + 1
        &&& (forall |i: int| i != old_self.mp_sink_count() as int ==>
            #[trigger] new_self.mp_sink_receipt_at(i) == old_self.mp_sink_receipt_at(i))
        &&& new_self.mp_sink_receipt_at(old_self.mp_sink_count() as int) matches Some(r) && {
            &&& old_self.mp_sink_session().published_offer(&r, item)
            &&& r.item() == Some(item)
            &&& r.started_at() == old_view
            &&& r.completed_at() == new_view
            &&& 0 <= r.slot_position()
        }
    }

    open spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        old_view: ThreadView,
        new_view: ThreadView,
    ) -> bool {
        &&& old_self.mp_sink_attached()
        &&& new_self.mp_sink_attached()
        &&& old_self.mp_sink_session().is_bounded()
        &&& new_self.mp_sink_refusal() matches Some(r) && {
            &&& old_self.mp_sink_session().refused_offer(&r, &old_self.mp_sink_observer())
            &&& !r.accepted() && r.item().is_none() && r.full_observation().is_some()
            &&& r.started_at() == old_view
            &&& r.completed_at() == new_view
        }
        &&& new_self.same_handle_as(old_self)
        &&& new_self.requested_bounded_capacity() == old_self.requested_bounded_capacity()
        &&& new_self.mp_sink_session() == old_self.mp_sink_session()
        &&& new_self.mp_sink_observer() == old_self.mp_sink_observer()
        &&& new_self.mp_sink_budget() == old_self.mp_sink_budget()
        &&& new_self.mp_sink_count() == old_self.mp_sink_count()
        &&& (forall |i: int| #[trigger] new_self.mp_sink_receipt_at(i) == old_self.mp_sink_receipt_at(i))
    }

    proof fn sink_ready_later(&self, before: ThreadView, after: ThreadView) {
        self.mp_sink_ready_later(before, after);
    }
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

/// Transfers into a single-producer [`Producer`] preserve handle identity, advance its ticket
/// by `items.len()`, and bind every transferred ticket to its [`SpscEnqueue`] publication receipt.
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
        initial.requested_bounded_capacity().is_some() ==> initial.spsc_head_floor() <= final_sink.spsc_head_floor(),
        final_sink.spsc_registry() == initial.spsc_registry(),
        final_sink.spsc_ticket() == initial.spsc_ticket() + items.len(),
        forall |t: int| !(initial.spsc_ticket() <= t < initial.spsc_ticket() + items.len()) ==>
            #[trigger] final_sink.enqueued_ticket(t) == initial.enqueued_ticket(t),
        forall |i: int| 0 <= i < items.len() ==> {
            let enq_opt = #[trigger] final_sink.enqueued_ticket(initial.spsc_ticket() + i);
            &&& enq_opt matches Some(enq)
            &&& enq.registry() == initial.spsc_registry()
            &&& enq.ticket() == initial.spsc_ticket() + i
            &&& enq.item() == items[i]
        },
{
    let trace = choose |trace: TransferTrace<T, Producer<T, Single, S>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    producer_transfer_advances_trace(initial, final_sink, items, trace);
}

/// Transfers into a single-producer [`Producer`] whose step views are covered by `final_view`
/// also establish `final_view.contains(enq.published_view())` for every transferred ticket.
pub proof fn producer_transfer_published_views<T, S: SlotStorage<T>>(
    initial: Producer<T, Single, S>,
    final_sink: Producer<T, Single, S>,
    items: Seq<T>,
    trace: TransferTrace<T, Producer<T, Single, S>>,
    final_view: ThreadView,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
        forall |i: int| 0 <= i < items.len() ==>
            final_view.contains((#[trigger] trace.step_views[i]).1),
    ensures
        trace.refused matches Some((_, before, after)) ==> {
            &&& final_sink.observed_full(before, after)
            &&& final_sink.full_observation() matches Some((tail, head))
            &&& head == final_sink.spsc_head_floor()
            &&& tail == 2 * final_sink.spsc_ticket()
            &&& initial.requested_bounded_capacity() matches Some(capacity)
            &&& tail - head == 2 * capacity as int
        },
        trace.refused.is_none() && items.len() > 0 ==> final_sink.full_observation().is_none(),
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        initial.requested_bounded_capacity().is_some() ==> initial.spsc_head_floor() <= final_sink.spsc_head_floor(),
        final_sink.spsc_registry() == initial.spsc_registry(),
        final_sink.spsc_ticket() == initial.spsc_ticket() + items.len(),
        forall |t: int| !(initial.spsc_ticket() <= t < initial.spsc_ticket() + items.len()) ==>
            #[trigger] final_sink.enqueued_ticket(t) == initial.enqueued_ticket(t),
        forall |i: int| 0 <= i < items.len() ==> {
            let enq_opt = #[trigger] final_sink.enqueued_ticket(initial.spsc_ticket() + i);
            &&& enq_opt matches Some(enq)
            &&& enq.registry() == initial.spsc_registry()
            &&& enq.ticket() == initial.spsc_ticket() + i
            &&& enq.item() == items[i]
            &&& final_view.contains(enq.published_view())
        },
{
    producer_transfer_advances_trace(initial, final_sink, items, trace);
    if items.len() > 0 {
        let last = (items.len() - 1) as int;
        let step = trace.step_views[last];
        assert(Producer::<T, Single, S>::sink_accepted(
            &trace.states[last], &trace.states[last + 1], items[last], step.0, step.1,
        ));
    }
    assert forall |i: int| 0 <= i < items.len() implies {
        let enq_opt = #[trigger] final_sink.enqueued_ticket(initial.spsc_ticket() + i);
        &&& enq_opt matches Some(enq)
        &&& final_view.contains(enq.published_view())
    } by {
        let step_view = trace.step_views[i];
        let enq = final_sink.enqueued_ticket(initial.spsc_ticket() + i).unwrap();
        assert(step_view.1.contains(enq.published_view()));
        ThreadView::contains_trans(final_view, step_view.1, enq.published_view());
    };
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
        initial.requested_bounded_capacity().is_some() ==> initial.spsc_head_floor() <= final_sink.spsc_head_floor(),
        final_sink.spsc_registry() == initial.spsc_registry(),
        final_sink.spsc_ticket() == initial.spsc_ticket() + items.len(),
        forall |t: int| !(initial.spsc_ticket() <= t < initial.spsc_ticket() + items.len()) ==>
            #[trigger] final_sink.enqueued_ticket(t) == initial.enqueued_ticket(t),
        forall |i: int| 0 <= i < items.len() ==> {
            let enq_opt = #[trigger] final_sink.enqueued_ticket(initial.spsc_ticket() + i);
            &&& enq_opt matches Some(enq)
            &&& enq.registry() == initial.spsc_registry()
            &&& enq.ticket() == initial.spsc_ticket() + i
            &&& enq.item() == items[i]
            &&& trace.step_views[i].1.contains(enq.published_view())
        },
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
        assert forall |i: int| 0 <= i < items.len() implies {
            let enq_opt = #[trigger] final_sink.enqueued_ticket(initial.spsc_ticket() + i);
            &&& enq_opt matches Some(enq)
            &&& enq.registry() == initial.spsc_registry()
            &&& enq.ticket() == initial.spsc_ticket() + i
            &&& enq.item() == items[i]
            &&& trace.step_views[i].1.contains(enq.published_view())
        } by {
            if i < n {
                assert(prefix.step_views[i] == trace.step_views[i]);
                assert(initial.spsc_ticket() + i != trace.states[n].spsc_ticket());
                assert(trace.states[n + 1].enqueued_ticket(initial.spsc_ticket() + i)
                    == trace.states[n].enqueued_ticket(initial.spsc_ticket() + i));
            }
            assert(final_sink.enqueued_ticket(initial.spsc_ticket() + i)
                == trace.states[n + 1].enqueued_ticket(initial.spsc_ticket() + i));
        };
    }
}

/// Transfers into a multi-producer [`Producer`] preserve handle, session, and observer identity,
/// deduct `2 * items.len()` from the attached cycle budget, and record an authentic
/// [`MpOfferReceipt`](crate::queues::MpOfferReceipt) for every transferred item in order.
pub proof fn mp_producer_transfer_publishes<T, S: SlotStorage<T>>(
    initial: Producer<T, Multi, S>,
    final_sink: Producer<T, Multi, S>,
    items: Seq<T>,
)
    requires
        initial.mp_sink_attached(),
        sink_transferred_from(initial, final_sink, items),
    ensures
        final_sink.mp_sink_attached(),
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        final_sink.mp_sink_session() == initial.mp_sink_session(),
        final_sink.mp_sink_observer() == initial.mp_sink_observer(),
        initial.mp_sink_budget() >= (2 * items.len()) as nat,
        final_sink.mp_sink_budget() == (initial.mp_sink_budget() - (2 * items.len()) as nat) as nat,
        final_sink.mp_sink_count() == initial.mp_sink_count() + items.len(),
        forall |i: int| !(initial.mp_sink_count() as int <= i < initial.mp_sink_count() as int + items.len()) ==>
            #[trigger] final_sink.mp_sink_receipt_at(i) == initial.mp_sink_receipt_at(i),
        forall |i: int| 0 <= i < items.len() ==> {
            let r_opt = #[trigger] final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i);
            &&& r_opt matches Some(r)
            &&& initial.mp_sink_session().published_offer(&r, items[i])
            &&& r.item() == Some(items[i])
            &&& 0 <= r.slot_position()
        },
{
    let trace = choose |trace: TransferTrace<T, Producer<T, Multi, S>>|
        #[trigger] sink_transferred(initial, final_sink, items, trace);
    mp_producer_transfer_publishes_trace(initial, final_sink, items, trace);
}

/// Transfers into a multi-producer [`Producer`] whose step views are covered by `final_view`
/// also establish `final_view.contains(r.completed_at())` for every transferred receipt.
pub proof fn mp_producer_transfer_published_views<T, S: SlotStorage<T>>(
    initial: Producer<T, Multi, S>,
    final_sink: Producer<T, Multi, S>,
    items: Seq<T>,
    trace: TransferTrace<T, Producer<T, Multi, S>>,
    final_view: ThreadView,
)
    requires
        initial.mp_sink_attached(),
        sink_transferred(initial, final_sink, items, trace),
        forall |i: int| 0 <= i < items.len() ==>
            final_view.contains((#[trigger] trace.step_views[i]).1),
    ensures
        !initial.mp_sink_session().is_bounded() ==> trace.refused.is_none(),
        trace.refused matches Some((_, before, after)) ==> {
            &&& final_sink.mp_sink_refusal() matches Some(r)
            &&& initial.mp_sink_session().refused_offer(&r, &initial.mp_sink_observer())
            &&& !r.accepted() && r.item().is_none() && r.full_observation().is_some()
            &&& r.started_at() == before
            &&& r.completed_at() == after
        },
        trace.refused.is_none() && items.len() > 0 ==> final_sink.mp_sink_refusal().is_none(),
        final_sink.mp_sink_attached(),
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        final_sink.mp_sink_session() == initial.mp_sink_session(),
        final_sink.mp_sink_observer() == initial.mp_sink_observer(),
        initial.mp_sink_budget() >= (2 * items.len()) as nat,
        final_sink.mp_sink_budget() == (initial.mp_sink_budget() - (2 * items.len()) as nat) as nat,
        final_sink.mp_sink_count() == initial.mp_sink_count() + items.len(),
        forall |i: int| !(initial.mp_sink_count() as int <= i < initial.mp_sink_count() as int + items.len()) ==>
            #[trigger] final_sink.mp_sink_receipt_at(i) == initial.mp_sink_receipt_at(i),
        forall |i: int| 0 <= i < items.len() ==> {
            let r_opt = #[trigger] final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i);
            &&& r_opt matches Some(r)
            &&& initial.mp_sink_session().published_offer(&r, items[i])
            &&& r.item() == Some(items[i])
            &&& 0 <= r.slot_position()
            &&& r.started_at() == trace.step_views[i].0
            &&& r.completed_at() == trace.step_views[i].1
            &&& final_view.contains(r.completed_at())
        },
{
    mp_producer_transfer_publishes_trace(initial, final_sink, items, trace);
    if items.len() > 0 {
        let last = (items.len() - 1) as int;
        let step = trace.step_views[last];
        assert(Producer::<T, Multi, S>::sink_accepted(
            &trace.states[last], &trace.states[last + 1], items[last], step.0, step.1,
        ));
    }
    assert forall |i: int| 0 <= i < items.len() implies {
        let r_opt = #[trigger] final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i);
        &&& r_opt matches Some(r)
        &&& final_view.contains(r.completed_at())
    } by {
        let step_view = trace.step_views[i];
        let r = final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i).unwrap();
        assert(r.completed_at() == step_view.1);
    };
}

proof fn mp_producer_transfer_publishes_trace<T, S: SlotStorage<T>>(
    initial: Producer<T, Multi, S>,
    final_sink: Producer<T, Multi, S>,
    items: Seq<T>,
    trace: TransferTrace<T, Producer<T, Multi, S>>,
)
    requires
        initial.mp_sink_attached(),
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink.mp_sink_attached(),
        final_sink.same_handle_as(&initial),
        final_sink.requested_bounded_capacity() == initial.requested_bounded_capacity(),
        final_sink.mp_sink_session() == initial.mp_sink_session(),
        final_sink.mp_sink_observer() == initial.mp_sink_observer(),
        initial.mp_sink_budget() >= (2 * items.len()) as nat,
        final_sink.mp_sink_budget() == (initial.mp_sink_budget() - (2 * items.len()) as nat) as nat,
        final_sink.mp_sink_count() == initial.mp_sink_count() + items.len(),
        forall |i: int| !(initial.mp_sink_count() as int <= i < initial.mp_sink_count() as int + items.len()) ==>
            #[trigger] final_sink.mp_sink_receipt_at(i) == initial.mp_sink_receipt_at(i),
        forall |i: int| 0 <= i < items.len() ==> {
            let r_opt = #[trigger] final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i);
            &&& r_opt matches Some(r)
            &&& initial.mp_sink_session().published_offer(&r, items[i])
            &&& r.item() == Some(items[i])
            &&& 0 <= r.slot_position()
            &&& r.started_at() == trace.step_views[i].0
            &&& r.completed_at() == trace.step_views[i].1
        },
    decreases items.len(),
{
    if items.len() == 0 {
        if trace.refused.is_none() {
            initial.same_handle_refl();
        }
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(Producer::<T, Multi, S>::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        mp_producer_transfer_publishes_trace(initial, trace.states[n], items.subrange(0, n), prefix);
        trace.states[n + 1].same_handle_trans(&trace.states[n], &initial);
        if trace.refused.is_some() {
            final_sink.same_handle_trans(&trace.states[n + 1], &initial);
        }
        assert forall |i: int| 0 <= i < items.len() implies {
            let r_opt = #[trigger] final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i);
            &&& r_opt matches Some(r)
            &&& initial.mp_sink_session().published_offer(&r, items[i])
            &&& r.item() == Some(items[i])
            &&& 0 <= r.slot_position()
            &&& r.started_at() == trace.step_views[i].0
            &&& r.completed_at() == trace.step_views[i].1
        } by {
            if i < n {
                assert(prefix.step_views[i] == trace.step_views[i]);
                assert(initial.mp_sink_count() as int + i != trace.states[n].mp_sink_count() as int);
                assert(trace.states[n + 1].mp_sink_receipt_at(initial.mp_sink_count() as int + i)
                    == trace.states[n].mp_sink_receipt_at(initial.mp_sink_count() as int + i));
            }
            assert(final_sink.mp_sink_receipt_at(initial.mp_sink_count() as int + i)
                == trace.states[n + 1].mp_sink_receipt_at(initial.mp_sink_count() as int + i));
        };
    }
}

} // verus!
