// verus: proven
//! Live multi-producer session types and constructor-rooted activation proofs.

use super::super::{Consumer, Multi, Producer, Queue, Role, SlotStorage};
use crate::collections::vec_support::allocated_capacity;
use crate::queues::chunk::Chunk;
use crate::queues::chunk::returned::Published;
use crate::queues::core::assembly::activation::{
    BoundedHandleStart, GrowingDetached, GrowingStart,
};
use crate::queues::core::assembly::mp_reserve::{published_item, published_on_tail, published_pos};
use crate::queues::queue_utils::{MAX_SIZE, RESIZING};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id, budget_join, budget_split, obs_floor, obs_id,
    obs_weight, retired_weight,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, CycleObserver, HeadRead, LiveLease, LiveShared, ObserverShare,
    advance_observer_with_head, authenticate_pub_unique, distinct_pub_positions,
    enter_peer_observer as live_enter_peer_observer,
    enter_peer_observer_at_head as live_enter_peer_observer_at_head, fifo_order_positions,
    leave_observer as live_leave_observer,
    observe_head_from_consumer as live_observe_head_from_consumer,
    reclaim_observer_share as live_reclaim_observer_share,
    slide_cycle_floor_pair as live_slide_cycle_floor_pair,
    slide_cycle_floor_sole as live_slide_cycle_floor_sole, start_live_bounded, start_live_growing,
    tail_read_budget_upper_bound,
};
use crate::queues::sp_access::verus::multi_producer::observations::{
    self, PubPosTok, PubReceipt, StartBound, TailRead,
};
use crate::queues::sp_access::verus::producer_state_valid;
use crate::queues::verus::chunk_window::RingInvariant;
use crate::queues::verus::queue_utils::rounded_slots_is_power_of_two;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::marker::PhantomData;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// Full signed 64-bit ticket wrap period in counter units (`2^64`).
pub spec const MP_TICKET_PERIOD: int = 0x1_0000_0000_0000_0000;

/// Shared live multi-producer session tying a queue's `Core` to its objective MP invariant
/// and optional growing-mode chunk recycler ring.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpLiveSession<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked shared: LiveShared<T, S>,
    pub(in crate::queues) tracked ring: Option<RingInvariant<Chunk<T, S>>>,
    pub(in crate::queues) ghost head_chunk_id: CellId,
}

/// Renewable per-observation cycle budget for multi-producer claims and resizes.
pub tracked struct MpCycleBudget {
    pub(in crate::queues) tracked inner: CycleBudgetTok,
}

/// Registered per-producer observation floor and quorum-share token.
pub tracked struct MpCycleObserver {
    pub(in crate::queues) tracked inner: CycleObserver,
}

/// Retired observer quorum share returned by `leave_observer` and reclaimable by an active observer.
pub tracked struct MpObserverShare {
    pub(in crate::queues) tracked inner: ObserverShare,
}

/// Authenticated observation of the consumer head position on an `MpLiveSession`.
pub tracked struct MpHeadObservation {
    pub(in crate::queues) tracked inner: HeadRead,
}

/// Sole-consumer cursor and head progress handle synchronized with an `MpLiveSession`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpConsumerHead<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked inner: ConsumerCursor<T, S>,
}

/// Authenticated verification receipt for one `Producer<T, Multi, S>::offer` call.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpOfferReceipt<T, S: SlotStorage<T>> {
    pub(in crate::queues) ghost tail_word: CellId,
    pub(in crate::queues) ghost start_view: ThreadView,
    pub(in crate::queues) ghost end_view: ThreadView,
    pub(in crate::queues) ghost position: int,
    pub(in crate::queues) ghost item: Option<T>,
    pub(in crate::queues) tracked pub_receipt: Option<PubReceipt<T>>,
    pub(in crate::queues) tracked pos_tok: Option<PubPosTok>,
    pub(in crate::queues) tracked start_bound: Option<StartBound>,
    pub(in crate::queues) tracked end_read: Option<TailRead>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
}

/// Authenticated verification receipts for one `Producer<T, Multi, S>::fill` call.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpFillReceipt<T, S: SlotStorage<T>> {
    pub(in crate::queues) ghost tail_word: CellId,
    pub(in crate::queues) ghost start_view: ThreadView,
    pub(in crate::queues) ghost end_view: ThreadView,
    pub(in crate::queues) ghost count: nat,
    pub(in crate::queues) ghost entries: Map<int, (int, T)>,
    pub(in crate::queues) tracked pub_receipts: Map<int, PubReceipt<T>>,
    pub(in crate::queues) tracked pos_toks: Map<int, PubPosTok>,
    pub(in crate::queues) tracked start_bound: Option<StartBound>,
    pub(in crate::queues) tracked end_read: Option<TailRead>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
}

proof fn extract_fill_auth<T, S: SlotStorage<T>>(
    key: crate::queues::sp_access::verus::multi_producer::live::LiveKey<T, S>,
    tracked mut events: Map<int, Published<S, Chunk<T, S>>>,
    incoming: Seq<T>,
    end_view: ThreadView,
    n: nat,
) -> (tracked out: (Map<int, PubReceipt<T>>, Map<int, PubPosTok>))
    requires
        n <= incoming.len(),
        forall |i: int| #[trigger] events.contains_key(i) <==> 0 <= i < n,
        forall |i: int| #[trigger] events.contains_key(i) ==> {
            let sent = events[i];
            let p = published_pos(sent);
            &&& 0 <= p
            &&& observations::pub_issued(sent.auth.0, key.pub_log)
            &&& sent.auth.0.1@.0 == p
            &&& sent.auth.0.1@.3 == incoming[i]
            &&& end_view.contains(sent.auth.0.1@.4)
            &&& sent.auth.1.instance_id() == key.pub_slots.id()
            &&& sent.auth.1.element() == p
        },
    ensures
        forall |i: int| #[trigger] out.0.contains_key(i) <==> 0 <= i < n,
        forall |i: int| #[trigger] out.1.contains_key(i) <==> 0 <= i < n,
        forall |i: int| 0 <= i < n ==> {
            let p = published_pos(events[i]);
            &&& #[trigger] out.0.contains_key(i)
            &&& out.1.contains_key(i)
            &&& observations::pub_issued(out.0[i], key.pub_log)
            &&& out.0[i].1@.0 == p
            &&& out.0[i].1@.3 == incoming[i]
            &&& end_view.contains(out.0[i].1@.4)
            &&& out.1[i].instance_id() == key.pub_slots.id()
            &&& out.1[i].element() == p
        },
    decreases n,
{
    if n == 0 {
        return (Map::tracked_empty(), Map::tracked_empty());
    }
    let last = (n - 1) as int;
    assert(events.contains_key(last));
    let tracked sent = events.tracked_remove(last);
    let tracked Published { auth: (pr, pt), .. } = sent;
    let tracked (mut prs, mut pts) = extract_fill_auth(key, events, incoming, end_view, (n - 1) as nat);
    prs.tracked_insert(last, pr);
    pts.tracked_insert(last, pt);
    (prs, pts)
}

impl<T, S: SlotStorage<T>> MpLiveSession<T, S> {
    /// Whether this live session belongs to `producer`'s underlying queue.
    pub closed spec fn matches_producer(&self, producer: &Producer<T, Multi, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(r),
            None => None,
        };
        &&& (*producer.arc()).live_mp_ready(&self.shared, ring)
        &&& (*producer.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared.constant().observer.is_none()
    }

    /// Whether this live session belongs to `consumer`'s underlying queue.
    pub closed spec fn matches_consumer<C: Role>(&self, consumer: &Consumer<T, C, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(r),
            None => None,
        };
        &&& (*consumer.arc()).live_mp_ready(&self.shared, ring)
        &&& (*consumer.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared.constant().observer.is_none()
    }

    /// Whether this live session belongs to `queue`'s underlying core.
    pub closed spec fn matches_queue<C: Role>(&self, queue: &Queue<T, Multi, C, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(r),
            None => None,
        };
        &&& (*queue.arc()).live_mp_ready(&self.shared, ring)
        &&& (*queue.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared.constant().observer.is_none()
    }

    /// Whether the underlying queue is bounded.
    pub closed spec fn is_bounded(&self) -> bool {
        self.shared.constant().words.bounded()
    }

    /// The queue's configured credit window in counter units.
    pub closed spec fn window(&self) -> int {
        self.shared.constant().words.window() as int
    }

    /// Whether `budget` belongs to this session's cycle budget instance.
    pub closed spec fn owns_budget(&self, budget: &MpCycleBudget) -> bool {
        budget_id(budget.inner) == self.shared.constant().cycle.id()
    }

    /// Whether `observer` is ready for observations at `view`.
    pub closed spec fn observer_ready(&self, observer: &MpCycleObserver, view: ThreadView) -> bool {
        self.shared.constant().observer_ready(observer.inner, view)
    }

    /// Whether `retired` is a retired observer quorum share from this session.
    pub closed spec fn owns_observer_share(&self, retired: &MpObserverShare) -> bool {
        retired.inner.token.instance_id() == self.shared.constant().cycle.id()
    }

    /// Whether `head_obs` is an authenticated head observation valid for `observer`.
    pub closed spec fn head_observation_ok(
        &self,
        head_obs: &MpHeadObservation,
        observer: &MpCycleObserver,
    ) -> bool {
        self.shared.constant().head_read_ok(head_obs.inner, observer.inner)
    }

    /// Whether `head` is a ready sole-consumer cursor for this session at `view`.
    pub closed spec fn consumer_head_ready(
        &self,
        head: &MpConsumerHead<T, S>,
        view: ThreadView,
    ) -> bool {
        let key = self.shared.constant();
        let meta = head.inner.gen_receipt.1@.1;
        &&& key.consumer_cursor_ready(head.inner, view)
        &&& head.inner.head_tok@.head_pos == 2 * head.inner.head_tok@.gen_consumed
        &&& (key.words.bounded() ==> {
            &&& meta.pointer == key.first_pointer
            &&& meta.owner.1@ == key.bounded_lease.unwrap()
            &&& meta.owner.0.is_none()
        })
        &&& (!key.words.bounded() ==> {
            &&& head.inner.head_chunk matches Some(hc) && hc.id() == self.head_chunk_id
            &&& meta.owner.0 == Some(meta.owner.1@)
        })
        &&& meta.owner.1@.binds(meta.pointer)
        &&& meta.owner.1@.chunk_value().slot_values().len() == key.slots
        &&& meta.key.slots() == key.slots
    }

    /// Whether an offer receipt authentically published `item` on this session's queue.
    pub closed spec fn published_offer(&self, receipt: &MpOfferReceipt<T, S>, item: T) -> bool {
        let key = self.shared.constant();
        &&& receipt.tail_word == key.words.tail()
        &&& receipt.item == Some(item)
        &&& 0 <= receipt.position
        &&& receipt.end_view.contains(receipt.start_view)
        &&& receipt.pub_receipt matches Some(pr)
            && observations::pub_issued(pr, key.pub_log)
            && pr.1@.0 == receipt.position
            && pr.1@.3 == item
            && receipt.end_view.contains(pr.1@.4)
        &&& receipt.pos_tok matches Some(pt)
            && pt.instance_id() == key.pub_slots.id()
            && pt.element() == receipt.position
        &&& receipt.start_bound matches Some(sb)
            && observations::start_bound_issued(sb, key.start_bounds)
            && sb.1@.0 == receipt.start_view
            && sb.1@.2 == 2 * receipt.position
        &&& receipt.end_read matches Some(er)
            && observations::issued(er, key.tail_reads)
            && receipt.end_view.contains(er.1@.0.observation().seen)
            && 2 * receipt.position + 1 <= er.1@.1
    }

    /// Whether a fill receipt authentically bound `moved` published items and call boundaries to this session.
    pub closed spec fn published_fill(&self, receipt: &MpFillReceipt<T, S>, moved: nat) -> bool {
        let key = self.shared.constant();
        &&& receipt.tail_word == key.words.tail()
        &&& receipt.count == moved
        &&& receipt.end_view.contains(receipt.start_view)
        &&& (moved > 0 ==> {
            &&& receipt.entries.contains_key(0)
            &&& receipt.entries.contains_key((moved - 1) as int)
            &&& receipt.start_bound matches Some(sb)
                && observations::start_bound_issued(sb, key.start_bounds)
                && sb.1@.0 == receipt.start_view
                && sb.1@.2 == 2 * receipt.entries[0].0
            &&& receipt.end_read matches Some(er)
                && observations::issued(er, key.tail_reads)
                && receipt.end_view.contains(er.1@.0.observation().seen)
                && 2 * receipt.entries[(moved - 1) as int].0 + 1 <= er.1@.1
        })
    }

    /// Whether a fill receipt authentically published `item` at input index `idx` on this session's queue.
    pub closed spec fn published_fill_at(
        &self,
        receipt: &MpFillReceipt<T, S>,
        idx: int,
        item: T,
    ) -> bool {
        let key = self.shared.constant();
        &&& receipt.tail_word == key.words.tail()
        &&& receipt.entries.contains_key(idx)
        &&& receipt.entries[idx].1 == item
        &&& 0 <= receipt.entries[idx].0
        &&& receipt.pub_receipts.contains_key(idx)
        &&& observations::pub_issued(receipt.pub_receipts[idx], key.pub_log)
        &&& receipt.pub_receipts[idx].1@.0 == receipt.entries[idx].0
        &&& receipt.pub_receipts[idx].1@.3 == item
        &&& receipt.end_view.contains(receipt.pub_receipts[idx].1@.4)
        &&& receipt.pos_toks.contains_key(idx)
        &&& receipt.pos_toks[idx].instance_id() == key.pub_slots.id()
        &&& receipt.pos_toks[idx].element() == receipt.entries[idx].0
    }

    /// The invariant namespace of this live session.
    pub closed spec fn namespace(&self) -> int {
        self.shared.namespace()
    }

    /// Transfers `matches_queue` to any producer issued by the same queue.
    pub proof fn bind_producer<C: Role>(
        &self,
        queue: &Queue<T, Multi, C, S>,
        producer: &Producer<T, Multi, S>,
    )
        requires
            self.matches_queue(queue),
            queue.issued_producer(producer),
        ensures
            self.matches_producer(producer),
    {
        queue.producer_origin(producer);
    }

    /// Transfers `matches_producer` to a clone of an already-bound producer handle.
    pub proof fn bind_cloned_producer(
        &self,
        origin: &Producer<T, Multi, S>,
        cloned: &Producer<T, Multi, S>,
    )
        requires
            self.matches_producer(origin),
            origin.shares_producer(cloned),
        ensures
            self.matches_producer(cloned),
    {
        origin.shared_origin(cloned);
    }

    /// Transfers `matches_queue` to any consumer issued by the same queue.
    pub proof fn bind_consumer<C: Role>(
        &self,
        queue: &Queue<T, Multi, C, S>,
        consumer: &Consumer<T, C, S>,
    )
        requires
            self.matches_queue(queue),
            queue.issued_consumer(consumer),
        ensures
            self.matches_consumer(consumer),
    {
        queue.consumer_origin(consumer);
    }

    /// Transfers `matches_consumer` to a clone of an already-bound multi-consumer handle.
    pub proof fn bind_cloned_consumer(
        &self,
        origin: &Consumer<T, Multi, S>,
        cloned: &Consumer<T, Multi, S>,
    )
        requires
            self.matches_consumer(origin),
            origin.shares_consumer(cloned),
        ensures
            self.matches_consumer(cloned),
    {
        origin.shared_origin(cloned);
    }

    /// Registers a peer producer observer from any active observer (at any floor `>= 0`),
    /// splitting the existing observer's quorum share in half.
    pub proof fn enter_peer_observer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked existing: MpCycleObserver,
        view: ThreadView,
    ) -> (tracked out: (MpCycleObserver, MpCycleObserver))
        requires
            self.observer_ready(&existing, view),
        ensures
            self.observer_ready(&out.0, view),
            self.observer_ready(&out.1, view),
            out.0.id() == existing.id(),
            out.0.floor() == existing.floor(),
            out.0.share() == existing.share() / (2 as real),
            out.0.is_initial() == existing.is_initial(),
            out.1.id() != out.0.id(),
            out.1.floor() == existing.floor(),
            out.1.share() == existing.share() / (2 as real),
            out.1.is_initial() == existing.is_initial(),
        opens_invariants [self.namespace()]
    {
        let tracked (kept, peer) = live_enter_peer_observer(&self.shared, credit, existing.inner, view);
        (MpCycleObserver { inner: kept }, MpCycleObserver { inner: peer })
    }

    /// Registers a peer producer observer directly anchored at a freshly observed head position.
    pub proof fn enter_peer_observer_at_head(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked existing: MpCycleObserver,
        tracked head_obs: MpHeadObservation,
        view: ThreadView,
    ) -> (tracked out: (MpCycleObserver, MpCycleObserver))
        requires
            self.observer_ready(&existing, view),
            self.head_observation_ok(&head_obs, &existing),
            view.contains(head_obs.seen_at()),
        ensures
            self.observer_ready(&out.0, view),
            self.observer_ready(&out.1, view),
            out.0.id() == existing.id(),
            out.0.floor() == existing.floor(),
            out.0.share() == existing.share() / (2 as real),
            out.1.id() != out.0.id(),
            out.1.floor() == head_obs.position(),
            out.1.share() == existing.share() / (2 as real),
        opens_invariants [self.namespace()]
    {
        let tracked (kept, peer) = live_enter_peer_observer_at_head(
            &self.shared, credit, existing.inner, head_obs.inner, view,
        );
        (MpCycleObserver { inner: kept }, MpCycleObserver { inner: peer })
    }

    /// Advances an active observer to a freshly observed head position.
    pub proof fn advance_observer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs: MpCycleObserver,
        tracked head_obs: MpHeadObservation,
        view: ThreadView,
    ) -> (tracked next: MpCycleObserver)
        requires
            self.observer_ready(&obs, view),
            self.head_observation_ok(&head_obs, &obs),
            view.contains(head_obs.seen_at()),
        ensures
            self.observer_ready(&next, view),
            next.id() == obs.id(),
            next.floor() == head_obs.position(),
            next.share() == obs.share(),
            next.is_sole() == obs.is_sole(),
        opens_invariants [self.namespace()]
    {
        let tracked inner = advance_observer_with_head(
            &self.shared, credit, obs.inner, head_obs.inner, view,
        );
        MpCycleObserver { inner }
    }

    /// Retires an observer and returns its quorum share for reclamation.
    pub proof fn leave_observer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs: MpCycleObserver,
        view: ThreadView,
    ) -> (tracked retired: MpObserverShare)
        requires
            self.observer_ready(&obs, view),
        ensures
            self.owns_observer_share(&retired),
            retired.share() == obs.share(),
        opens_invariants [self.namespace()]
    {
        let tracked inner = live_leave_observer(&self.shared, credit, obs.inner);
        MpObserverShare { inner }
    }

    /// Reclaims a retired observer's quorum share into an active observer.
    pub proof fn reclaim_observer_share(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs: MpCycleObserver,
        tracked retired: MpObserverShare,
        view: ThreadView,
    ) -> (tracked next: MpCycleObserver)
        requires
            self.observer_ready(&obs, view),
            self.owns_observer_share(&retired),
        ensures
            self.observer_ready(&next, view),
            next.id() == obs.id(),
            next.floor() == obs.floor(),
            next.share() == obs.share() + retired.share(),
        opens_invariants [self.namespace()]
    {
        let tracked inner = live_reclaim_observer_share(
            &self.shared, credit, obs.inner, retired.inner, view,
        );
        MpCycleObserver { inner }
    }

    /// Mints an authenticated head observation from the consumer head's latest published position.
    pub proof fn observe_head_from_consumer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>,
        tracked obs: &MpCycleObserver,
        view: ThreadView,
    ) -> (tracked head_obs: MpHeadObservation)
        requires
            self.consumer_head_ready(head, view),
            self.observer_ready(obs, view),
        ensures
            self.head_observation_ok(&head_obs, obs),
            head_obs.position() == head.head_pos(),
            head_obs.seen_at() == head.head_view(),
            view.contains(head_obs.seen_at()),
        opens_invariants [self.namespace()]
    {
        let tracked inner = live_observe_head_from_consumer(
            &self.shared, credit, &head.inner.head_tok, &obs.inner,
        );
        MpHeadObservation { inner }
    }

    /// Slides the shared cycle floor up to `new_floor` when a sole observer holds the full quorum,
    /// returning exact replenished budget `(new_floor - old(head).cycle_floor()) as nat`.
    pub proof fn slide_cycle_floor_sole(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs: &mut MpCycleObserver,
        tracked head: &mut MpConsumerHead<T, S>,
        new_floor: int,
        view: ThreadView,
    ) -> (tracked replenished: MpCycleBudget)
        requires
            self.observer_ready(old(obs), view),
            old(obs).is_sole(),
            self.consumer_head_ready(old(head), view),
            old(head).cycle_floor() <= new_floor <= old(obs).floor(),
            new_floor <= old(head).head_pos(),
        ensures
            self.observer_ready(final(obs), view),
            final(obs).id() == old(obs).id(),
            final(obs).floor() == old(obs).floor(),
            final(obs).share() == old(obs).share(),
            final(obs).is_sole(),
            self.consumer_head_ready(final(head), view),
            final(head).head_pos() == old(head).head_pos(),
            final(head).head_view() == old(head).head_view(),
            final(head).gen_consumed() == old(head).gen_consumed(),
            final(head).gen_stamp() == old(head).gen_stamp(),
            final(head).cycle_floor() == new_floor,
            self.owns_budget(&replenished),
            replenished.remaining() == (new_floor - old(head).cycle_floor()) as nat,
        opens_invariants [self.namespace()]
    {
        let tracked inner = live_slide_cycle_floor_sole(
            &self.shared, credit, &mut obs.inner, &mut head.inner.head_tok, new_floor,
        );
        MpCycleBudget { inner }
    }

    /// Slides the shared cycle floor up to `new_floor` when two observers hold shares summing to `1`,
    /// returning exact replenished budget `(new_floor - old(head).cycle_floor()) as nat`.
    pub proof fn slide_cycle_floor_pair(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs1: MpCycleObserver,
        tracked obs2: MpCycleObserver,
        tracked head: &mut MpConsumerHead<T, S>,
        new_floor: int,
        view: ThreadView,
    ) -> (tracked out: (MpCycleObserver, MpCycleObserver, MpCycleBudget))
        requires
            self.observer_ready(&obs1, view),
            self.observer_ready(&obs2, view),
            obs1.share() + obs2.share() == (1 as real),
            self.consumer_head_ready(old(head), view),
            old(head).cycle_floor() <= new_floor <= obs1.floor(),
            new_floor <= obs2.floor(),
            new_floor <= old(head).head_pos(),
        ensures
            self.observer_ready(&out.0, view),
            out.0.id() == obs1.id(),
            out.0.floor() == obs1.floor(),
            out.0.share() == obs1.share(),
            self.observer_ready(&out.1, view),
            out.1.id() == obs2.id(),
            out.1.floor() == obs2.floor(),
            out.1.share() == obs2.share(),
            self.consumer_head_ready(final(head), view),
            final(head).head_pos() == old(head).head_pos(),
            final(head).head_view() == old(head).head_view(),
            final(head).gen_consumed() == old(head).gen_consumed(),
            final(head).gen_stamp() == old(head).gen_stamp(),
            final(head).cycle_floor() == new_floor,
            self.owns_budget(&out.2),
            out.2.remaining() == (new_floor - old(head).cycle_floor()) as nat,
        opens_invariants [self.namespace()]
    {
        let tracked (o1, o2, extra) = live_slide_cycle_floor_pair(
            &self.shared, credit, obs1.inner, obs2.inner, &mut head.inner.head_tok, new_floor,
        );
        (MpCycleObserver { inner: o1 }, MpCycleObserver { inner: o2 }, MpCycleBudget { inner: extra })
    }

    /// Global FIFO ordering between two sequential `offer` calls.
    pub proof fn fifo_order_offer_offer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &MpOfferReceipt<T, S>,
        first_item: T,
        tracked second: &MpOfferReceipt<T, S>,
        second_item: T,
    )
        requires
            self.published_offer(first, first_item),
            self.published_offer(second, second_item),
            second.started_at().contains(first.completed_at()),
        ensures
            first.slot_position() < second.slot_position(),
        opens_invariants [self.namespace()]
    {
        let tracked er1 = first.end_read.tracked_borrow();
        let tracked sb2 = second.start_bound.tracked_borrow();
        ThreadView::contains_trans(second.start_view, first.end_view, er1.1@.0.observation().seen);
        fifo_order_positions(
            &self.shared, credit, er1, sb2, first.position, second.position,
        );
    }

    /// Global FIFO ordering from an `offer` call to a subsequent non-empty `fill` call.
    pub proof fn fifo_order_offer_fill(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &MpOfferReceipt<T, S>,
        first_item: T,
        tracked second: &MpFillReceipt<T, S>,
        moved: nat,
    )
        requires
            self.published_offer(first, first_item),
            self.published_fill(second, moved),
            moved > 0,
            second.started_at().contains(first.completed_at()),
        ensures
            first.slot_position() < second.slot_position(0),
        opens_invariants [self.namespace()]
    {
        let tracked er1 = first.end_read.tracked_borrow();
        let tracked sb2 = second.start_bound.tracked_borrow();
        ThreadView::contains_trans(second.start_view, first.end_view, er1.1@.0.observation().seen);
        fifo_order_positions(
            &self.shared, credit, er1, sb2, first.position, second.entries[0].0,
        );
    }

    /// Global FIFO ordering from a non-empty `fill` call to a subsequent `offer` call.
    pub proof fn fifo_order_fill_offer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &MpFillReceipt<T, S>,
        moved: nat,
        tracked second: &MpOfferReceipt<T, S>,
        second_item: T,
    )
        requires
            self.published_fill(first, moved),
            moved > 0,
            self.published_offer(second, second_item),
            second.started_at().contains(first.completed_at()),
        ensures
            first.slot_position((moved - 1) as int) < second.slot_position(),
        opens_invariants [self.namespace()]
    {
        let tracked er1 = first.end_read.tracked_borrow();
        let tracked sb2 = second.start_bound.tracked_borrow();
        ThreadView::contains_trans(second.start_view, first.end_view, er1.1@.0.observation().seen);
        fifo_order_positions(
            &self.shared, credit, er1, sb2, first.entries[(moved - 1) as int].0, second.position,
        );
    }

    /// Global FIFO ordering between two sequential non-empty `fill` calls.
    pub proof fn fifo_order_fill_fill(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &MpFillReceipt<T, S>,
        moved1: nat,
        tracked second: &MpFillReceipt<T, S>,
        moved2: nat,
    )
        requires
            self.published_fill(first, moved1),
            self.published_fill(second, moved2),
            moved1 > 0,
            moved2 > 0,
            second.started_at().contains(first.completed_at()),
        ensures
            first.slot_position((moved1 - 1) as int) < second.slot_position(0),
        opens_invariants [self.namespace()]
    {
        let tracked er1 = first.end_read.tracked_borrow();
        let tracked sb2 = second.start_bound.tracked_borrow();
        ThreadView::contains_trans(second.start_view, first.end_view, er1.1@.0.observation().seen);
        fifo_order_positions(
            &self.shared, credit, er1, sb2,
            first.entries[(moved1 - 1) as int].0, second.entries[0].0,
        );
    }

    /// Concurrent distinctness: two live offer receipts from the same queue always occupy distinct
    /// logical positions, even when carrying identical payload values.
    pub proof fn distinct_offer_positions(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &mut MpOfferReceipt<T, S>,
        first_item: T,
        tracked second: &MpOfferReceipt<T, S>,
        second_item: T,
    )
        requires
            self.published_offer(old(first), first_item),
            self.published_offer(second, second_item),
        ensures
            self.published_offer(final(first), first_item),
            final(first).accepted() == old(first).accepted(),
            final(first).slot_position() == old(first).slot_position(),
            final(first).started_at() == old(first).started_at(),
            final(first).completed_at() == old(first).completed_at(),
            final(first).item() == old(first).item(),
            old(first).slot_position() != second.slot_position(),
        opens_invariants [self.namespace()]
    {
        let tracked tok1 = first.pos_tok.tracked_take();
        let tracked tok2 = second.pos_tok.tracked_borrow();
        let tracked tok1_back = distinct_pub_positions(&self.shared, credit, tok1, tok2);
        first.pos_tok = Some(tok1_back);
    }

    /// Authenticates that any two offer receipts naming the same logical slot position agree on the published item.
    pub proof fn published_item_unique(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked first: &MpOfferReceipt<T, S>,
        first_item: T,
        tracked second: &MpOfferReceipt<T, S>,
        second_item: T,
    )
        requires
            self.published_offer(first, first_item),
            self.published_offer(second, second_item),
            first.slot_position() == second.slot_position(),
        ensures
            first_item == second_item,
        opens_invariants [self.namespace()]
    {
        let tracked pr1 = first.pub_receipt.tracked_borrow();
        let tracked pr2 = second.pub_receipt.tracked_borrow();
        authenticate_pub_unique(&self.shared, credit, pr1, pr2);
    }

    /// Bounds an accepted offer's logical position from above using the caller's held budget share
    /// and consumer `cycle_floor`.
    pub proof fn offer_position_budget_bound(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>,
        tracked budget: &MpCycleBudget,
        tracked receipt: &MpOfferReceipt<T, S>,
        item: T,
        view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            self.published_offer(receipt, item),
        ensures
            2 * receipt.slot_position() + 1 <= head.cycle_floor()
                + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int),
        opens_invariants [self.namespace()]
    {
        let tracked er = receipt.end_read.tracked_borrow();
        tail_read_budget_upper_bound(&self.shared, credit, &head.inner.head_tok, &budget.inner, er);
    }

    /// Advances a ready observer witness to any later thread view.
    pub proof fn observer_ready_monotonic(
        &self,
        obs: &MpCycleObserver,
        old_view: ThreadView,
        new_view: ThreadView,
    )
        requires
            self.observer_ready(obs, old_view),
            new_view.contains(old_view),
        ensures
            self.observer_ready(obs, new_view),
    {
        ThreadView::contains_trans(new_view, old_view, self.shared.constant().base);
        if let Some(hr) = obs.inner.anchor {
            ThreadView::contains_trans(new_view, old_view, hr.1@.0.observation().seen);
        }
    }

    /// Advances a ready consumer head witness to any later thread view.
    pub proof fn consumer_head_ready_monotonic(
        &self,
        head: &MpConsumerHead<T, S>,
        old_view: ThreadView,
        new_view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, old_view),
            new_view.contains(old_view),
        ensures
            self.consumer_head_ready(head, new_view),
    {
        let key = self.shared.constant();
        let cursor = head.inner;
        ThreadView::contains_trans(new_view, old_view, key.base);
        ThreadView::contains_trans(new_view, old_view, cursor.head_tok@.head_view);
        ThreadView::contains_trans(new_view, old_view, cursor.head_tok@.gen_cover_view);
        ThreadView::contains_trans(new_view, old_view, cursor.reader@.floor);
        ThreadView::contains_trans(new_view, old_view, cursor.gen_receipt.1@.1.owner.1@.initialized_at());
        assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            new_view.contains(cursor.head_tok@.gen_vacated[i].seen) by {
            ThreadView::contains_trans(new_view, old_view, cursor.head_tok@.gen_vacated[i].seen);
        };
    }

    pub(super) proof fn open_producer_head_call(
        &self,
        producer: &Producer<T, Multi, S>,
        observer: &MpCycleObserver,
        view: ThreadView,
    )
        requires
            self.matches_producer(producer),
            self.observer_ready(observer, view),
        ensures
            (*producer.arc()).head_counter().loc() == self.shared.constant().words.head(),
            self.shared.constant().observer.is_none(),
            self.shared.constant().observer_ready(observer.inner, view),
            self.shared.namespace() == self.namespace(),
    {}

    pub(super) proof fn close_producer_head_call(
        &self,
        observer: &MpCycleObserver,
        tracked head_read: HeadRead,
        view: ThreadView,
    ) -> (tracked head_obs: MpHeadObservation)
        requires
            self.shared.constant().observer_ready(observer.inner, view),
            self.shared.constant().head_read_ok(head_read, observer.inner),
            view.contains(head_read.1@.0.observation().seen),
        ensures
            self.observer_ready(observer, view),
            self.head_observation_ok(&head_obs, observer),
            view.contains(head_obs.seen_at()),
    {
        MpHeadObservation { inner: head_read }
    }

    pub(super) proof fn open_producer_call(
        &self,
        producer: &Producer<T, Multi, S>,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        view: ThreadView,
    )
        requires
            self.matches_producer(producer),
            self.owns_budget(budget),
            self.observer_ready(observer, view),
        ensures
            (*producer.arc()).live_mp_ready(
                &self.shared,
                match &self.ring {
                    Some(r) => Some(r),
                    None => None,
                },
            ),
            self.shared.constant().observer.is_none(),
            self.shared.constant().observer_ready(observer.inner, view),
            budget_id(budget.inner) == self.shared.constant().cycle.id(),
            budget_count(budget.inner) == budget.remaining(),
            self.shared.constant().words.bounded() == self.is_bounded(),
    {}

    pub(super) proof fn open_consumer_call<C: Role>(
        &self,
        consumer: &Consumer<T, C, S>,
        head: &MpConsumerHead<T, S>,
        view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.consumer_head_ready(head, view),
        ensures
            (*consumer.arc()).live_publication_ready(&self.shared),
            self.shared.constant().observer.is_none(),
            self.shared.constant().consumer_cursor_ready(head.inner, view),
            head.inner.head_tok@.head_pos == 2 * head.inner.head_tok@.gen_consumed,
            self.shared.constant().words.bounded() ==> {
                &&& (*consumer.arc()).retains_first_chunk(
                    self.shared.constant().first_pointer, self.shared.constant().first_slots,
                )
                &&& (*consumer.arc()).bounded_lease() == self.shared.constant().bounded_lease.unwrap()
                &&& head.inner.gen_receipt.1@.1.pointer == self.shared.constant().first_pointer
                &&& head.inner.gen_receipt.1@.1.owner.1@ == (*consumer.arc()).bounded_lease()
                &&& head.inner.gen_receipt.1@.1.owner.0.is_none()
            },
            !self.shared.constant().words.bounded() ==> {
                &&& head.inner.head_chunk matches Some(hc) && hc.id() == (*consumer.arc()).head_chunk_id()
                &&& head.inner.gen_receipt.1@.1.owner.0 == Some(head.inner.gen_receipt.1@.1.owner.1@)
            },
            head.inner.gen_receipt.1@.1.owner.1@.binds(head.inner.gen_receipt.1@.1.pointer),
            head.inner.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == self.shared.constant().slots,
            head.inner.gen_receipt.1@.1.key.slots() == self.shared.constant().slots,
            head.head_pos() == head.inner.head_tok@.head_pos,
            head.gen_consumed() == head.inner.head_tok@.gen_consumed,
            head.cycle_floor() == head.inner.head_tok@.cycle_floor,
    {}

    pub(super) proof fn open_offer_hint(
        &self,
        receipt: &MpOfferReceipt<T, S>,
        obs: &MpCycleObserver,
        view: ThreadView,
    )
        requires
            receipt.accepted(),
            self.published_offer(receipt, receipt.item().unwrap()),
            view.contains(receipt.completed_at()),
            self.observer_ready(obs, view),
        ensures
            receipt.item().is_some(),
            receipt.pub_receipt.is_some(),
            observations::pub_issued(receipt.pub_receipt.unwrap(), self.shared.constant().pub_log),
            receipt.pub_receipt.unwrap().1@.0 == receipt.slot_position(),
            receipt.pub_receipt.unwrap().1@.3 == receipt.item().unwrap(),
            receipt.completed_at().contains(receipt.pub_receipt.unwrap().1@.4),
            self.shared.constant().observer_ready(obs.inner, view),
            obs_floor(obs.inner.token) == obs.floor(),
    {}

    pub(super) proof fn close_consumer_call<C: Role>(
        &self,
        consumer: &Consumer<T, C, S>,
        head: &MpConsumerHead<T, S>,
        head_obs: Option<&MpHeadObservation>,
        obs_hint: Option<&MpCycleObserver>,
        view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.shared.constant().consumer_cursor_ready(head.inner, view),
            head.inner.head_tok@.head_pos == 2 * head.inner.head_tok@.gen_consumed,
            self.shared.constant().words.bounded() ==> {
                &&& (*consumer.arc()).retains_first_chunk(
                    self.shared.constant().first_pointer, self.shared.constant().first_slots,
                )
                &&& (*consumer.arc()).bounded_lease() == self.shared.constant().bounded_lease.unwrap()
                &&& head.inner.gen_receipt.1@.1.pointer == self.shared.constant().first_pointer
                &&& head.inner.gen_receipt.1@.1.owner.1@ == (*consumer.arc()).bounded_lease()
                &&& head.inner.gen_receipt.1@.1.owner.0.is_none()
            },
            !self.shared.constant().words.bounded() ==> {
                &&& head.inner.head_chunk matches Some(hc) && hc.id() == (*consumer.arc()).head_chunk_id()
                &&& head.inner.gen_receipt.1@.1.owner.0 == Some(head.inner.gen_receipt.1@.1.owner.1@)
            },
            head.inner.gen_receipt.1@.1.owner.1@.binds(head.inner.gen_receipt.1@.1.pointer),
            head.inner.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == self.shared.constant().slots,
            head.inner.gen_receipt.1@.1.key.slots() == self.shared.constant().slots,
            (head_obs, obs_hint) matches (Some(ho), Some(obs)) ==>
                self.shared.constant().head_read_ok(ho.inner, obs.inner),
        ensures
            self.consumer_head_ready(head, view),
            head.head_pos() == head.inner.head_tok@.head_pos,
            head.head_view() == head.inner.head_tok@.head_view,
            head.cycle_floor() == head.inner.head_tok@.cycle_floor,
            head.gen_consumed() == head.inner.head_tok@.gen_consumed,
            head_obs matches Some(ho) ==> {
                &&& ho.position() == ho.inner.1@.1
                &&& ho.seen_at() == ho.inner.1@.0.observation().seen
                &&& (obs_hint matches Some(obs) ==> self.head_observation_ok(ho, obs))
            },
    {}

    pub(super) proof fn close_offer_call(
        &self,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        start_view: ThreadView,
        end_view: ThreadView,
        tracked event: Option<Published<S, Chunk<T, S>>>,
        tracked start_bound: Option<StartBound>,
        tracked end_read: Option<TailRead>,
        result: Result<(), T>,
        item: T,
    ) -> (tracked receipt: MpOfferReceipt<T, S>)
        requires
            end_view.contains(start_view),
            self.shared.constant().observer_ready(observer.inner, end_view),
            budget_id(budget.inner) == self.shared.constant().cycle.id(),
            event.is_some() == result.is_ok(),
            start_bound.is_some() == result.is_ok(),
            end_read.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let sent = event.unwrap();
                let sb = start_bound.unwrap();
                let er = end_read.unwrap();
                let p = published_pos(sent);
                &&& published_on_tail(sent, self.shared.constant().words.tail())
                &&& published_item(sent, item)
                &&& 0 <= p
                &&& observations::pub_issued(sent.auth.0, self.shared.constant().pub_log)
                &&& sent.auth.0.1@.0 == p
                &&& sent.auth.0.1@.3 == item
                &&& sent.auth.0.1@.4 == end_view
                &&& sent.auth.1.instance_id() == self.shared.constant().pub_slots.id()
                &&& sent.auth.1.element() == p
                &&& observations::start_bound_issued(sb, self.shared.constant().start_bounds)
                &&& sb.1@.0 == start_view
                &&& sb.1@.2 == 2 * p
                &&& observations::issued(er, self.shared.constant().tail_reads)
                &&& end_view.contains(er.1@.0.observation().seen)
                &&& 2 * p + 1 <= er.1@.1
            },
        ensures
            self.observer_ready(observer, end_view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            receipt.accepted() == result.is_ok(),
            receipt.started_at() == start_view,
            receipt.completed_at() == end_view,
            result.is_ok() ==> {
                &&& self.published_offer(&receipt, item)
                &&& 0 <= receipt.slot_position()
                &&& receipt.item() == Some(item)
            },
            result.is_err() ==> receipt.item().is_none(),
    {
        if result.is_ok() {
            let tracked sent = event.tracked_unwrap();
            let ghost position = published_pos(sent);
            let tracked Published { auth: (pr, pt), .. } = sent;
            ThreadView::contains_refl(end_view);
            MpOfferReceipt {
                tail_word: self.shared.constant().words.tail(),
                start_view,
                end_view,
                position,
                item: Some(item),
                pub_receipt: Some(pr),
                pos_tok: Some(pt),
                start_bound,
                end_read,
                _storage: PhantomData,
            }
        } else {
            MpOfferReceipt {
                tail_word: self.shared.constant().words.tail(),
                start_view,
                end_view,
                position: 0int,
                item: None,
                pub_receipt: None,
                pos_tok: None,
                start_bound: None,
                end_read: None,
                _storage: PhantomData,
            }
        }
    }

    pub(super) proof fn close_fill_call(
        &self,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        start_view: ThreadView,
        end_view: ThreadView,
        tracked events: Map<int, Published<S, Chunk<T, S>>>,
        tracked start_bound: Option<StartBound>,
        tracked end_read: Option<TailRead>,
        old_items: Vec<T>,
        final_items: Vec<T>,
        moved: usize,
    ) -> (tracked receipt: MpFillReceipt<T, S>)
        requires
            end_view.contains(start_view),
            self.shared.constant().observer_ready(observer.inner, end_view),
            budget_id(budget.inner) == self.shared.constant().cycle.id(),
            0 <= moved <= old_items@.len(),
            allocated_capacity(final_items) == allocated_capacity(old_items),
            forall |i: int| #[trigger] events.contains_key(i) <==> 0 <= i < moved,
            forall |i: int| #[trigger] events.contains_key(i) ==> {
                let sent = events[i];
                let p = published_pos(sent);
                &&& published_on_tail(sent, self.shared.constant().words.tail())
                &&& published_item(sent, old_items@[i])
                &&& 0 <= p
                &&& observations::pub_issued(sent.auth.0, self.shared.constant().pub_log)
                &&& sent.auth.0.1@.0 == p
                &&& sent.auth.0.1@.3 == old_items@[i]
                &&& end_view.contains(sent.auth.0.1@.4)
                &&& sent.auth.1.instance_id() == self.shared.constant().pub_slots.id()
                &&& sent.auth.1.element() == p
            },
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] published_pos(events[i]) < #[trigger] published_pos(events[j]),
            start_bound.is_some() == (moved > 0),
            end_read.is_some() == (moved > 0),
            moved > 0 ==> {
                let sb = start_bound.unwrap();
                let er = end_read.unwrap();
                &&& observations::start_bound_issued(sb, self.shared.constant().start_bounds)
                &&& sb.1@.0 == start_view
                &&& sb.1@.2 == 2 * published_pos(events[0])
                &&& observations::issued(er, self.shared.constant().tail_reads)
                &&& end_view.contains(er.1@.0.observation().seen)
                &&& 2 * published_pos(events[moved - 1]) + 1 <= er.1@.1
            },
        ensures
            self.observer_ready(observer, end_view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            MpFillReceipt::<T, S>::preserves_capacity(old_items, final_items),
            receipt.started_at() == start_view,
            receipt.completed_at() == end_view,
            receipt.count() == moved as nat,
            self.published_fill(&receipt, moved as nat),
            forall |i: int| #[trigger] receipt.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] self.published_fill_at(&receipt, i, old_items@[i]),
            forall |i: int| 0 <= i < moved ==>
                0 <= #[trigger] receipt.slot_position(i),
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] receipt.slot_position(i) < #[trigger] receipt.slot_position(j),
    {
        let ghost entries = Map::new(
            events.dom(),
            |i: int| (published_pos(events[i]), old_items@[i]),
        );
        let tracked (pub_receipts, pos_toks) = extract_fill_auth(
            self.shared.constant(), events, old_items@, end_view, moved as nat,
        );
        let tracked receipt = MpFillReceipt {
            tail_word: self.shared.constant().words.tail(),
            start_view,
            end_view,
            count: moved as nat,
            entries,
            pub_receipts,
            pos_toks,
            start_bound,
            end_read,
            _storage: PhantomData,
        };
        assert forall |i: int| 0 <= i < moved implies
            #[trigger] self.published_fill_at(&receipt, i, old_items@[i]) by {
            assert(events.contains_key(i));
            assert(entries.contains_key(i));
            assert(pub_receipts.contains_key(i));
        };
        assert forall |i: int| 0 <= i < moved implies
            0 <= #[trigger] receipt.slot_position(i) by {
            assert(events.contains_key(i));
            assert(entries.contains_key(i));
        };
        assert forall |i: int, j: int| 0 <= i < j < moved implies
            #[trigger] receipt.slot_position(i) < #[trigger] receipt.slot_position(j) by {
            assert(events.contains_key(i) && events.contains_key(j));
            assert(entries.contains_key(i) && entries.contains_key(j));
        };
        if moved > 0 {
            assert(events.contains_key(0) && events.contains_key((moved - 1) as int));
            assert(entries.contains_key(0) && entries.contains_key((moved - 1) as int));
        }
        receipt
    }
}

impl MpCycleBudget {
    /// Remaining counter units available in this budget share.
    pub closed spec fn remaining(&self) -> nat {
        budget_count(self.inner)
    }

    /// Whether two budget shares draw from the same queue's cycle budget.
    pub closed spec fn same_queue(&self, other: &Self) -> bool {
        budget_id(self.inner) == budget_id(other.inner)
    }

    /// Splits `amount` counter units off for another producer or operation.
    pub proof fn split(tracked &mut self, amount: nat) -> (tracked part: Self)
        requires
            amount <= old(self).remaining(),
        ensures
            part.remaining() == amount,
            final(self).remaining() == old(self).remaining() - amount,
            part.same_queue(old(self)),
            final(self).same_queue(old(self)),
    {
        let tracked inner = budget_split(&mut self.inner, amount);
        Self { inner }
    }

    /// Exposes budget identity preservation across `split`.
    pub proof fn split_for<T, S: SlotStorage<T>>(
        tracked &mut self,
        session: &MpLiveSession<T, S>,
        amount: nat,
    ) -> (tracked part: Self)
        requires
            session.owns_budget(old(self)),
            amount <= old(self).remaining(),
        ensures
            session.owns_budget(&part),
            session.owns_budget(final(self)),
            part.remaining() == amount,
            final(self).remaining() == old(self).remaining() - amount,
    {
        self.split(amount)
    }

    /// Combines another budget share from the same queue into `self`.
    pub proof fn join(tracked &mut self, tracked other: Self)
        requires
            old(self).same_queue(&other),
        ensures
            final(self).same_queue(old(self)),
            final(self).remaining() == old(self).remaining() + other.remaining(),
    {
        budget_join(&mut self.inner, other.inner);
    }

    /// Combines another budget share owned by `session` into `self`.
    pub proof fn join_for<T, S: SlotStorage<T>>(
        tracked &mut self,
        session: &MpLiveSession<T, S>,
        tracked other: Self,
    )
        requires
            session.owns_budget(old(self)),
            session.owns_budget(&other),
        ensures
            session.owns_budget(final(self)),
            final(self).remaining() == old(self).remaining() + other.remaining(),
    {
        self.join(other);
    }
}

impl MpCycleObserver {
    /// Unique observer identifier within the session.
    pub closed spec fn id(&self) -> nat {
        obs_id(self.inner.token)
    }

    /// Logical floor position witnessed by this observer.
    pub closed spec fn floor(&self) -> int {
        obs_floor(self.inner.token)
    }

    /// Quorum share fraction held by this observer (`0 < share <= 1`).
    pub closed spec fn share(&self) -> real {
        obs_weight(self.inner.token)
    }

    /// Whether this observer holds the full sole-observer quorum (`share == 1`).
    pub open spec fn is_sole(&self) -> bool {
        self.share() == (1 as real)
    }

    /// Whether this observer starts at the initial unanchored floor `0`.
    pub closed spec fn is_initial(&self) -> bool {
        obs_floor(self.inner.token) == 0 && self.inner.anchor.is_none()
    }
}

impl MpObserverShare {
    /// Quorum fraction carried by this retired share (`0 < share <= 1`).
    pub closed spec fn share(&self) -> real {
        retired_weight(self.inner.token)
    }
}

impl MpHeadObservation {
    /// Logical head counter position observed.
    pub closed spec fn position(&self) -> int {
        self.inner.1@.1
    }

    /// Thread view at which this head observation was taken.
    pub closed spec fn seen_at(&self) -> ThreadView {
        self.inner.1@.0.observation().seen
    }
}

impl<T, S: SlotStorage<T>> MpConsumerHead<T, S> {
    /// Latest published consumer head counter position (`2 * items_published`).
    pub closed spec fn head_pos(&self) -> int {
        self.inner.head_tok@.head_pos
    }

    /// Thread view of the latest consumer head release.
    pub closed spec fn head_view(&self) -> ThreadView {
        self.inner.head_tok@.head_view
    }

    /// Current shared cycle floor tracked by the session.
    pub closed spec fn cycle_floor(&self) -> int {
        self.inner.head_tok@.cycle_floor
    }

    /// Number of logical item positions consumed so far.
    pub closed spec fn gen_consumed(&self) -> int {
        self.inner.head_tok@.gen_consumed
    }

    /// Generation timestamp of the chunk currently held by the consumer cursor.
    pub closed spec fn gen_stamp(&self) -> nat {
        self.inner.head_tok@.gen_stamp
    }
}

impl<T, S: SlotStorage<T>> MpOfferReceipt<T, S> {
    /// Whether the offer published an item.
    pub closed spec fn accepted(&self) -> bool {
        self.item.is_some()
    }

    /// Logical slot position of an accepted offer.
    pub closed spec fn slot_position(&self) -> int {
        self.position
    }

    /// The accepted item, if any.
    pub closed spec fn item(&self) -> Option<T> {
        self.item
    }

    /// Caller thread view at the start of the `offer` call.
    pub closed spec fn started_at(&self) -> ThreadView {
        self.start_view
    }

    /// Caller thread view at the completion of the `offer` call.
    pub closed spec fn completed_at(&self) -> ThreadView {
        self.end_view
    }
}

impl<T, S: SlotStorage<T>> MpFillReceipt<T, S> {
    /// Number of items published by the `fill` call.
    pub closed spec fn count(&self) -> nat {
        self.count
    }

    /// Logical slot position published for input index `idx`.
    pub closed spec fn slot_position(&self, idx: int) -> int {
        self.entries[idx].0
    }

    /// Whether index `idx` was published.
    pub closed spec fn has_index(&self, idx: int) -> bool {
        self.entries.contains_key(idx)
    }

    /// Item published at input index `idx`.
    pub closed spec fn item_at(&self, idx: int) -> T {
        self.entries[idx].1
    }

    /// Caller thread view at the start of the `fill` call.
    pub closed spec fn started_at(&self) -> ThreadView {
        self.start_view
    }

    /// Caller thread view at the completion of the `fill` call.
    pub closed spec fn completed_at(&self) -> ThreadView {
        self.end_view
    }

    /// Whether `after` retained the exact heap capacity of `before`.
    pub closed spec fn preserves_capacity(before: Vec<T>, after: Vec<T>) -> bool {
        allocated_capacity(after) == allocated_capacity(before)
    }
}

impl<T, C: Role, S: SlotStorage<T>> Queue<T, Multi, C, S> {
    /// Activates the live multi-producer session for a freshly constructed unbounded queue.
    pub proof fn start_live_mp_growing(
        &self,
        max_pooled: usize,
        requested_slots: u64,
        tracked start: GrowingStart<T, S>,
        ns: int,
        exchange_ns: int,
    ) -> (tracked out: (
        MpLiveSession<T, S>,
        MpCycleBudget,
        MpCycleObserver,
        MpConsumerHead<T, S>,
        ViewSeen,
    ))
        requires
            self.starts_growing(max_pooled, start),
            requested_slots >= 2,
            self.configured_ring_slots() == crate::queues::queue_utils::rounded_slots(
                requested_slots,
            ),
            ns != exchange_ns,
            ns != 1,
            exchange_ns != 1,
        ensures
            out.0.matches_queue(self),
            !out.0.is_bounded(),
            out.0.window() == 2 * (self.configured_ring_slots() as int - 1),
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - out.0.window()) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.head_pos() == 0,
            out.3.head_view() == out.4@,
            out.3.cycle_floor() == 0,
            out.3.gen_consumed() == 0,
    {
        self.bind_growing(max_pooled, start);
        rounded_slots_is_power_of_two(requested_slots);
        let ghost core = *self.arc();
        let tracked GrowingDetached {
            slots: first_slots,
            owner,
            words: initial_words,
            entry: _,
            recycler,
        } = start.detached.tracked_unwrap();
        let tracked (binding, slots_init) = first_slots;
        let tracked (ring, take, _give, rec_seen) = recycler;
        let ghost slots_len = core.ring_layout().slots() as nat;
        core.first_slot_custody((binding, slots_init));
        let tracked (
            (tail, epoch, Ghost(words), progress, epochs),
            (lease, front, chunk_word, successor, Ghost(successor_stamp)),
            ledger,
            head,
            entry,
            seen,
        ) = core.start_mp((binding, slots_init), initial_words, owner);
        let ghost original = lease;
        let ghost pre_rec = seen@;
        assert(0i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_rec);
        let tracked seen = seen.join(rec_seen);
        let ghost pre_life = seen@;
        let tracked vac_seen = S::vacancy_seen(&slots_init);
        let tracked mut seen = seen.join(vac_seen);
        let ghost post_vac_join = seen@;
        S::initial_vacancies(original.chunk_value().slot_values(), slots_init);
        let tracked (life, consumer_share, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(),
                slots_init,
                (Some(lease), Ghost(original)),
                0,
                &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac_join, pre_life);
        ThreadView::contains_trans(seen@, pre_life, pre_rec);
        ThreadView::contains_trans(seen@, pre_rec, ledger.base());
        ThreadView::contains_trans(seen@, pre_rec, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_rec, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_rec, head.word().hist().thread_view(head.tip()));
        ThreadView::contains_trans(seen@, pre_life, take@.view);
        tail.get_timestamp_monotonic(seen@, pre_rec);
        epoch.get_timestamp_monotonic(seen@, pre_rec);
        head.word().get_timestamp_monotonic(seen@, pre_rec);
        chunk_word.get_timestamp_monotonic(seen@, pre_rec);
        successor.get_timestamp_monotonic(seen@, pre_rec);
        assert forall |i: usize| i < slots_len && #[trigger] life.vacated.contains_key(i) implies
            seen@.contains(life.vacated[i].seen) by {
            life.slot_words(i);
        };
        let ghost generation = ledger.generation_at(progress.tip());
        let tracked (shared, budget, obs, consumer_tok, first_gen_receipt, _witness) =
            start_live_growing(
                words,
                core.tail_chunk_loc(),
                slots_len,
                generation,
                binding@.pointer(),
                original.chunk_value().slot_values(),
                ring,
                exchange_ns,
                ns,
                false,
                false,
                tail,
                progress,
                epoch,
                epochs,
                head,
                chunk_word,
                ledger,
                take,
                successor,
                successor_stamp,
                key,
                (Some(original), Ghost(original)),
                consumer_share.id(),
                life,
                seen,
            );
        let tracked session = MpLiveSession {
            shared,
            ring: Some(ring),
            head_chunk_id: core.head_chunk_id(),
        };
        let tracked cursor = ConsumerCursor {
            head_tok: consumer_tok,
            share: Some(consumer_share),
            reader,
            entry: None,
            head_chunk: Some(front),
            gen_receipt: first_gen_receipt,
        };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: cursor },
            seen,
        )
    }

    /// Activates the live multi-producer session for a freshly constructed bounded queue.
    pub proof fn start_live_mp_bounded(
        &self,
        capacity: u64,
        tracked start: BoundedHandleStart<T, S>,
        ns: int,
        exchange_ns: int,
    ) -> (tracked out: (
        MpLiveSession<T, S>,
        MpCycleBudget,
        MpCycleObserver,
        MpConsumerHead<T, S>,
        ViewSeen,
    ))
        requires
            1 <= capacity < MAX_SIZE,
            self.starts_bounded_free(capacity, start),
            ns != exchange_ns,
        ensures
            out.0.matches_queue(self),
            out.0.is_bounded(),
            out.0.window() == 2 * capacity as int,
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - 2 * capacity as int) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.head_pos() == 0,
            out.3.head_view() == out.4@,
            out.3.cycle_floor() == 0,
            out.3.gen_consumed() == 0,
    {
        self.bound_free_start_at_core(capacity, &start);
        rounded_slots_is_power_of_two((capacity + 1) as u64);
        let ghost core = *self.arc();
        let tracked bounded_start = start.detached.tracked_unwrap();
        let tracked (
            first_slots,
            (tail, epoch, Ghost(words), progress, epochs),
            ledger,
            head,
            entry,
            mut seen,
        ) = core.start_bounded_mp(capacity, bounded_start);
        core.first_slot_custody(first_slots);
        let tracked (binding, slots_init) = first_slots;
        let ghost original = core.bounded_lease();
        let ghost slots_len = core.ring_layout().slots() as nat;
        let ghost pre_life = seen@;
        assert(0i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_life);
        let tracked vac_seen = S::vacancy_seen(&slots_init);
        let tracked mut seen = seen.join(vac_seen);
        let ghost post_vac_join = seen@;
        S::initial_vacancies(original.chunk_value().slot_values(), slots_init);
        let tracked (life, consumer_share, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(),
                slots_init,
                (None, Ghost(original)),
                0,
                &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac_join, pre_life);
        ThreadView::contains_trans(seen@, pre_life, ledger.base());
        ThreadView::contains_trans(seen@, pre_life, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_life, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_life, head.word().hist().thread_view(head.tip()));
        tail.get_timestamp_monotonic(seen@, pre_life);
        epoch.get_timestamp_monotonic(seen@, pre_life);
        head.word().get_timestamp_monotonic(seen@, pre_life);
        core.bounded_tail_word().get_timestamp_monotonic(seen@, pre_life);
        assert forall |i: usize| i < slots_len && #[trigger] life.vacated.contains_key(i) implies
            seen@.contains(life.vacated[i].seen) by {
            life.slot_words(i);
        };
        let ghost generation = core.bounded_tail_stamp();
        let tracked (shared, budget, obs, consumer_tok, first_gen_receipt, _witness) =
            start_live_bounded(
                words,
                core.tail_chunk_loc(),
                slots_len,
                generation,
                binding@.pointer(),
                original.chunk_value().slot_values(),
                core.bounded_tail_word(),
                exchange_ns,
                ns,
                false,
                false,
                tail,
                progress,
                epoch,
                epochs,
                head,
                ledger,
                key,
                (None, Ghost(original)),
                consumer_share.id(),
                life,
                seen,
            );
        let tracked session = MpLiveSession {
            shared,
            ring: None,
            head_chunk_id: core.head_chunk_id(),
        };
        let tracked cursor = ConsumerCursor {
            head_tok: consumer_tok,
            share: Some(consumer_share),
            reader,
            entry: None,
            head_chunk: None,
            gen_receipt: first_gen_receipt,
        };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: cursor },
            seen,
        )
    }

    /// Activates the live multi-producer session for a bounded queue created with handles.
    pub proof fn start_live_mp_bounded_with_handles(
        &self,
        capacity: u64,
        tracked start: BoundedHandleStart<T, S>,
        consumer: &Consumer<T, C, S>,
        ns: int,
        exchange_ns: int,
    ) -> (tracked out: (
        MpLiveSession<T, S>,
        MpCycleBudget,
        MpCycleObserver,
        MpConsumerHead<T, S>,
        ViewSeen,
    ))
        requires
            1 <= capacity < MAX_SIZE,
            self.starts_bounded_with_handles(capacity, start, consumer),
            ns != exchange_ns,
        ensures
            out.0.matches_queue(self),
            out.0.is_bounded(),
            out.0.window() == 2 * capacity as int,
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - 2 * capacity as int) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.head_pos() == 0,
            out.3.head_view() == out.4@,
            out.3.cycle_floor() == 0,
            out.3.gen_consumed() == 0,
    {
        self.open_bounded_with_handles(capacity, &start, consumer);
        rounded_slots_is_power_of_two((capacity + 1) as u64);
        let ghost core = *self.arc();
        let tracked bounded_start = start.detached.tracked_unwrap();
        let tracked (
            first_slots,
            (tail, epoch, Ghost(words), progress, epochs),
            ledger,
            head,
            entry,
            mut seen,
        ) = core.start_bounded_mp(capacity, bounded_start);
        core.first_slot_custody(first_slots);
        let tracked (binding, slots_init) = first_slots;
        let ghost original = core.bounded_lease();
        let ghost slots_len = core.ring_layout().slots() as nat;
        let ghost pre_life = seen@;
        assert(0i64 & RESIZING == 0) by (compute);
        producer_state_valid(progress, tail, epochs, epoch, head, words.window() as int, pre_life);
        let tracked vac_seen = S::vacancy_seen(&slots_init);
        let tracked mut seen = seen.join(vac_seen);
        let ghost post_vac_join = seen@;
        S::initial_vacancies(original.chunk_value().slot_values(), slots_init);
        let tracked (life, consumer_share, reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(),
                slots_init,
                (None, Ghost(original)),
                0,
                &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac_join, pre_life);
        ThreadView::contains_trans(seen@, pre_life, ledger.base());
        ThreadView::contains_trans(seen@, pre_life, original.initialized_at());
        ThreadView::contains_trans(seen@, pre_life, tail.hist().thread_view(progress.tip()));
        ThreadView::contains_trans(seen@, pre_life, head.word().hist().thread_view(head.tip()));
        tail.get_timestamp_monotonic(seen@, pre_life);
        epoch.get_timestamp_monotonic(seen@, pre_life);
        head.word().get_timestamp_monotonic(seen@, pre_life);
        core.bounded_tail_word().get_timestamp_monotonic(seen@, pre_life);
        assert forall |i: usize| i < slots_len && #[trigger] life.vacated.contains_key(i) implies
            seen@.contains(life.vacated[i].seen) by {
            life.slot_words(i);
        };
        let ghost generation = core.bounded_tail_stamp();
        let tracked (shared, budget, obs, consumer_tok, first_gen_receipt, _witness) =
            start_live_bounded(
                words,
                core.tail_chunk_loc(),
                slots_len,
                generation,
                binding@.pointer(),
                original.chunk_value().slot_values(),
                core.bounded_tail_word(),
                exchange_ns,
                ns,
                false,
                false,
                tail,
                progress,
                epoch,
                epochs,
                head,
                ledger,
                key,
                (None, Ghost(original)),
                consumer_share.id(),
                life,
                seen,
            );
        let tracked session = MpLiveSession {
            shared,
            ring: None,
            head_chunk_id: core.head_chunk_id(),
        };
        let tracked cursor = ConsumerCursor {
            head_tok: consumer_tok,
            share: Some(consumer_share),
            reader,
            entry: None,
            head_chunk: None,
            gen_receipt: first_gen_receipt,
        };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: cursor },
            seen,
        )
    }
}

} // verus!
