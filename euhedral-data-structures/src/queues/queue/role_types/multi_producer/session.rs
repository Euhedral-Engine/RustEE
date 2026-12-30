// verus: proven
//! Live multi-producer session types and constructor-rooted activation proofs.

use super::super::{Consumer, Multi, Producer, Queue, Role, Single, SlotStorage};
use crate::collections::vec_support::allocated_capacity;
use crate::queues::chunk::Chunk;
use crate::queues::chunk::returned::Published;
use crate::queues::core::assembly::activation::{BoundedHandleStart, GrowingStart};
use crate::queues::core::assembly::mp_protocol::{MpStartBundle, mp_live_namespace};
use crate::queues::core::assembly::mp_reserve::{published_item, published_on_tail, published_pos};
use crate::queues::queue::sink::TransferBound;
use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, CycleMeter, CyclePermits, METER_START, PER_RESERVATION, budget_count,
    budget_id, budget_join, budget_split, obs_floor, obs_id, obs_weight, retired_weight,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    CycleFloorTok, CycleObserver, FullSample, HeadRead, LiveGrant, LiveShared, ObserverShare,
    advance_observer_with_head, authenticate_pub_unique, bounded_publication, clone_head_read,
    clone_publication, distinct_pub_positions, enter_peer_observer as live_enter_peer_observer,
    enter_peer_observer_at_head as live_enter_peer_observer_at_head, fifo_order_positions,
    head_bound_after_observer as live_head_bound_after_observer,
    head_bound_order as live_head_bound_order, head_read_budget_upper_bound, issue_pair,
    leave_observer as live_leave_observer, metered_publication, pending_after_front,
    prepare_reservation, publication_budget_bound, publications_span_chunks,
    reclaim_observer_share as live_reclaim_observer_share, redeem_publication,
    retire_cycle_ceiling, slide_cycle_floor_pair as live_slide_cycle_floor_pair,
    slide_cycle_floor_sole as live_slide_cycle_floor_sole, start_meter, tail_read_behind_capacity,
    tail_read_budget_upper_bound,
};
use crate::queues::sp_access::verus::multi_producer::observations::{
    self, PubPosTok, PubReceipt, StartBound, TailRead,
};
use crate::queues::verus::chunk_window::RingInvariant;
use crate::queues::verus::publication_registry::release_marks::{
    passed as Passed, passed_set as Passes,
};
use crate::queues::verus::sp_credit::represents;
use crate::queues::{IdleSize, MpFillWindow};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::marker::PhantomData;
use vstd::cell::CellId;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::shared::Shared;
use vstd::tokens::CountToken;
use vstd::tokens::ElementToken;
use vstd::tokens::UniqueElementToken;

verus! {

broadcast use group_thread_view_axioms;

/// Full signed 64-bit ticket wrap period in counter units (`2^64`).
pub spec const MP_TICKET_PERIOD: int = 0x1_0000_0000_0000_0000;

/// Invariant namespace used by live multi-producer sessions.
pub spec const MP_LIVE_NAMESPACE: int = 25;

/// Shared live multi-producer session tying a queue's `Core` to its objective MP invariant
/// and optional growing-mode chunk recycler ring.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpLiveSession<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked shared: Shared<LiveShared<T, S>>,
    pub(in crate::queues) tracked ring: Option<Shared<RingInvariant<Chunk<T, S>>>>,
    pub(in crate::queues) ghost head_chunk_id: CellId,
}

/// Erased multi-producer sink attachment carried by `Producer<T, Multi, S>` for `Sink::push`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpSinkAttachment<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked session: MpLiveSession<T, S>,
    pub(in crate::queues) tracked observer: MpCycleObserver,
    pub(in crate::queues) tracked budget: MpCycleBudget,
    pub(in crate::queues) tracked receipts: Map<int, MpOfferReceipt<T, S>>,
    pub(in crate::queues) tracked refusal: Option<MpOfferReceipt<T, S>>,
    pub(in crate::queues) ghost count: nat,
}

/// Renewable per-observation cycle budget for multi-producer claims and resizes.
pub tracked struct MpCycleBudget {
    pub(in crate::queues) tracked inner: CycleBudgetTok,
    pub(in crate::queues) tracked permits: CyclePermits,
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
    pub(in crate::queues) tracked prior_bound: Option<StartBound>,
}

/// Authenticated consumption receipt for one item removed from a live multi-producer queue.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpDequeue<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked receipt: PubReceipt<T>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
    pub(in crate::queues) tracked removal: Option<Passed>,
}

/// Exclusive cycle-floor authority synchronized with an `MpLiveSession`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpConsumerHead<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked floor: CycleFloorTok,
    pub(in crate::queues) ghost _phantom: PhantomData<(T, S)>,
}

/// A single offer or one publication projected from a fill or a read. Only the complete
/// offer carries the reservation rights required by `published_offer`.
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
    pub(in crate::queues) tracked refusal: Option<FullSample>,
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
    pub(in crate::queues) tracked refusal: Option<FullSample>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
}

proof fn extract_fill_auth<T, S: SlotStorage<T>>(
    key: crate::queues::sp_access::verus::multi_producer::live::LiveKey<T, S>,
    tracked mut events: Map<int, Published<S, Chunk<T, S>>>,
    incoming: Seq<T>,
    start_view: ThreadView,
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
            &&& sent.auth.0.1@.4.contains(start_view)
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
            &&& out.0[i].1@.4.contains(start_view)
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
    let tracked (mut prs, mut pts) = extract_fill_auth(key, events, incoming, start_view, end_view, (n - 1) as nat);
    prs.tracked_insert(last, pr);
    pts.tracked_insert(last, pt);
    (prs, pts)
}

impl<T, S: SlotStorage<T>> MpLiveSession<T, S> {
    /// Whether two session handles refer to the same underlying shared protocol and recycler.
    pub closed spec fn same_session(&self, other: &Self) -> bool {
        &&& self.shared@ == other.shared@
        &&& self.head_chunk_id == other.head_chunk_id
        &&& match (&self.ring, &other.ring) {
            (Some(a), Some(b)) => a@ == b@,
            (None, None) => true,
            _ => false,
        }
    }

    /// Duplicates this shared session handle so multiple producers or consumers can hold it.
    pub proof fn clone_session(tracked &self) -> (tracked copy: Self)
        ensures
            copy.same_session(self),
            copy.is_bounded() == self.is_bounded(),
            copy.window() == self.window(),
            copy.namespace() == self.namespace(),
            forall |p: &Producer<T, Multi, S>| #[trigger] copy.matches_producer(p) == self.matches_producer(p),
            forall |b: &MpCycleBudget| #[trigger] copy.owns_budget(b) == self.owns_budget(b),
            forall |o: &MpCycleObserver, v: ThreadView|
                #[trigger] copy.observer_ready(o, v) == self.observer_ready(o, v),
            forall |r: &MpOfferReceipt<T, S>, x: T|
                #[trigger] copy.published_offer(r, x) == self.published_offer(r, x),
    {
        let tracked shared = Shared::clone(&self.shared);
        let tracked ring = match &self.ring {
            Some(r) => Some(Shared::clone(r)),
            None => None,
        };
        MpLiveSession {
            shared,
            ring,
            head_chunk_id: self.head_chunk_id,
        }
    }

    /// Transfers queue/consumer/head/receipt predicates across cloned session handles.
    pub proof fn same_session_consumer<C: Role>(&self, other: &Self, consumer: &Consumer<T, C, S>, queue: &Queue<T, Multi, C, S>)
        requires self.same_session(other),
        ensures
            self.matches_consumer(consumer) == other.matches_consumer(consumer),
            self.matches_queue(queue) == other.matches_queue(queue),
    {}

    pub(super) proof fn matches_producer_by_arc(
        &self,
        a: &Producer<T, Multi, S>,
        b: &Producer<T, Multi, S>,
    )
        requires
            self.matches_producer(a),
            a.arc() == b.arc(),
        ensures
            self.matches_producer(b),
    {}

    /// Whether this live session belongs to `producer`'s underlying queue.
    pub closed spec fn matches_producer(&self, producer: &Producer<T, Multi, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(&r@),
            None => None,
        };
        &&& (*producer.arc()).mp_attached()
        &&& (*producer.arc()).mp_live_shared() == self.shared@
        &&& (*producer.arc()).live_mp_ready(&self.shared@, ring)
        &&& (*producer.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared@.constant().observer.is_none()
    }

    /// Whether this live session belongs to `consumer`'s underlying queue.
    pub closed spec fn matches_consumer<C: Role>(&self, consumer: &Consumer<T, C, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(&r@),
            None => None,
        };
        &&& (*consumer.arc()).mp_attached()
        &&& (*consumer.arc()).mp_live_shared() == self.shared@
        &&& (*consumer.arc()).live_mp_ready(&self.shared@, ring)
        &&& (*consumer.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared@.constant().observer.is_none()
    }

    /// Whether this live session belongs to `queue`'s underlying core.
    pub closed spec fn matches_queue<C: Role>(&self, queue: &Queue<T, Multi, C, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(&r@),
            None => None,
        };
        &&& (*queue.arc()).mp_attached()
        &&& (*queue.arc()).mp_live_shared() == self.shared@
        &&& (*queue.arc()).live_mp_ready(&self.shared@, ring)
        &&& (*queue.arc()).head_chunk_id() == self.head_chunk_id
        &&& self.shared@.constant().observer.is_none()
    }

    /// Whether the underlying queue is bounded.
    pub closed spec fn is_bounded(&self) -> bool {
        self.shared@.constant().words.bounded()
    }

    /// Generation of the chunk installed at construction.
    pub closed spec fn initial_generation(&self) -> nat { self.shared@.constant().first_gen }

    /// One pointer write names the original allocation and the same physical cells.
    pub closed spec fn uses_fixed_storage(&self) -> bool { self.shared@.constant().fixed_storage() }

    /// Every accepted bounded offer uses the initial allocation.
    pub proof fn bounded_offer_storage(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked offer: &MpOfferReceipt<T, S>, item: T,
    )
        requires self.is_bounded(), self.published_offer(offer, item),
        ensures
            self.uses_fixed_storage(),
            offer.accepted(),
            offer.generation() == self.initial_generation(),
        opens_invariants [self.namespace()]
    {
        bounded_publication(self.shared.borrow(), credit, offer.pub_receipt.tracked_borrow());
    }

    /// Check the physical generation of any accepted input, including a short fill.
    pub proof fn bounded_fill_storage(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked fill: &MpFillReceipt<T, S>, idx: int, item: T,
    )
        requires self.is_bounded(), self.published_fill_at(fill, idx, item),
        ensures
            self.uses_fixed_storage(),
            fill.has_index(idx),
            fill.generation_at(idx) == self.initial_generation(),
        opens_invariants [self.namespace()]
    {
        bounded_publication(self.shared.borrow(), credit, fill.pub_receipts.tracked_borrow(idx));
    }

    /// Physical words in one generation, including space for its link.
    pub closed spec fn chunk_slots(&self) -> nat { self.shared@.constant().slots }

    /// The queue's configured credit window in counter units.
    pub closed spec fn window(&self) -> int {
        self.shared@.constant().words.window() as int
    }

    /// Whether `budget` belongs to this session's cycle budget instance.
    pub closed spec fn owns_budget(&self, budget: &MpCycleBudget) -> bool {
        budget_id(budget.inner) == self.shared@.constant().cycle.id() && budget.paired()
    }

    /// Whether `observer` is ready for observations at `view`.
    pub closed spec fn observer_ready(&self, observer: &MpCycleObserver, view: ThreadView) -> bool {
        self.shared@.constant().observer_ready(observer.inner, view)
    }

    /// Whether `retired` is a retired observer quorum share from this session.
    pub closed spec fn owns_observer_share(&self, retired: &MpObserverShare) -> bool {
        retired.inner.token.instance_id() == self.shared@.constant().cycle.id()
    }

    /// Whether `head_obs` is a valid authenticated head observation for this session.
    pub closed spec fn head_observation_valid(&self, head_obs: &MpHeadObservation) -> bool {
        let key = self.shared@.constant();
        let (ev, pos) = head_obs.inner.1@;
        &&& observations::issued(head_obs.inner, key.head_reads)
        &&& ev.observation().word == key.words.head()
        &&& ev.observation().seen.contains(key.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& represents(ev.observation().ticket, pos)
        &&& pos % 2 == 0
        &&& (head_obs.prior_bound matches Some(sb) ==>
            observations::start_bound_issued(sb, key.head_bounds))
    }

    /// Whether `head_obs` is an authenticated head observation valid for `observer`.
    pub closed spec fn head_observation_ok(
        &self,
        head_obs: &MpHeadObservation,
        observer: &MpCycleObserver,
    ) -> bool {
        self.shared@.constant().head_read_ok(head_obs.inner, observer.inner)
    }

    /// Whether `deq` is an authenticated consumption receipt belonging to this session.
    pub closed spec fn dequeued(&self, deq: &MpDequeue<T, S>) -> bool {
        &&& observations::pub_issued(deq.receipt, self.shared@.constant().pub_log)
        &&& 0 <= deq.receipt.1@.0
    }

    /// Whether `head` is the cycle-floor authority for this session at `view`.
    pub closed spec fn consumer_head_ready(
        &self,
        head: &MpConsumerHead<T, S>,
        view: ThreadView,
    ) -> bool {
        &&& head.floor.id() == self.shared@.constant().cycle_floor_id
        &&& 0 <= head.floor@
        &&& view.contains(self.shared@.constant().base)
    }

    pub(in crate::queues) open spec fn metered(
        &self, meter: &CycleMeter, issued: nat, next: nat,
    ) -> bool {
        &&& meter.instance_id() == self.shared@.constant().cycle.id()
        &&& meter.value() == (issued, next)
    }

    pub(in crate::queues) open spec fn reserving(&self, floor: &GhostVar<int>, reservations: nat) -> bool {
        &&& floor.id() == self.shared@.constant().cycle_floor_id
        &&& floor@ == METER_START - 2 * reservations
    }

    pub(in crate::queues) proof fn start_meter(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: MpConsumerHead<T, S>, tracked budget: MpCycleBudget, view: ThreadView,
    ) -> (tracked pair: (GhostVar<int>, CycleMeter))
        requires
            self.consumer_head_ready(&head, view), head.cycle_floor() == 0,
            self.owns_budget(&budget),
            budget.remaining() == (MP_TICKET_PERIOD - 1 - self.window()) as nat,
        ensures self.reserving(&pair.0, 0), self.metered(&pair.1, 0, 0),
        opens_invariants [self.namespace()]
    {
        let tracked mut floor = head.floor;
        let tracked meter = start_meter(self.shared.borrow(), credit, &mut floor, (budget.inner, budget.permits));
        (floor, meter)
    }

    pub(in crate::queues) proof fn reserve_offer(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked floor: &mut GhostVar<int>, reservations: nat,
    ) -> (tracked units: CycleBudgetTok)
        requires self.reserving(old(floor), reservations),
        ensures
            self.reserving(final(floor), reservations + 1),
            budget_id(units) == self.shared@.constant().cycle.id(), budget_count(units) == 2,
        opens_invariants [self.namespace()]
    {
        issue_pair(self.shared.borrow(), credit, floor)
    }

    pub(in crate::queues) proof fn paid_budget(
        &self, tracked inner: CycleBudgetTok, tracked permits: CyclePermits,
    ) -> (tracked budget: MpCycleBudget)
        requires budget_id(inner) == self.shared@.constant().cycle.id(),
            permits.instance_id() == budget_id(inner), permits.count() == budget_count(inner),
        ensures self.owns_budget(&budget), budget.remaining() == budget_count(inner),
    {
        MpCycleBudget { inner, permits }
    }

    pub(in crate::queues) proof fn reveal_namespace(&self)
        ensures self.namespace() == self.shared@.namespace(),
    {}

    pub(in crate::queues) proof fn reveal_budget(&self, budget: &MpCycleBudget)
        requires self.owns_budget(budget),
        ensures budget_id(budget.inner) == self.shared@.constant().cycle.id(),
            budget_count(budget.inner) == budget.remaining(),
    {}

    pub(in crate::queues) proof fn metered_position(
        tracked &self, tracked credit: OpenInvariantCredit, tracked floor: &GhostVar<int>, issued: nat,
        tracked receipt: &MpOfferReceipt<T, S>, item: T,
    )
        requires self.reserving(floor, issued), self.published_offer(receipt, item),
        ensures 0 <= receipt.slot_position() < issued,
        opens_invariants [self.namespace()]
    {
        metered_publication(self.shared.borrow(), credit, floor, receipt.pub_receipt.tracked_borrow());
    }

    pub(in crate::queues) proof fn funded_dequeue(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked meter: CycleMeter, issued: nat, next: nat, tracked deq: &MpDequeue<T, S>,
    ) -> (tracked updated: CycleMeter)
        requires self.metered(&meter, issued, next), self.dequeued(deq), deq.position() == next,
        ensures self.metered(&updated, issued, next + 1), next < issued,
        opens_invariants [self.namespace()]
    {
        redeem_publication(self.shared.borrow(), credit, meter, &deq.receipt)
    }

    /// A producer can request credit for one reservation at a time on this session.
    pub closed spec fn per_reservation(&self, head: &MpConsumerHead<T, S>) -> bool {
        &&& head.floor.id() == self.shared@.constant().cycle_floor_id
        &&& head.floor@ == PER_RESERVATION
    }

    /// Surrender the aggregate tail ceiling. The resulting witness may be shared
    /// between simultaneous calls. It cannot be used to attest an idle queue.
    pub proof fn use_per_reservation_limits(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &mut MpConsumerHead<T, S>, view: ThreadView,
    )
        requires self.consumer_head_ready(old(head), view),
        ensures
            self.per_reservation(final(head)),
            forall |v: ThreadView| !#[trigger] self.consumer_head_ready(final(head), v),
        opens_invariants [self.namespace()]
    {
        retire_cycle_ceiling(self.shared.borrow(), credit, &mut head.floor);
    }

    /// Supply one offer after giving up the shared tail ceiling. The two
    /// units account for the reserved slot, including either resize step.
    /// They carry no information about a producer's saved observations.
    pub proof fn prepare_offer(
        tracked &self, tracked credit: OpenInvariantCredit, tracked head: &MpConsumerHead<T, S>,
    ) -> (tracked grant: MpCycleBudget)
        requires self.per_reservation(head),
        ensures self.owns_budget(&grant), grant.remaining() == 2,
        opens_invariants [self.namespace()]
    {
        let tracked inner = prepare_reservation(self.shared.borrow(), credit, &head.floor, 2);
        MpCycleBudget { inner: inner.0, permits: inner.1 }
    }

    pub(super) proof fn open_reservation_limits<'a>(
        &self, tracked head: &'a MpConsumerHead<T, S>,
    ) -> (tracked floor: &'a CycleFloorTok)
        requires self.per_reservation(head),
        ensures
            floor.id() == self.shared@.constant().cycle_floor_id,
            floor@ == PER_RESERVATION,
    {
        &head.floor
    }

    /// Other producers may spend all credits outside this borrow before the next push.
    pub proof fn mp_transfer_bound<'a>(
        &self,
        tracked source: &Consumer<T, Single, S>,
        tracked head: &'a MpConsumerHead<T, S>,
        tracked budget: &'a MpCycleBudget,
        view: ThreadView,
    ) -> (tracked bound: TransferBound<'a, T, S>)
        requires
            self.matches_consumer(source),
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
        ensures
            bound.matches_source(source),
            bound.available() == (
                (head.cycle_floor() + MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int) / 2
                    - source.mp_consumed()
            ) as nat,
    {
        source.bind_arc();
        (&*source.core).expose_consumer_mode();
        let tracked bound = TransferBound {
            recorder: None, writer: None, cycle: Some((&head.floor, &budget.inner)),
            first: source.mp_consumed(),
            end: (head.cycle_floor() + MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int) / 2,
        };
        bound.expose_source(source);
        bound.expose_available();
        bound
    }

    /// With a ready consumer head and this session's budget, the maximum
    /// counter position reachable without returning the borrowed credits.
    /// This expression has no bound interpretation after the ceiling is retired.
    pub open spec fn tail_ceiling(&self, head: &MpConsumerHead<T, S>, budget: &MpCycleBudget) -> int {
        head.cycle_floor() + MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int
    }

    /// Initially all credits are unspent. No consumer access is necessary for this case.
    pub proof fn initial_size<'a, C: Role>(
        &self, queue: &Queue<T, Multi, C, S>,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            self.matches_queue(queue), self.consumer_head_ready(head, view), self.owns_budget(budget),
            self.tail_ceiling(head, budget) == 0,
        ensures
            queue.size_ready(idle, view), idle.count() == 0,
            2 * idle.head_ticket() == self.tail_ceiling(head, budget),
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
    {
        let tracked idle = IdleSize {
            checkout: None,
            reader: None, writer: None, active: None, consumed: None, last: None,
            cycle: Some((&head.floor, &budget.inner)), first: 0, end: 0, ready: view,
        };
        queue.expose_size();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// An observed head already at the end of the last reservation is final
    /// while the caller retains the remaining credits.
    pub proof fn emptied_after_offer<'a, C: Role>(
        &self, queue: &Queue<T, Multi, C, S>,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        tracked receipt: &'a MpOfferReceipt<T, S>, item: T,
        tracked consumed: &'a MpHeadObservation, view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            self.matches_queue(queue), self.consumer_head_ready(head, view), self.owns_budget(budget),
            self.published_offer(receipt, item), view.contains(receipt.completed_at()),
            self.head_observation_valid(consumed), view.contains(consumed.seen_at()),
            self.tail_ceiling(head, budget) == 2 * (receipt.slot_position() + 1),
            consumed.position() == self.tail_ceiling(head, budget),
        ensures
            queue.size_ready(idle, view), idle.count() == 0,
            2 * idle.head_ticket() == self.tail_ceiling(head, budget),
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
    {
        let tracked last = receipt.end_read.tracked_borrow();
        let ghost end = receipt.position + 1;
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        let tracked idle = IdleSize {
            checkout: None,
            reader: None, writer: None, active: None, consumed: Some(&consumed.inner), last: Some(last),
            cycle: Some((&head.floor, &budget.inner)), first: end, end, ready: view,
        };
        queue.expose_size();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    pub closed spec fn can_limit_fill(
        &self, producer: &Producer<T, Multi, S>, held: &MpFillWindow, view: ThreadView,
    ) -> bool {
        &&& producer.arc().fill_window(*held, self.shared@)
        &&& view.contains(held.ready)
    }

    /// Borrow the exclusive reader while this and other producers can still reserve.
    pub proof fn hold_fill_head<'a>(
        &self, queue: &Queue<T, Multi, Single, S>, producer: &Producer<T, Multi, S>,
        tracked consumer: &'a Consumer<T, Single, S>, view: ThreadView,
    ) -> (tracked held: MpFillWindow<'a>)
        requires
            self.is_bounded(), self.matches_producer(producer),
            queue.issued_producer(producer), queue.issued_consumer(consumer),
            consumer.mp_attached_at(view),
        ensures
            self.can_limit_fill(producer, &held, view),
            held.head_ticket() == consumer.mp_consumed(),
            held.limit() == 2 * consumer.mp_consumed() + self.window(),
            forall |floor: int| #[trigger] held.lower(floor) == floor,
    {
        queue.producer_origin(producer);
        queue.consumer_origin(consumer);
        let tracked (reader, active) = consumer.mp_size_head(view);
        let tracked held = MpFillWindow {
            reader, active, checkout: None, last: None, ready: view,
            head: consumer.mp_consumed(), limit: 2 * consumer.mp_consumed() + self.window(),
        };
        ThreadView::contains_refl(view);
        held.expose();
        held
    }

    /// An outstanding checkout keeps the reader parked even if a peer owns another handle.
    pub proof fn reserve_fill_head<'a>(
        &self, queue: &Queue<T, Multi, Multi, S>, producer: &Producer<T, Multi, S>,
        tracked consumer: &Consumer<T, Multi, S>, tracked checkout: &'a crate::queues::McIdle,
        view: ThreadView,
    ) -> (tracked held: MpFillWindow<'a>)
        requires
            Multi::MULTI, self.is_bounded(), self.matches_producer(producer),
            queue.issued_producer(producer), queue.issued_consumer(consumer),
            consumer.reserved_consumption(*checkout), view.contains(checkout.seen()),
        ensures
            self.can_limit_fill(producer, &held, view),
            held.head_ticket() == checkout.published(),
            held.limit() == 2 * checkout.published() + self.window(),
            forall |floor: int| #[trigger] held.lower(floor) == floor,
    {
        queue.producer_origin(producer);
        queue.consumer_origin(consumer);
        consumer.expose_mc_protocol();
        consumer.expose_consumption(None);
        consumer.bind_arc();
        (&*consumer.core).expose_consumer_mode();
        let tracked held = MpFillWindow {
            reader: None, active: None, checkout: Some(checkout), last: None, ready: view,
            head: checkout.published(), limit: 2 * checkout.published() + self.window(),
        };
        ThreadView::contains_refl(view);
        held.expose();
        held
    }

    pub proof fn fill_window_later(
        &self, producer: &Producer<T, Multi, S>, held: &MpFillWindow, before: ThreadView, after: ThreadView,
    )
        requires self.can_limit_fill(producer, held, before), after.contains(before),
        ensures self.can_limit_fill(producer, held, after),
    {
        ThreadView::contains_trans(after, before, held.ready);
    }

    /// The completed offer authenticated an earlier tail. A fresh reservation
    /// can only spend the portion of the held window beyond that tail.
    pub proof fn fill_after_offer<'a>(
        &self, producer: &Producer<T, Multi, S>, tracked held: MpFillWindow<'a>,
        tracked receipt: &'a MpOfferReceipt<T, S>, item: T, view: ThreadView,
    ) -> (tracked out: MpFillWindow<'a>)
        requires
            self.can_limit_fill(producer, &held, view),
            self.published_offer(receipt, item), view.contains(receipt.completed_at()),
        ensures
            self.can_limit_fill(producer, &out, view),
            out.head_ticket() == held.head_ticket(), out.limit() == held.limit(),
            forall |floor: int| #[trigger] out.lower(floor) == 2 * (receipt.slot_position() + 1),
    {
        held.expose();
        let tracked mut held = held;
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        if let Some(rd) = held.reader {
            ThreadView::contains_trans(view, held.ready, rd@.seen);
        }
        if let Some(token) = held.checkout {
            ThreadView::contains_trans(view, held.ready, token.seen());
        }
        held.last = Some(last);
        held.ready = view;
        ThreadView::contains_refl(view);
        held.expose();
        held
    }

    /// The completed fill authenticated an earlier tail. A fresh reservation
    /// can only spend the portion of the held window beyond that tail.
    pub proof fn fill_after_fill<'a>(
        &self, producer: &Producer<T, Multi, S>, tracked held: MpFillWindow<'a>,
        tracked receipt: &'a MpFillReceipt<T, S>, moved: nat, view: ThreadView,
    ) -> (tracked out: MpFillWindow<'a>)
        requires
            self.can_limit_fill(producer, &held, view),
            moved > 0, self.published_fill(receipt, moved), view.contains(receipt.completed_at()),
        ensures
            self.can_limit_fill(producer, &out, view),
            out.head_ticket() == held.head_ticket(), out.limit() == held.limit(),
            forall |floor: int| #[trigger] out.lower(floor) == 2 * (receipt.slot_position(moved as int - 1) + 1),
    {
        held.expose();
        let tracked mut held = held;
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        if let Some(rd) = held.reader {
            ThreadView::contains_trans(view, held.ready, rd@.seen);
        }
        if let Some(token) = held.checkout {
            ThreadView::contains_trans(view, held.ready, token.seen());
        }
        held.last = Some(last);
        held.ready = view;
        ThreadView::contains_refl(view);
        held.expose();
        held
    }

    pub(super) proof fn open_fill_window(
        &self, producer: &Producer<T, Multi, S>, held: &MpFillWindow,
        observer: &MpCycleObserver, view: ThreadView,
    )
        requires self.can_limit_fill(producer, held, view),
        ensures
            producer.arc().fill_window(*held, self.shared@),
            view.contains(held.ready),
            observer.floor() == obs_floor(observer.inner.token),
    {}

    /// The last offer publication and the remaining credits pin the producer
    /// position while the single consumer holds its cursor.
    pub proof fn size_after_offer<'a>(
        &self, tracked consumer: &'a Consumer<T, Single, S>,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        tracked receipt: &'a MpOfferReceipt<T, S>, item: T, view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            self.matches_consumer(consumer), consumer.mp_attached_at(view),
            self.consumer_head_ready(head, view),
            self.owns_budget(budget), self.published_offer(receipt, item), view.contains(receipt.completed_at()),
            self.tail_ceiling(head, budget) == 2 * (receipt.slot_position() + 1),
            consumer.mp_consumed() <= receipt.slot_position() + 1,
        ensures
            consumer.size_ready(idle, view),
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
            idle.head_ticket() == consumer.mp_consumed(),
            idle.count() == receipt.slot_position() + 1 - consumer.mp_consumed(),
    {
        let tracked (reader, active) = consumer.mp_size_head(view);
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        let tracked idle = IdleSize {
            checkout: None,
            reader, writer: None, active, consumed: None, last: Some(last),
            cycle: Some((&head.floor, &budget.inner)), first: consumer.mp_consumed(),
            end: receipt.slot_position() + 1, ready: view,
        };
        consumer.expose_size();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// The last fill publication and the remaining credits pin the producer
    /// position while the single consumer holds its cursor.
    pub proof fn size_after_fill<'a>(
        &self, tracked consumer: &'a Consumer<T, Single, S>,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        tracked receipt: &'a MpFillReceipt<T, S>, moved: nat, view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            self.matches_consumer(consumer), consumer.mp_attached_at(view),
            self.consumer_head_ready(head, view),
            self.owns_budget(budget), moved > 0, self.published_fill(receipt, moved), view.contains(receipt.completed_at()),
            self.tail_ceiling(head, budget) == 2 * (receipt.slot_position((moved - 1) as int) + 1),
            consumer.mp_consumed() <= receipt.slot_position((moved - 1) as int) + 1,
        ensures
            consumer.size_ready(idle, view),
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
            idle.head_ticket() == consumer.mp_consumed(),
            idle.count() == receipt.slot_position((moved - 1) as int) + 1 - consumer.mp_consumed(),
    {
        let tracked (reader, active) = consumer.mp_size_head(view);
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        let tracked idle = IdleSize {
            checkout: None,
            reader, writer: None, active, consumed: None, last: Some(last),
            cycle: Some((&head.floor, &budget.inner)), first: consumer.mp_consumed(),
            end: receipt.slot_position((moved - 1) as int) + 1, ready: view,
        };
        consumer.expose_size();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// A reserved consumer holds the parked head while the remaining
    /// producer credits pin the end of the last offer.
    pub proof fn reserved_size_after_offer<'a>(
        &self, tracked consumer: &Consumer<T, Multi, S>,
        tracked checkout: &'a crate::queues::McIdle,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        tracked receipt: &'a MpOfferReceipt<T, S>, item: T, view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            Multi::MULTI, self.matches_consumer(consumer), consumer.reserved_consumption(*checkout),
            view.contains(checkout.seen()), self.consumer_head_ready(head, view),
            self.owns_budget(budget), self.published_offer(receipt, item), view.contains(receipt.completed_at()),
            self.tail_ceiling(head, budget) == 2 * (receipt.slot_position() + 1),
            checkout.published() <= receipt.slot_position() + 1,
        ensures
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
            idle.head_ticket() == checkout.published(),
            consumer.size_ready(idle, view),
            idle.count() == receipt.slot_position() + 1 - checkout.published(),
    {
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        let tracked idle = IdleSize {
            checkout: Some(checkout),
            reader: None, writer: None, active: None, consumed: None, last: Some(last),
            cycle: Some((&head.floor, &budget.inner)), first: checkout.published(),
            end: receipt.slot_position() + 1, ready: view,
        };
        consumer.expose_size();
        consumer.expose_mc_protocol();
        consumer.expose_consumption(None);
        consumer.bind_arc();
        (&*consumer.core).expose_consumer_mode();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// A reserved consumer holds the parked head while the remaining
    /// producer credits pin the end of the last fill.
    pub proof fn reserved_size_after_fill<'a>(
        &self, tracked consumer: &Consumer<T, Multi, S>,
        tracked checkout: &'a crate::queues::McIdle,
        tracked head: &'a MpConsumerHead<T, S>, tracked budget: &'a MpCycleBudget,
        tracked receipt: &'a MpFillReceipt<T, S>, moved: nat, view: ThreadView,
    ) -> (tracked idle: IdleSize<'a>)
        requires
            Multi::MULTI, self.matches_consumer(consumer), consumer.reserved_consumption(*checkout),
            view.contains(checkout.seen()), self.consumer_head_ready(head, view),
            self.owns_budget(budget), moved > 0, self.published_fill(receipt, moved), view.contains(receipt.completed_at()),
            self.tail_ceiling(head, budget) == 2 * (receipt.slot_position((moved - 1) as int) + 1),
            checkout.published() <= receipt.slot_position((moved - 1) as int) + 1,
        ensures
            2 * idle.tail_ticket() == self.tail_ceiling(head, budget),
            idle.head_ticket() == checkout.published(),
            consumer.size_ready(idle, view),
            idle.count() == receipt.slot_position((moved - 1) as int) + 1 - checkout.published(),
    {
        let tracked last = receipt.end_read.tracked_borrow();
        ThreadView::contains_trans(view, receipt.end_view, last.1@.0.observation().seen);
        let tracked idle = IdleSize {
            checkout: Some(checkout),
            reader: None, writer: None, active: None, consumed: None, last: Some(last),
            cycle: Some((&head.floor, &budget.inner)), first: checkout.published(),
            end: receipt.slot_position((moved - 1) as int) + 1, ready: view,
        };
        consumer.expose_size();
        consumer.expose_mc_protocol();
        consumer.expose_consumption(None);
        consumer.bind_arc();
        (&*consumer.core).expose_consumer_mode();
        ThreadView::contains_refl(view);
        idle.expose();
        idle
    }

    /// Whether an offer receipt authentically published `item` on this session's queue.
    pub closed spec fn published_offer(&self, receipt: &MpOfferReceipt<T, S>, item: T) -> bool {
        let key = self.shared@.constant();
        &&& receipt.tail_word == key.words.tail()
        &&& receipt.item == Some(item)
        &&& 0 <= receipt.position
        &&& receipt.end_view.contains(receipt.start_view)
        &&& receipt.pub_receipt matches Some(pr)
            && observations::pub_issued(pr, key.pub_log)
            && pr.1@.0 == receipt.position
            && pr.1@.3 == item
            && receipt.end_view.contains(pr.1@.4)
            && pr.1@.4 == receipt.end_view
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
            && observations::reached(er, 2 * receipt.position + 2)
    }

    /// Whether a fill receipt authentically bound `moved` published items and call boundaries to this session.
    pub closed spec fn published_fill(&self, receipt: &MpFillReceipt<T, S>, moved: nat) -> bool {
        let key = self.shared@.constant();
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
                && observations::reached(er, 2 * receipt.entries[(moved - 1) as int].0 + 2)
        })
    }

    /// Whether a fill receipt authentically published `item` at input index `idx` on this session's queue.
    pub closed spec fn published_fill_at(
        &self,
        receipt: &MpFillReceipt<T, S>,
        idx: int,
        item: T,
    ) -> bool {
        let key = self.shared@.constant();
        &&& receipt.tail_word == key.words.tail()
        &&& receipt.entries.contains_key(idx)
        &&& receipt.entries[idx].1 == item
        &&& 0 <= receipt.entries[idx].0
        &&& receipt.pub_receipts.contains_key(idx)
        &&& observations::pub_issued(receipt.pub_receipts[idx], key.pub_log)
        &&& receipt.pub_receipts[idx].1@.0 == receipt.entries[idx].0
        &&& receipt.pub_receipts[idx].1@.3 == item
        &&& receipt.end_view.contains(receipt.pub_receipts[idx].1@.4)
        &&& receipt.pub_receipts[idx].1@.4.contains(receipt.start_view)
        &&& receipt.pos_toks.contains_key(idx)
        &&& receipt.pos_toks[idx].instance_id() == key.pub_slots.id()
        &&& receipt.pos_toks[idx].element() == receipt.entries[idx].0
    }

    /// Authenticated observations at the bounded refusal, in load order.
    pub closed spec fn refused_offer(
        &self, receipt: &MpOfferReceipt<T, S>, observer: &MpCycleObserver,
    ) -> bool {
        &&& receipt.refusal matches Some(full)
        &&& full.issued(self.shared@.constant(), observer.inner, receipt.start_view, receipt.end_view)
        &&& (receipt.end_read matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
    }

    /// The observed distance is full. A consumer may have released space since that sample.
    pub proof fn offer_refusal_bound(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked receipt: &MpOfferReceipt<T, S>, observer: &MpCycleObserver, view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            self.refused_offer(receipt, observer),
        ensures
            self.is_bounded(),
            receipt.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == self.window()
                &&& tail <= head.cycle_floor()
                    + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int)
            },
        opens_invariants [self.namespace()]
    {
        let tracked full = receipt.refusal.tracked_borrow();
        tail_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, &full.tail);
    }

    /// Authenticated observations at the bounded refusal, in load order.
    pub closed spec fn refused_fill(
        &self, receipt: &MpFillReceipt<T, S>, observer: &MpCycleObserver,
    ) -> bool {
        &&& receipt.refusal matches Some(full)
        &&& full.issued(self.shared@.constant(), observer.inner, receipt.start_view, receipt.end_view)
        &&& (receipt.end_read matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
    }

    /// The observed distance is full. A consumer may have released space since that sample.
    pub proof fn fill_refusal_bound(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked receipt: &MpFillReceipt<T, S>, observer: &MpCycleObserver, view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            self.refused_fill(receipt, observer),
        ensures
            self.is_bounded(),
            receipt.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == self.window()
                &&& tail <= head.cycle_floor()
                    + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int)
            },
        opens_invariants [self.namespace()]
    {
        let tracked full = receipt.refusal.tracked_borrow();
        tail_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, &full.tail);
    }

    /// The invariant namespace of this live session.
    pub closed spec fn namespace(&self) -> int {
        self.shared@.namespace()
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
            producer.mp_ready(),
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
            cloned.mp_ready(),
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
            queue.mp_ready() ==> consumer.mp_ready(),
    {
        queue.consumer_origin(consumer);
        if queue.mp_ready() {
            consumer.bind_mp_ready_from_queue(queue);
        }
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
            origin.mp_ready() ==> cloned.mp_ready(),
    {
        origin.shared_origin(cloned);
    }

    /// Transfers `matches_consumer` across `&mut self` updates on the same consumer handle.
    pub proof fn bind_same_consumer<C: Role>(
        &self,
        prior: &Consumer<T, C, S>,
        next: &Consumer<T, C, S>,
    )
        requires
            self.matches_consumer(prior),
            next.same_handle_as(prior),
        ensures
            self.matches_consumer(next),
    {
        next.bind_same_handle(prior);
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
        let tracked (kept, peer) = live_enter_peer_observer(self.shared.borrow(), credit, existing.inner, view);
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
            self.shared.borrow(), credit, existing.inner, head_obs.inner, view,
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
            self.shared.borrow(), credit, obs.inner, head_obs.inner, view,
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
        let tracked inner = live_leave_observer(self.shared.borrow(), credit, obs.inner);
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
            self.shared.borrow(), credit, obs.inner, retired.inner, view,
        );
        MpCycleObserver { inner }
    }

    /// Binds a consumer-produced [`MpDequeue`] receipt to this live session.
    pub proof fn bind_dequeue<C: Role>(
        &self,
        consumer: &Consumer<T, C, S>,
        deq: &MpDequeue<T, S>,
    )
        requires
            self.matches_consumer(consumer),
            deq.matches_consumer(consumer),
        ensures
            self.dequeued(deq),
    {}

    /// Binds a consumer-produced [`MpHeadObservation`] to this live session.
    pub proof fn bind_head_observation<C: Role>(
        &self,
        consumer: &Consumer<T, C, S>,
        head_obs: &MpHeadObservation,
    )
        requires
            self.matches_consumer(consumer),
            head_obs.matches_consumer(consumer),
        ensures
            self.head_observation_valid(head_obs),
    {}

    /// Carries a completed offer into a later consumer observation.
    pub proof fn visible_offer<C: Role>(
        &self, consumer: &Consumer<T, C, S>, receipt: &MpOfferReceipt<T, S>, item: T, view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.published_offer(receipt, item),
            view.contains(receipt.completed_at()),
        ensures
            receipt.visible_to(consumer, view),
            receipt.item() == Some(item),
    {
        ThreadView::contains_trans(view, receipt.end_view, receipt.pub_receipt.unwrap().1@.4);
    }

    /// Project one actual release into the front evidence used by poll and peek.
    /// The fill keeps all reservation and position rights.
    pub proof fn project_fill(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked fill: &MpFillReceipt<T, S>, idx: int, item: T,
    ) -> (tracked front: MpOfferReceipt<T, S>)
        requires self.published_fill_at(fill, idx, item),
        ensures
            self.projects_fill(&front, fill, idx, item),
            front.item() == Some(item),
            front.accepted(),
            fill.has_index(idx),
            front.generation() == fill.generation_at(idx),
            front.slot_position() == fill.slot_position(idx),
            front.started_at() == fill.started_at(),
            front.completed_at() == fill.publication_at(idx),
            !self.published_offer(&front, item),
        opens_invariants [self.namespace()]
    {
        let tracked release = clone_publication(
            self.shared.borrow(), credit, fill.pub_receipts.tracked_borrow(idx),
        );
        MpOfferReceipt {
            tail_word: fill.tail_word,
            start_view: fill.start_view,
            end_view: release.1@.4,
            position: release.1@.0,
            item: Some(release.1@.3),
            pub_receipt: Some(release),
            pos_tok: None,
            start_bound: None,
            end_read: None,
            refusal: None,
            _storage: PhantomData,
        }
    }

    /// The position, generation, occurrence, value and release view all agree.
    pub open spec fn projects_fill(
        &self, front: &MpOfferReceipt<T, S>, fill: &MpFillReceipt<T, S>, idx: int, item: T,
    ) -> bool {
        &&& self.published_fill_at(fill, idx, item)
        &&& front.slot_position() == fill.slot_position(idx)
        &&& self.same_fill_publication(front, fill, idx)
    }

    pub closed spec fn same_fill_publication(
        &self, front: &MpOfferReceipt<T, S>, fill: &MpFillReceipt<T, S>, idx: int,
    ) -> bool {
        &&& fill.pub_receipts.contains_key(idx)
        &&& front.pub_receipt matches Some(pr)
        &&& observations::pub_issued(pr, self.shared@.constant().pub_log)
        &&& pr.1@ == fill.pub_receipts[idx].1@
        &&& front.item == Some(pr.1@.3)
        &&& front.end_view == pr.1@.4
        &&& front.start_view == fill.start_view
        &&& front.pos_tok.is_none()
    }

    pub proof fn visible_fill<C: Role>(
        &self, consumer: &Consumer<T, C, S>, front: &MpOfferReceipt<T, S>,
        fill: &MpFillReceipt<T, S>, idx: int, item: T, view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.projects_fill(front, fill, idx, item),
            view.contains(fill.publication_at(idx)),
        ensures front.visible_to(consumer, view),
    {}

    /// A fill can release each item at a different view, even within one reservation.
    pub proof fn fill_publication(
        &self, fill: &MpFillReceipt<T, S>, idx: int, item: T,
    )
        requires self.published_fill_at(fill, idx, item),
        ensures
            fill.publication_at(idx).contains(fill.started_at()),
            fill.completed_at().contains(fill.publication_at(idx)),
    {}

    pub(in crate::queues) proof fn expose_fill_publication<C: Role>(
        &self, consumer: &Consumer<T, C, S>, fill: &MpFillReceipt<T, S>,
        idx: int, item: T, view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.published_fill_at(fill, idx, item),
            view.contains(fill.publication_at(idx)),
        ensures
            consumer.arc().mp_attached(),
            fill.pub_receipts.contains_key(idx),
            observations::pub_issued(fill.pub_receipts[idx], consumer.arc().mp_live_shared().constant().pub_log),
            fill.pub_receipts[idx].1@.0 == fill.slot_position(idx),
            fill.pub_receipts[idx].1@.3 == item,
            view.contains(fill.pub_receipts[idx].1@.4),
    {}

    /// A consumer can authenticate an acquired fill release even without
    /// knowing beforehand whether that publication was visible.
    pub proof fn acquired_fill_at<C: Role>(
        tracked &self, tracked credit: OpenInvariantCredit, consumer: &Consumer<T, C, S>,
        tracked read: &crate::queues::MpRead<T, S>, tracked fill: &MpFillReceipt<T, S>,
        idx: int, item: T, before: ThreadView, after: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.published_fill_at(fill, idx, item),
            read.issued_for(consumer, before, after),
            read.item().is_some(),
            read.position() == Some(fill.slot_position(idx)),
        ensures
            read.item() == Some(item),
            after.contains(fill.publication_at(idx)),
            after.contains(fill.started_at()),
        opens_invariants [self.namespace()]
    {
        let tracked seen = read.publication(consumer, before, after);
        authenticate_pub_unique(self.shared.borrow(), credit, seen, fill.pub_receipts.tracked_borrow(idx));
        ThreadView::contains_trans(after, fill.publication_at(idx), fill.started_at());
    }

    /// A successful observation acquires the publication, including the producer's earlier writes.
    pub proof fn acquired_offer<C: Role>(
        tracked &self, tracked credit: OpenInvariantCredit, consumer: &Consumer<T, C, S>,
        tracked read: &crate::queues::MpRead<T, S>, tracked offer: &MpOfferReceipt<T, S>,
        item: T, before: ThreadView, after: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.published_offer(offer, item),
            read.issued_for(consumer, before, after),
            read.item().is_some(),
            read.position() == Some(offer.slot_position()),
        ensures
            read.item() == Some(item),
            after.contains(offer.completed_at()),
            after.contains(offer.started_at()),
        opens_invariants [self.namespace()]
    {
        let tracked seen = read.publication(consumer, before, after);
        authenticate_pub_unique(self.shared.borrow(), credit, seen, offer.pub_receipt.tracked_borrow());
        ThreadView::contains_trans(after, offer.completed_at(), offer.started_at());
    }

    /// Authenticates that a dequeued item at `offer.slot_position()` equals the offered item.
    pub proof fn dequeued_matches_offer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked deq: &MpDequeue<T, S>,
        tracked offer: &MpOfferReceipt<T, S>,
        offered: T,
    )
        requires
            self.dequeued(deq),
            self.published_offer(offer, offered),
            deq.position() == offer.slot_position(),
        ensures
            offer.accepted(),
            deq.generation() == offer.generation(),
            deq.published_view() == offer.completed_at(),
            deq.published_view().contains(offer.started_at()),
            deq.item() == offered,
        opens_invariants [self.namespace()]
    {
        let tracked pr = offer.pub_receipt.tracked_borrow();
        authenticate_pub_unique(self.shared.borrow(), credit, &deq.receipt, pr);
    }

    /// Authenticates that a dequeued item at `fill.slot_position(idx)` equals the filled item.
    pub proof fn dequeued_matches_fill_at(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked deq: &MpDequeue<T, S>,
        tracked fill: &MpFillReceipt<T, S>,
        idx: int,
        filled: T,
    )
        requires
            self.dequeued(deq),
            self.published_fill_at(fill, idx, filled),
            deq.position() == fill.slot_position(idx),
        ensures
            fill.has_index(idx),
            deq.generation() == fill.generation_at(idx),
            deq.published_view() == fill.publication_at(idx),
            deq.item() == filled,
            deq.published_view().contains(fill.started_at()),
            fill.completed_at().contains(deq.published_view()),
        opens_invariants [self.namespace()]
    {
        let tracked pr = fill.pub_receipts.tracked_borrow(idx);
        authenticate_pub_unique(self.shared.borrow(), credit, &deq.receipt, pr);
    }

    /// Authenticates that a single consumer's currently held front item (from `peek` or a
    /// `drain_while` stop) at `offer.slot_position()` equals the offered item.
    pub proof fn mp_held_matches_offer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>,
        tracked offer: &MpOfferReceipt<T, S>,
        offered: T,
        view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view),
            consumer.mp_held_item().is_some(),
            self.published_offer(offer, offered),
            consumer.mp_consumed() == offer.slot_position(),
        ensures
            consumer.mp_held_item() == Some(offered),
            view.contains(offer.completed_at()),
            view.contains(offer.started_at()),
        opens_invariants [self.namespace()]
    {
        let tracked held_pr = consumer.borrow_mp_held_receipt(view);
        let tracked pr = offer.pub_receipt.tracked_borrow();
        authenticate_pub_unique(self.shared.borrow(), credit, held_pr, pr);
        ThreadView::contains_trans(view, offer.completed_at(), offer.started_at());
    }

    /// Authenticates that a single consumer's currently held front item (from `peek` or a
    /// `drain_while` stop) at `fill.slot_position(idx)` equals the filled item.
    pub proof fn mp_held_matches_fill_at(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>,
        tracked fill: &MpFillReceipt<T, S>,
        idx: int,
        filled: T,
        view: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view),
            consumer.mp_held_item().is_some(),
            self.published_fill_at(fill, idx, filled),
            consumer.mp_consumed() == fill.slot_position(idx),
        ensures
            consumer.mp_held_item() == Some(filled),
            view.contains(fill.publication_at(idx)),
            view.contains(fill.started_at()),
        opens_invariants [self.namespace()]
    {
        let tracked held_pr = consumer.borrow_mp_held_receipt(view);
        let tracked pr = fill.pub_receipts.tracked_borrow(idx);
        authenticate_pub_unique(self.shared.borrow(), credit, held_pr, pr);
        ThreadView::contains_trans(view, fill.publication_at(idx), fill.started_at());
    }

    /// Clones a valid head observation for any active observer whose floor is at or below the observed head.
    pub proof fn clone_head_observation(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked head_obs: &MpHeadObservation,
        tracked obs: &MpCycleObserver,
        view: ThreadView,
    ) -> (tracked copy: MpHeadObservation)
        requires
            self.head_observation_valid(head_obs),
            self.observer_ready(obs, view),
            obs.floor() <= head_obs.position(),
        ensures
            self.head_observation_valid(&copy),
            self.head_observation_ok(&copy, obs),
            copy.position() == head_obs.position(),
            copy.seen_at() == head_obs.seen_at(),
        opens_invariants [self.namespace()]
    {
        let tracked inner = clone_head_read(
            self.shared.borrow(), credit, &head_obs.inner, &obs.inner,
        );
        MpHeadObservation { inner, prior_bound: None }
    }

    /// Orders an earlier head observation at or below a later consumer head release's prior position.
    pub proof fn head_observation_order(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked earlier: &MpHeadObservation,
        tracked later: &MpHeadObservation,
    )
        requires
            self.head_observation_valid(earlier),
            self.head_observation_valid(later),
            later.release_before() matches Some(b) && b.contains(earlier.seen_at()),
        ensures
            later.prior_position().is_some(),
            earlier.position() <= later.prior_position().unwrap(),
        opens_invariants [self.namespace()]
    {
        let tracked sb = later.prior_bound.tracked_borrow();
        live_head_bound_order(self.shared.borrow(), credit, &earlier.inner, sb);
    }

    /// Orders any observer ready at `obs_view` at or below a later consumer head release's prior position.
    pub proof fn head_observation_after_observer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked obs: &MpCycleObserver,
        tracked head_obs: &MpHeadObservation,
        obs_view: ThreadView,
    )
        requires
            self.observer_ready(obs, obs_view),
            self.head_observation_valid(head_obs),
            head_obs.release_before() matches Some(b) && b.contains(obs_view),
        ensures
            head_obs.prior_position().is_some(),
            obs.floor() <= head_obs.prior_position().unwrap(),
        opens_invariants [self.namespace()]
    {
        let tracked sb = head_obs.prior_bound.tracked_borrow();
        live_head_bound_after_observer(self.shared.borrow(), credit, &obs.inner, sb, obs_view);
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
        ensures
            self.observer_ready(final(obs), view),
            final(obs).id() == old(obs).id(),
            final(obs).floor() == old(obs).floor(),
            final(obs).share() == old(obs).share(),
            final(obs).is_sole(),
            self.consumer_head_ready(final(head), view),
            final(head).cycle_floor() == new_floor,
            self.owns_budget(&replenished),
            replenished.remaining() == (new_floor - old(head).cycle_floor()) as nat,
        opens_invariants [self.namespace()]
    {
        let tracked inner = live_slide_cycle_floor_sole(
            self.shared.borrow(), credit, &mut obs.inner, &mut head.floor, new_floor, view,
        );
        MpCycleBudget { inner: inner.0, permits: inner.1 }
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
            final(head).cycle_floor() == new_floor,
            self.owns_budget(&out.2),
            out.2.remaining() == (new_floor - old(head).cycle_floor()) as nat,
        opens_invariants [self.namespace()]
    {
        let tracked (o1, o2, extra) = live_slide_cycle_floor_pair(
            self.shared.borrow(), credit, obs1.inner, obs2.inner, &mut head.floor, new_floor, view,
        );
        (MpCycleObserver { inner: o1 }, MpCycleObserver { inner: o2 }, MpCycleBudget { inner: extra.0, permits: extra.1 })
    }

    /// Publications outside the held front's window are in later chunks.
    /// Other producers may keep reserving while the front stays held.
    pub proof fn cross_chunk_order(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>, view: ThreadView,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked first: &MpOfferReceipt<T, S>, first_item: T,
        tracked last: &MpOfferReceipt<T, S>, last_item: T,
    )
        requires
            !self.is_bounded(),
            self.window() == 2 * (self.chunk_slots() as int - 1),
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view), consumer.mp_held_item().is_some(),
            self.consumer_head_ready(head, view), self.owns_budget(budget),
            self.published_offer(first, first_item), self.published_offer(last, last_item),
            first.slot_position() == consumer.mp_consumed(),
            2 * first.slot_position() + self.window() < 2 * (last.slot_position() + 1),
        ensures
            first.accepted(), last.accepted(),
            first.generation() < last.generation(),
        opens_invariants [self.namespace()]
    {
        let tracked held = consumer.held_mp_head(view);
        publications_span_chunks(
            self.shared.borrow(), credit, held,
            first.pub_receipt.tracked_borrow(), last.pub_receipt.tracked_borrow(),
        );
    }

    /// Locate the unfilled reservation while the consumer holds the front.
    pub(in crate::queues) proof fn pending_chunk_order(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>, view: ThreadView,
        tracked first: &MpOfferReceipt<T, S>, first_item: T,
        tracked granted: &LiveGrant<T, S>,
    )
        requires
            !self.is_bounded(),
            self.window() == 2 * (self.chunk_slots() as int - 1),
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view), consumer.mp_held_item().is_some(),
            self.published_offer(first, first_item),
            first.slot_position() == consumer.mp_consumed(),
            observations::gen_issued(granted.2, self.shared@.constant().gen_log),
            granted.0.right().ticket.instance_id() == granted.2.1@.1.key.registry,
            2 * first.slot_position() + self.window() < 2 * (granted.0.right().position + 1),
        ensures first.generation() < granted.2.1@.0,
        opens_invariants [self.namespace()]
    {
        let tracked held = consumer.held_mp_head(view);
        pending_after_front(
            self.shared.borrow(), credit, held,
            first.pub_receipt.tracked_borrow(), granted,
        );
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
            self.shared.borrow(), credit, er1, sb2, first.position, second.position,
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
            self.shared.borrow(), credit, er1, sb2, first.position, second.entries[0].0,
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
            self.shared.borrow(), credit, er1, sb2, first.entries[(moved - 1) as int].0, second.position,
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
            self.shared.borrow(), credit, er1, sb2,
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
        let tracked tok1_back = distinct_pub_positions(self.shared.borrow(), credit, tok1, tok2);
        first.pos_tok = Some(tok1_back);
    }

    /// A peer can reserve between parts of a fill. Its offer occupies
    /// its own position even when the payloads compare equal.
    pub proof fn offer_outside_fill(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked offer: &mut MpOfferReceipt<T, S>, item: T,
        tracked fill: &MpFillReceipt<T, S>, input: Seq<T>,
    )
        requires
            self.published_offer(old(offer), item),
            forall |i: int| 0 <= i < input.len() ==>
                #[trigger] self.published_fill_at(fill, i, input[i]),
        ensures
            *final(offer) == *old(offer),
            forall |i: int| 0 <= i < input.len() ==>
                #[trigger] fill.slot_position(i) != old(offer).slot_position(),
        opens_invariants [self.namespace()]
    {
        if exists |i: int| 0 <= i < input.len()
            && #[trigger] fill.slot_position(i) == offer.slot_position()
        {
            let i = choose |i: int| 0 <= i < input.len()
                && #[trigger] fill.slot_position(i) == offer.slot_position();
            assert(self.published_fill_at(fill, i, input[i]));
            let tracked single = offer.pos_tok.tracked_take();
            let tracked entry = fill.pos_toks.tracked_borrow(i);
            distinct_pub_positions(self.shared.borrow(), credit, single, entry);
            assert(false);
        }
    }

    /// Independent fills can alternate their reservations. Each accepted
    /// item occupies a distinct position, including equal items.
    pub proof fn disjoint_fills(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked left: &mut MpFillReceipt<T, S>, a: Seq<T>,
        tracked right: &MpFillReceipt<T, S>, b: Seq<T>,
    )
        requires
            forall |i: int| 0 <= i < a.len() ==>
                #[trigger] self.published_fill_at(old(left), i, a[i]),
            forall |j: int| 0 <= j < b.len() ==>
                #[trigger] self.published_fill_at(right, j, b[j]),
        ensures
            *final(left) == *old(left),
            forall |i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() ==>
                #[trigger] old(left).slot_position(i) != #[trigger] right.slot_position(j),
        opens_invariants [self.namespace()]
    {
        if exists |i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len()
            && #[trigger] left.slot_position(i) == #[trigger] right.slot_position(j)
        {
            let (i, j) = choose |i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len()
                && #[trigger] left.slot_position(i) == #[trigger] right.slot_position(j);
            assert(self.published_fill_at(left, i, a[i]));
            assert(self.published_fill_at(right, j, b[j]));
            let tracked from_left = left.pos_toks.tracked_remove(i);
            let tracked from_right = right.pos_toks.tracked_borrow(j);
            distinct_pub_positions(self.shared.borrow(), credit, from_left, from_right);
            assert(false);
        }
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
        authenticate_pub_unique(self.shared.borrow(), credit, pr1, pr2);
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
        tail_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, er);
    }

    /// The refusal reads the bounded tail while the consumer still holds
    /// the peeked item. It cannot cite a head beyond the held reader.
    pub proof fn offer_refusal_behind_held_head(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>, view: ThreadView,
        tracked receipt: &MpOfferReceipt<T, S>, observer: &MpCycleObserver,
    )
        requires
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view),
            consumer.mp_held_item().is_some(),
            self.refused_offer(receipt, observer),
        ensures
            self.is_bounded(),
            receipt.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front <= 2 * consumer.mp_consumed()
                &&& tail - front == self.window()
            },
        opens_invariants [self.namespace()]
    {
        let tracked held = consumer.held_mp_head(view);
        let tracked full = receipt.refusal.tracked_borrow();
        tail_read_behind_capacity(self.shared.borrow(), credit, held, &full.tail);
    }

    /// An outstanding peek keeps the bounded reader at a known head.
    pub proof fn offer_behind_held_head(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>, view: ThreadView,
        tracked receipt: &MpOfferReceipt<T, S>, item: T,
    )
        requires
            self.is_bounded(),
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view),
            consumer.mp_held_item().is_some(),
            self.published_offer(receipt, item),
        ensures
            2 * receipt.slot_position() + 1 <= 2 * consumer.mp_consumed() + self.window(),
        opens_invariants [self.namespace()]
    {
        let tracked held = consumer.held_mp_head(view);
        let tracked er = receipt.end_read.tracked_borrow();
        tail_read_behind_capacity(self.shared.borrow(), credit, held, er);
    }

    /// An outstanding peek keeps the bounded reader at a known head.
    pub proof fn fill_behind_held_head(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked consumer: &Consumer<T, Single, S>, view: ThreadView,
        tracked receipt: &MpFillReceipt<T, S>, moved: nat,
    )
        requires
            self.is_bounded(),
            self.matches_consumer(consumer),
            consumer.mp_attached_at(view),
            consumer.mp_held_item().is_some(),
            self.published_fill(receipt, moved),
            moved > 0,
        ensures
            2 * receipt.slot_position(moved - 1) + 1 <= 2 * consumer.mp_consumed() + self.window(),
        opens_invariants [self.namespace()]
    {
        let tracked held = consumer.held_mp_head(view);
        let tracked er = receipt.end_read.tracked_borrow();
        tail_read_behind_capacity(self.shared.borrow(), credit, held, er);
    }

    /// The final reservation of a nonempty fill fits the same cycle as its tail read.
    pub proof fn fill_position_budget_bound(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked receipt: &MpFillReceipt<T, S>, moved: nat, view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            self.published_fill(receipt, moved),
            moved > 0,
        ensures
            2 * receipt.slot_position(moved - 1) + 1 <= head.cycle_floor()
                + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int),
        opens_invariants [self.namespace()]
    {
        let tracked er = receipt.end_read.tracked_borrow();
        tail_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, er);
    }

    /// A peek or poll that saw an item used a position reserved by a producer.
    pub proof fn read_position_budget_bound<C: Role>(
        tracked &self, tracked credit: OpenInvariantCredit,
        consumer: &Consumer<T, C, S>, tracked head: &MpConsumerHead<T, S>,
        tracked budget: &MpCycleBudget, tracked read: &crate::queues::MpRead<T, S>,
        before: ThreadView, after: ThreadView,
    )
        requires
            self.matches_consumer(consumer),
            self.consumer_head_ready(head, before),
            self.owns_budget(budget),
            read.issued_for(consumer, before, after),
            read.item().is_some(),
        ensures
            read.position().is_some(),
            2 * (read.position().unwrap() + 1) <= head.cycle_floor()
                + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int),
        opens_invariants [self.namespace()]
    {
        let tracked pub_read = read.publication(consumer, before, after);
        publication_budget_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, pub_read);
    }

    /// Bounds a reservation before the producer publishes its item.
    pub(in crate::queues) proof fn reservation_budget_bound(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked read: &TailRead, view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            observations::issued(*read, self.shared@.constant().tail_reads),
        ensures
            read.1@.1 <= head.cycle_floor()
                + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int),
        opens_invariants [self.namespace()]
    {
        tail_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, read);
    }

    pub(in crate::queues) proof fn expose_consumer_publications<C: Role>(
        &self, consumer: &Consumer<T, C, S>,
    )
        requires self.matches_consumer(consumer),
        ensures
            self.shared@.namespace() == self.namespace(),
            consumer.arc().mp_attached(),
            consumer.arc().mp_live_shared().constant().pub_log == self.shared@.constant().pub_log,
    {}

    pub(in crate::queues) proof fn expose_dequeued_publication(
        &self, deq: &MpDequeue<T, S>,
    )
        requires self.dequeued(deq),
        ensures
            observations::pub_issued(deq.receipt, self.shared@.constant().pub_log),
            deq.receipt.1@.0 == deq.position(),
    {}

    /// Bounds a head observation by the positions already reserved by producers.
    pub proof fn head_position_budget_bound(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>,
        tracked budget: &MpCycleBudget,
        tracked observed: &MpHeadObservation,
        view: ThreadView,
    )
        requires
            self.consumer_head_ready(head, view),
            self.owns_budget(budget),
            self.head_observation_valid(observed),
        ensures
            observed.position() <= head.cycle_floor()
                + (MP_TICKET_PERIOD - 1 - self.window() - budget.remaining() as int),
        opens_invariants [self.namespace()]
    {
        head_read_budget_upper_bound(self.shared.borrow(), credit, &head.floor, &budget.inner, &observed.inner);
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
        ThreadView::contains_trans(new_view, old_view, self.shared@.constant().base);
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
        ThreadView::contains_trans(new_view, old_view, self.shared@.constant().base);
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
            (*producer.arc()).head_counter().loc() == self.shared@.constant().words.head(),
            self.shared@.constant().observer.is_none(),
            self.shared@.constant().observer_ready(observer.inner, view),
            self.shared@.namespace() == self.namespace(),
    {}

    pub(super) proof fn close_producer_head_call(
        &self,
        observer: &MpCycleObserver,
        tracked head_read: HeadRead,
        view: ThreadView,
    ) -> (tracked head_obs: MpHeadObservation)
        requires
            self.shared@.constant().observer_ready(observer.inner, view),
            self.shared@.constant().head_read_ok(head_read, observer.inner),
            view.contains(head_read.1@.0.observation().seen),
        ensures
            self.observer_ready(observer, view),
            self.head_observation_valid(&head_obs),
            self.head_observation_ok(&head_obs, observer),
            view.contains(head_obs.seen_at()),
    {
        MpHeadObservation { inner: head_read, prior_bound: None }
    }

    pub(in crate::queues) proof fn open_producer_call(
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
                &self.shared@,
                match &self.ring {
                    Some(r) => Some(&r@),
                    None => None,
                },
            ),
            self.shared@.constant().observer.is_none(),
            self.shared@.constant().observer_ready(observer.inner, view),
            budget_id(budget.inner) == self.shared@.constant().cycle.id(),
            budget.permits.instance_id() == self.shared@.constant().cycle.id(),
            budget.permits.count() == budget_count(budget.inner),
            budget_count(budget.inner) == budget.remaining(),
            self.shared@.constant().words.bounded() == self.is_bounded(),
            self.shared@.constant().words.window() == self.window(),
            self.shared@.constant().slots == self.chunk_slots(),
            obs_floor(observer.inner.token) == observer.floor(),
    {}

    /// The winning read bounds the end of this part of a fill. When the
    /// consumer has already released every earlier position and this call
    /// holds the remaining credit, no other reservation fits before it.
    pub(in crate::queues) proof fn account_fill_part(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, tracked budget: &MpCycleBudget,
        tracked read: &TailRead, obs: &MpCycleObserver, view: ThreadView,
        start: int, units: int,
    )
        requires
            self.consumer_head_ready(head, view),
            self.shared@.constant().observer_ready(obs.inner, view),
            budget_id(budget.inner) == self.shared@.constant().cycle.id(),
            budget.permits.instance_id() == self.shared@.constant().cycle.id(),
            budget.permits.count() == budget_count(budget.inner),
            budget_count(budget.inner) + units == MP_TICKET_PERIOD - 1 - self.window(),
            observations::issued(*read, self.shared@.constant().tail_reads),
            observations::reached(*read, start + units),
            head.cycle_floor() <= start + 1,
            head.cycle_floor() % 2 == 0,
            start % 2 == 0,
        ensures
            self.observer_ready(obs, view), self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            start == head.cycle_floor(),
        opens_invariants [self.namespace()]
    {
        self.reservation_budget_bound(credit, head, budget, read, view);
        assert(start <= head.cycle_floor() + 1);
    }

    pub(in crate::queues) proof fn close_offer_call(
        &self,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        start_view: ThreadView,
        end_view: ThreadView,
        tracked event: Option<Published<S, Chunk<T, S>>>,
        tracked start_bound: Option<StartBound>,
        tracked end_read: Option<TailRead>,
        tracked refusal: Option<FullSample>,
        result: Result<(), T>,
        item: T,
    ) -> (tracked receipt: MpOfferReceipt<T, S>)
        requires
            end_view.contains(start_view),
            refusal.is_some() == result.is_err(),
            refusal matches Some(full) ==> {
                &&& full.issued(self.shared@.constant(), observer.inner, start_view, end_view)
                &&& (end_read matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
            },
            self.shared@.constant().observer_ready(observer.inner, end_view),
            budget_id(budget.inner) == self.shared@.constant().cycle.id(),
            budget.permits.instance_id() == self.shared@.constant().cycle.id(),
            budget.permits.count() == budget_count(budget.inner),
            event.is_some() == result.is_ok(),
            start_bound.is_some() == result.is_ok(),
            end_read.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let sent = event.unwrap();
                let sb = start_bound.unwrap();
                let er = end_read.unwrap();
                let p = published_pos(sent);
                &&& published_on_tail(sent, self.shared@.constant().words.tail())
                &&& published_item(sent, item)
                &&& 0 <= p
                &&& observations::pub_issued(sent.auth.0, self.shared@.constant().pub_log)
                &&& sent.auth.0.1@.0 == p
                &&& sent.auth.0.1@.3 == item
                &&& sent.auth.0.1@.4 == end_view
                &&& sent.auth.1.instance_id() == self.shared@.constant().pub_slots.id()
                &&& sent.auth.1.element() == p
                &&& observations::start_bound_issued(sb, self.shared@.constant().start_bounds)
                &&& sb.1@.0 == start_view
                &&& sb.1@.2 == 2 * p
                &&& observations::issued(er, self.shared@.constant().tail_reads)
                &&& end_view.contains(er.1@.0.observation().seen)
                &&& observations::reached(er, 2 * p + 2)
            },
        ensures
            self.observer_ready(observer, end_view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            receipt.accepted() == result.is_ok(),
            receipt.started_at() == start_view,
            receipt.completed_at() == end_view,
            receipt.full_observation().is_some() == result.is_err(),
            result.is_err() ==> self.refused_offer(&receipt, observer),
            result.is_err() ==> (receipt.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == self.window()
            }),
            result.is_ok() ==> {
                &&& self.published_offer(&receipt, item)
                &&& receipt.slot_position() == published_pos(event.unwrap())
                &&& receipt.generation() == event.unwrap().auth.0.1@.1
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
                tail_word: self.shared@.constant().words.tail(),
                start_view,
                end_view,
                position,
                item: Some(item),
                pub_receipt: Some(pr),
                pos_tok: Some(pt),
                start_bound,
                end_read,
                refusal,
                _storage: PhantomData,
            }
        } else {
            MpOfferReceipt {
                tail_word: self.shared@.constant().words.tail(),
                start_view,
                end_view,
                position: 0int,
                item: None,
                pub_receipt: None,
                pos_tok: None,
                start_bound: None,
                end_read: None,
                refusal,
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
        tracked refusal: Option<FullSample>,
        old_items: Vec<T>,
        final_items: Vec<T>,
        moved: usize,
    ) -> (tracked receipt: MpFillReceipt<T, S>)
        requires
            end_view.contains(start_view),
            refusal.is_some() == (moved < old_items@.len()),
            refusal matches Some(full) ==> {
                &&& full.issued(self.shared@.constant(), observer.inner, start_view, end_view)
                &&& (end_read matches Some(er) ==> er.1@.1 <= full.tail.1@.1)
            },
            self.shared@.constant().observer_ready(observer.inner, end_view),
            budget_id(budget.inner) == self.shared@.constant().cycle.id(),
            budget.permits.instance_id() == self.shared@.constant().cycle.id(),
            budget.permits.count() == budget_count(budget.inner),
            0 <= moved <= old_items@.len(),
            allocated_capacity(final_items) == allocated_capacity(old_items),
            forall |i: int| #[trigger] events.contains_key(i) <==> 0 <= i < moved,
            forall |i: int| #[trigger] events.contains_key(i) ==> {
                let sent = events[i];
                let p = published_pos(sent);
                &&& published_on_tail(sent, self.shared@.constant().words.tail())
                &&& published_item(sent, old_items@[i])
                &&& 0 <= p
                &&& observer.floor() <= 2 * p
                &&& observations::pub_issued(sent.auth.0, self.shared@.constant().pub_log)
                &&& sent.auth.0.1@.0 == p
                &&& sent.auth.0.1@.3 == old_items@[i]
                &&& end_view.contains(sent.auth.0.1@.4)
                &&& sent.auth.0.1@.4.contains(start_view)
                &&& sent.auth.1.instance_id() == self.shared@.constant().pub_slots.id()
                &&& sent.auth.1.element() == p
            },
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] published_pos(events[i]) < #[trigger] published_pos(events[j]),
            start_bound.is_some() == (moved > 0),
            end_read.is_some() == (moved > 0),
            moved > 0 ==> {
                let sb = start_bound.unwrap();
                let er = end_read.unwrap();
                &&& observations::start_bound_issued(sb, self.shared@.constant().start_bounds)
                &&& sb.1@.0 == start_view
                &&& sb.1@.2 == 2 * published_pos(events[0])
                &&& observations::issued(er, self.shared@.constant().tail_reads)
                &&& end_view.contains(er.1@.0.observation().seen)
                &&& observations::reached(er, 2 * published_pos(events[moved - 1]) + 2)
            },
        ensures
            self.observer_ready(observer, end_view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            MpFillReceipt::<T, S>::preserves_capacity(old_items, final_items),
            receipt.started_at() == start_view,
            receipt.completed_at() == end_view,
            receipt.full_observation().is_some() == (moved < old_items@.len()),
            (moved < old_items@.len()) ==> self.refused_fill(&receipt, observer),
            moved < old_items@.len() ==> (receipt.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == self.window()
            }),
            moved > 0 ==> receipt.slot_position(moved as int - 1) == published_pos(events[moved as int - 1]),
            receipt.count() == moved as nat,
            self.published_fill(&receipt, moved as nat),
            forall |i: int| #[trigger] receipt.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] self.published_fill_at(&receipt, i, old_items@[i]),
            forall |i: int| 0 <= i < moved ==>
                0 <= #[trigger] receipt.slot_position(i) && observer.floor() <= 2 * receipt.slot_position(i),
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] receipt.slot_position(i) < #[trigger] receipt.slot_position(j),
    {
        let ghost entries = Map::new(
            events.dom(),
            |i: int| (published_pos(events[i]), old_items@[i]),
        );
        let tracked (pub_receipts, pos_toks) = extract_fill_auth(
            self.shared@.constant(), events, old_items@, start_view, end_view, moved as nat,
        );
        let tracked receipt = MpFillReceipt {
            tail_word: self.shared@.constant().words.tail(),
            start_view,
            end_view,
            count: moved as nat,
            entries,
            pub_receipts,
            pos_toks,
            start_bound,
            end_read,
            refusal,
            _storage: PhantomData,
        };
        assert forall |i: int| 0 <= i < moved implies
            #[trigger] self.published_fill_at(&receipt, i, old_items@[i]) by {
            assert(events.contains_key(i));
            assert(entries.contains_key(i));
            assert(pub_receipts.contains_key(i));
        };
        assert forall |i: int| 0 <= i < moved implies
            0 <= #[trigger] receipt.slot_position(i) && observer.floor() <= 2 * receipt.slot_position(i) by {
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
    pub closed spec fn paired(&self) -> bool {
        &&& self.permits.instance_id() == budget_id(self.inner)
        &&& self.permits.count() == budget_count(self.inner)
    }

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
            old(self).paired() ==> part.paired() && final(self).paired(),
            final(self).same_queue(old(self)),
    {
        let tracked inner = budget_split(&mut self.inner, amount);
        let tracked permits = self.permits.split(if self.permits.count() >= amount { amount } else { 0 });
        Self { inner, permits }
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
            old(self).paired() && other.paired() ==> final(self).paired(),
    {
        if self.permits.instance_id() == other.permits.instance_id() {
            self.permits.join(other.permits);
        }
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
    /// The signed counter read at this head observation, including the sign bit.
    pub closed spec fn ticket(&self) -> i64 {
        self.inner.1@.0.observation().ticket
    }

    /// A logical position has only one signed representation.
    pub proof fn identify_ticket<T, C: Role, S: SlotStorage<T>>(
        &self, consumer: &Consumer<T, C, S>, expected: i64,
    )
        requires
            self.matches_consumer(consumer),
            (self.position() - expected as int) % MP_TICKET_PERIOD == 0,
        ensures self.ticket() == expected,
    {
        crate::queues::verus::sp_credit::one_ticket_per_position(self.ticket(), expected, self.position());
    }

    /// Logical head counter position observed.
    pub closed spec fn position(&self) -> int {
        self.inner.1@.1
    }

    /// Thread view at which this head observation was taken.
    pub closed spec fn seen_at(&self) -> ThreadView {
        self.inner.1@.0.observation().seen
    }

    /// Starting view of the consumer head release that produced this observation, if any.
    pub closed spec fn release_before(&self) -> Option<ThreadView> {
        match self.prior_bound {
            Some(sb) => Some(sb.1@.0),
            None => None,
        }
    }

    /// Prior head counter position before the consumer head release, if any.
    pub closed spec fn prior_position(&self) -> Option<int> {
        match self.prior_bound {
            Some(sb) => Some(sb.1@.2),
            None => None,
        }
    }

    /// Whether this head observation was issued by `consumer`'s live-MP protocol.
    pub closed spec fn matches_consumer<T, C: Role, S: SlotStorage<T>>(
        &self,
        consumer: &Consumer<T, C, S>,
    ) -> bool {
        &&& consumer.arc().mp_attached()
        &&& ({
            let key = consumer.arc().mp_live_shared().constant();
            let (ev, pos) = self.inner.1@;
            &&& observations::issued(self.inner, key.head_reads)
            &&& ev.observation().word == key.words.head()
            &&& ev.observation().seen.contains(key.base)
            &&& ev.observation().seen.contains(ev.observation().message)
            &&& represents(ev.observation().ticket, pos)
            &&& pos % 2 == 0
            &&& (self.prior_bound matches Some(sb) ==>
                observations::start_bound_issued(sb, key.head_bounds))
        })
    }

    pub(in crate::queues) proof fn from_head_release<T, C: Role, S: SlotStorage<T>>(
        consumer: &Consumer<T, C, S>,
        tracked inner: HeadRead,
        tracked prior_bound: Option<StartBound>,
    ) -> (tracked obs: Self)
        requires
            consumer.arc().mp_attached(),
            ({
                let key = consumer.arc().mp_live_shared().constant();
                let (ev, pos) = inner.1@;
                &&& observations::issued(inner, key.head_reads)
                &&& ev.observation().word == key.words.head()
                &&& ev.observation().seen.contains(key.base)
                &&& ev.observation().seen.contains(ev.observation().message)
                &&& represents(ev.observation().ticket, pos)
                &&& pos % 2 == 0
                &&& (prior_bound matches Some(sb) ==>
                    observations::start_bound_issued(sb, key.head_bounds))
            }),
        ensures
            obs.matches_consumer(consumer),
            obs.position() == inner.1@.1,
            obs.seen_at() == inner.1@.0.observation().seen,
            obs.release_before() == match prior_bound {
                Some(sb) => Some(sb.1@.0),
                None => None,
            },
            obs.prior_position() == match prior_bound {
                Some(sb) => Some(sb.1@.2),
                None => None,
            },
    {
        Self { inner, prior_bound }
    }

    pub(in crate::queues) proof fn combine_passes<T, C: Role, S: SlotStorage<T>>(
        consumer: &Consumer<T, C, S>,
        tracked first: Self,
        tracked last: Self,
    ) -> (tracked combined: Self)
        requires
            first.matches_consumer(consumer),
            last.matches_consumer(consumer),
        ensures
            combined.matches_consumer(consumer),
            combined.position() == last.position(),
            combined.seen_at() == last.seen_at(),
            combined.release_before() == first.release_before(),
            combined.prior_position() == first.prior_position(),
    {
        Self { inner: last.inner, prior_bound: first.prior_bound }
    }

    pub(in crate::queues) proof fn same_handle_matches<T, C: Role, S: SlotStorage<T>>(
        &self,
        a: &Consumer<T, C, S>,
        b: &Consumer<T, C, S>,
    )
        requires
            self.matches_consumer(a),
            b.same_handle_as(a),
        ensures
            self.matches_consumer(b),
    {
        b.bind_same_handle(a);
    }
}

impl<T, S: SlotStorage<T>> MpDequeue<T, S> {
    /// A successful shared poll or drain crossed this position while
    /// holding the consumer claim.
    pub closed spec fn removed_by<C: Role>(&self, consumer: &Consumer<T, C, S>) -> bool {
        self.removal matches Some(p) && p.instance_id() == consumer.arc().claim_history()
            && p.element() == self.position()
    }

    /// Independent consumers cannot both remove the same occurrence.
    pub proof fn distinct_removals(
        tracked &mut self, tracked other: &Self,
        first: &Consumer<T, Multi, S>, second: &Consumer<T, Multi, S>,
    )
        requires
            first.same_handle_as(second),
            old(self).removed_by(first),
            other.removed_by(second),
        ensures
            *final(self) == *old(self),
            old(self).position() != other.position(),
    {
        first.bind_same_handle(second);
        self.removal.tracked_borrow_mut().unique(other.removal.tracked_borrow());
    }

    pub(in crate::queues) proof fn record_removal<C: Role>(
        tracked &mut self, consumer: &Consumer<T, C, S>, tracked position: Passed,
    )
        requires
            position.instance_id() == consumer.arc().claim_history(),
            position.element() == old(self).position(),
        ensures
            final(self).removed_by(consumer),
            final(self).position() == old(self).position(),
            final(self).item() == old(self).item(),
            final(self).published_view() == old(self).published_view(),
            final(self).matches_consumer(consumer) == old(self).matches_consumer(consumer),
    {
        self.removal = Some(position);
    }

    /// Logical FIFO slot position of the consumed item.
    pub closed spec fn position(&self) -> int {
        self.receipt.1@.0
    }

    /// The allocation generation of the removed publication.
    pub closed spec fn generation(&self) -> nat {
        self.receipt.1@.1
    }

    /// Value of the consumed item.
    pub closed spec fn item(&self) -> T {
        self.receipt.1@.3
    }

    /// Thread view at which this item was published.
    pub closed spec fn published_view(&self) -> ThreadView {
        self.receipt.1@.4
    }

    /// Whether this consumption receipt was issued by `consumer`'s live-MP protocol.
    pub closed spec fn matches_consumer<C: Role>(&self, consumer: &Consumer<T, C, S>) -> bool {
        &&& consumer.arc().mp_attached()
        &&& observations::pub_issued(self.receipt, consumer.arc().mp_live_shared().constant().pub_log)
        &&& 0 <= self.receipt.1@.0
    }

    pub(in crate::queues) proof fn from_pub_receipt<C: Role>(
        consumer: &Consumer<T, C, S>,
        tracked receipt: PubReceipt<T>,
    ) -> (tracked deq: Self)
        requires
            consumer.arc().mp_attached(),
            observations::pub_issued(receipt, consumer.arc().mp_live_shared().constant().pub_log),
            0 <= receipt.1@.0,
        ensures
            deq.matches_consumer(consumer),
            deq.position() == receipt.1@.0,
            deq.item() == receipt.1@.3,
            deq.published_view() == receipt.1@.4,
    {
        Self { receipt, _storage: PhantomData, removal: None }
    }

    pub(in crate::queues) proof fn same_handle_matches<C: Role>(
        &self,
        a: &Consumer<T, C, S>,
        b: &Consumer<T, C, S>,
    )
        requires
            self.matches_consumer(a),
            b.same_handle_as(a),
        ensures
            self.matches_consumer(b),
    {
        b.bind_same_handle(a);
    }

    /// Any valid dequeue receipt occupies a non-negative logical FIFO slot position.
    pub proof fn position_nonneg<C: Role>(&self, consumer: &Consumer<T, C, S>)
        requires
            self.matches_consumer(consumer),
        ensures
            0 <= self.position(),
    {}
}

pub(in crate::queues) proof fn wrap_mp_dequeue_map<T, C: Role, S: SlotStorage<T>>(
    consumer: &Consumer<T, C, S>,
    tracked raw: Map<int, PubReceipt<T>>,
    len: int,
    base_pos: int,
) -> (tracked wrapped: Map<int, MpDequeue<T, S>>)
    requires
        consumer.arc().mp_attached(),
        0 <= base_pos,
        0 <= len,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let r = #[trigger] raw[i];
            &&& observations::pub_issued(r, consumer.arc().mp_live_shared().constant().pub_log)
            &&& r.1@.0 == base_pos + i
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let d = #[trigger] wrapped[i];
            &&& d.matches_consumer(consumer)
            &&& d.position() == base_pos + i
            &&& d.item() == raw[i].1@.3
            &&& d.published_view() == raw[i].1@.4
        },
{
    wrap_mp_batch(consumer, raw, len, base_pos, None)
}

pub(in crate::queues) proof fn wrap_mp_batch<T, C: Role, S: SlotStorage<T>>(
    consumer: &Consumer<T, C, S>,
    tracked raw: Map<int, PubReceipt<T>>,
    len: int,
    base_pos: int,
    tracked passed: Option<Passes>,
) -> (tracked wrapped: Map<int, MpDequeue<T, S>>)
    requires
        passed matches Some(set) ==> {
            &&& set.instance_id() == consumer.arc().claim_history()
            &&& forall |p: int| base_pos <= p < base_pos + len ==> #[trigger] set.contains(p)
        },
        consumer.arc().mp_attached(),
        0 <= base_pos,
        0 <= len,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let r = #[trigger] raw[i];
            &&& observations::pub_issued(r, consumer.arc().mp_live_shared().constant().pub_log)
            &&& r.1@.0 == base_pos + i
        },
    ensures
        forall |i: int| #[trigger] wrapped.contains_key(i) <==> 0 <= i < len,
        forall |i: int| 0 <= i < len ==> {
            let d = #[trigger] wrapped[i];
            &&& d.matches_consumer(consumer)
            &&& d.position() == base_pos + i
            &&& d.item() == raw[i].1@.3
            &&& d.published_view() == raw[i].1@.4
            &&& (passed.is_some() ==> d.removed_by(consumer))
        },
    decreases len,
{
    if len == 0 {
        Map::tracked_empty()
    } else {
        let tracked mut rest = raw;
        let tracked last = rest.tracked_remove(len - 1);
        let tracked mut passed = passed;
        let tracked mut deq = MpDequeue::from_pub_receipt(consumer, last);
        if passed.is_some() {
            let tracked position = passed.tracked_borrow_mut().remove(base_pos + len - 1);
            deq.record_removal(consumer, position);
        }
        let tracked mut out = wrap_mp_batch(consumer, rest, len - 1, base_pos, passed);
        out.tracked_insert(len - 1, deq);
        out
    }
}

pub(in crate::queues) proof fn append_mp_dequeue_map<T, C: Role, S: SlotStorage<T>>(
    consumer: &Consumer<T, C, S>,
    tracked first: &mut Map<int, MpDequeue<T, S>>,
    first_len: int,
    tracked second: Map<int, MpDequeue<T, S>>,
    second_len: int,
    second_base: int,
)
    requires
        0 <= first_len,
        0 <= second_len,
        forall |i: int| #[trigger] old(first).contains_key(i) <==> 0 <= i < first_len,
        forall |i: int| 0 <= i < first_len ==> (#[trigger] old(first)[i]).matches_consumer(consumer),
        forall |i: int, j: int| 0 <= i < j < first_len ==>
            (#[trigger] old(first)[i]).position() < (#[trigger] old(first)[j]).position(),
        first_len > 0 && second_len > 0 ==> old(first)[first_len - 1].position() < second_base,
        forall |i: int| #[trigger] second.contains_key(i) <==> 0 <= i < second_len,
        forall |i: int| 0 <= i < second_len ==> {
            let d = #[trigger] second[i];
            &&& d.matches_consumer(consumer)
            &&& d.position() == second_base + i
        },
    ensures
        forall |i: int| #[trigger] final(first).contains_key(i) <==> 0 <= i < first_len + second_len,
        forall |i: int| 0 <= i < first_len ==> final(first)[i] == old(first)[i],
        forall |i: int| 0 <= i < second_len ==> final(first)[first_len + i] == second[i],
        forall |i: int| 0 <= i < first_len + second_len ==> (#[trigger] final(first)[i]).matches_consumer(consumer),
        forall |i: int, j: int| 0 <= i < j < first_len + second_len ==>
            (#[trigger] final(first)[i]).position() < (#[trigger] final(first)[j]).position(),
    decreases second_len,
{
    if second_len > 0 {
        let ghost orig_first = *first;
        let tracked mut rest = second;
        let tracked last = rest.tracked_remove(second_len - 1);
        append_mp_dequeue_map(consumer, first, first_len, rest, second_len - 1, second_base);
        let ghost before_ins = *first;
        first.tracked_insert(first_len + second_len - 1, last);
        assert forall |i: int| 0 <= i < second_len implies final(first)[first_len + i] == second[i] by {
            if i < second_len - 1 {
                assert(before_ins[first_len + i] == rest[i]);
            }
        };
        assert forall |i: int, j: int| 0 <= i < j < first_len + second_len implies
            (#[trigger] final(first)[i]).position() < (#[trigger] final(first)[j]).position() by {
            if j == first_len + second_len - 1 {
                assert(final(first)[j] == last);
                if i < first_len {
                    if i < first_len - 1 {
                        assert(orig_first[i].position() < orig_first[first_len - 1].position());
                    }
                    assert(orig_first[first_len - 1].position() < second_base);
                } else {
                    let k = i - first_len;
                    assert(before_ins[first_len + k] == rest[k]);
                    assert(final(first)[i].position() == second_base + k);
                }
            } else {
                assert(before_ins[i].position() < before_ins[j].position());
            }
        };
    }
}

pub(in crate::queues) proof fn head_bound_order_in_core<T, S: SlotStorage<T>>(
    tracked core: &crate::queues::core::Core<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked earlier: &HeadRead,
    tracked later_bound: &StartBound,
)
    requires
        core.mp_attached(),
        observations::issued(*earlier, core.mp_live_shared().constant().head_reads),
        observations::start_bound_issued(*later_bound, core.mp_live_shared().constant().head_bounds),
        later_bound.1@.0.contains(earlier.1@.0.observation().seen),
    ensures
        earlier.1@.1 <= later_bound.1@.2,
    opens_invariants [mp_live_namespace()]
{
    let tracked proto = core.borrow_mp_protocol();
    live_head_bound_order(proto.shared.borrow(), credit, earlier, later_bound);
}

impl<T, S: SlotStorage<T>> MpConsumerHead<T, S> {
    /// The shared cycle floor while the consumer head is ready. A retired
    /// ceiling is marked by a negative value and cannot bound a position.
    pub closed spec fn cycle_floor(&self) -> int {
        self.floor@
    }
}

impl<T, S: SlotStorage<T>> MpOfferReceipt<T, S> {
    /// The logical tail and head counter samples on refusal, in counter units.
    pub closed spec fn full_observation(&self) -> Option<(int, int)> {
        match self.refusal {
            Some(full) => Some((full.tail.1@.1, full.head.1@.1)),
            None => None,
        }
    }

    pub closed spec fn visible_to<C: Role>(&self, consumer: &Consumer<T, C, S>, view: ThreadView) -> bool {
        &&& consumer.arc().mp_attached()
        &&& self.pub_receipt matches Some(pr)
        &&& observations::pub_issued(pr, consumer.arc().mp_live_shared().constant().pub_log)
        &&& pr.1@.0 == self.position
        &&& self.item == Some(pr.1@.3)
        &&& view.contains(pr.1@.4)
    }

    /// A later thread view still covers a release acquired earlier.
    pub proof fn visible_later<C: Role>(
        &self, consumer: &Consumer<T, C, S>, before: ThreadView, after: ThreadView,
    )
        requires self.visible_to(consumer, before), after.contains(before),
        ensures self.visible_to(consumer, after),
    {
        ThreadView::contains_trans(after, before, self.pub_receipt.unwrap().1@.4);
    }

    pub(in crate::queues) proof fn expose_projection<C: Role>(
        &self, consumer: &Consumer<T, C, S>, view: ThreadView,
    )
        requires
            consumer.arc().mp_attached(),
            self.pub_receipt matches Some(pr) && {
                &&& observations::pub_issued(pr, consumer.arc().mp_live_shared().constant().pub_log)
                &&& pr.1@.0 == self.position
                &&& self.item == Some(pr.1@.3)
                &&& self.end_view == pr.1@.4
                &&& self.start_view == self.end_view
                &&& view.contains(pr.1@.4)
            },
        ensures
            self.visible_to(consumer, view),
            self.slot_position() == self.position,
            self.item() == self.item,
            self.completed_at() == self.end_view,
            self.started_at() == self.start_view,
    {}

    pub(in crate::queues) proof fn expose_visible<C: Role>(&self, consumer: &Consumer<T, C, S>, view: ThreadView)
        requires self.visible_to(consumer, view),
        ensures
            consumer.arc().mp_attached(),
            self.pub_receipt matches Some(pr) && {
                &&& observations::pub_issued(pr, consumer.arc().mp_live_shared().constant().pub_log)
                &&& pr.1@.0 == self.slot_position()
                &&& self.item() == Some(pr.1@.3)
                &&& self.generation() == pr.1@.1
                &&& view.contains(pr.1@.4)
            },
    {}

    /// Whether this receipt carries a publication.
    pub closed spec fn accepted(&self) -> bool {
        self.item.is_some()
    }

    /// The allocation generation recorded by the publication.
    pub closed spec fn generation(&self) -> nat
        recommends self.accepted(),
    {
        self.pub_receipt.unwrap().1@.1
    }

    /// Logical slot position of the publication.
    pub closed spec fn slot_position(&self) -> int {
        self.position
    }

    /// The accepted item, if any.
    pub closed spec fn item(&self) -> Option<T> {
        self.item
    }

    /// Start of the originating operation, or the acquired release for a read.
    pub closed spec fn started_at(&self) -> ThreadView {
        self.start_view
    }

    /// Caller thread view at the completion of the `offer` call.
    pub closed spec fn completed_at(&self) -> ThreadView {
        self.end_view
    }
}

impl<T, S: SlotStorage<T>> MpFillReceipt<T, S> {
    /// The logical tail and head counter samples on refusal, in counter units.
    pub closed spec fn full_observation(&self) -> Option<(int, int)> {
        match self.refusal {
            Some(full) => Some((full.tail.1@.1, full.head.1@.1)),
            None => None,
        }
    }

    /// Number of items published by the `fill` call.
    pub closed spec fn count(&self) -> nat {
        self.count
    }

    /// Allocation generation of this input's published slot.
    pub closed spec fn generation_at(&self, idx: int) -> nat
        recommends self.has_index(idx),
    {
        self.pub_receipts[idx].1@.1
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

    /// Release view for an index authenticated by `published_fill_at`.
    pub closed spec fn publication_at(&self, idx: int) -> ThreadView {
        self.pub_receipts[idx].1@.4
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
        tracked start: GrowingStart<T, S>,
    ) -> (tracked out: (
        MpLiveSession<T, S>,
        MpCycleBudget,
        MpCycleObserver,
        MpConsumerHead<T, S>,
        ViewSeen,
    ))
        requires
            self.starts_growing(max_pooled, start),
        ensures
            out.0.matches_queue(self),
            !out.0.is_bounded(),
            out.0.namespace() == MP_LIVE_NAMESPACE,
            out.0.window() == 2 * (self.configured_ring_slots() as int - 1),
            out.0.chunk_slots() == self.configured_ring_slots(),
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - out.0.window()) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.cycle_floor() == 0,
    {
        self.bind_growing(max_pooled, start);
        let ghost core = *self.arc();
        let tracked MpStartBundle {
            shared,
            ring,
            budget,
            observer,
            floor,
            seen,
        } = start.mp_bundle.tracked_unwrap();
        let tracked session = MpLiveSession {
            shared,
            ring,
            head_chunk_id: core.head_chunk_id(),
        };
        (
            session,
            MpCycleBudget { inner: budget.0, permits: budget.1 },
            MpCycleObserver { inner: observer },
            MpConsumerHead { floor, _phantom: PhantomData },
            seen,
        )
    }

    /// Activates the live multi-producer session for a freshly constructed bounded queue.
    pub proof fn start_live_mp_bounded(
        &self,
        capacity: u64,
        tracked start: BoundedHandleStart<T, S>,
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
        ensures
            out.0.matches_queue(self),
            out.0.is_bounded(),
            out.0.uses_fixed_storage(),
            out.0.namespace() == MP_LIVE_NAMESPACE,
            out.0.window() == 2 * capacity as int,
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - 2 * capacity as int) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.cycle_floor() == 0,
    {
        self.bound_free_start_at_core(capacity, &start);
        let ghost core = *self.arc();
        let tracked MpStartBundle {
            shared,
            ring,
            budget,
            observer,
            floor,
            seen,
        } = start.mp_bundle.tracked_unwrap();
        let tracked session = MpLiveSession {
            shared,
            ring,
            head_chunk_id: core.head_chunk_id(),
        };
        (
            session,
            MpCycleBudget { inner: budget.0, permits: budget.1 },
            MpCycleObserver { inner: observer },
            MpConsumerHead { floor, _phantom: PhantomData },
            seen,
        )
    }

    /// Activates the live multi-producer session for a bounded queue created with handles.
    pub proof fn start_live_mp_bounded_with_handles(
        &self,
        capacity: u64,
        tracked start: BoundedHandleStart<T, S>,
        consumer: &Consumer<T, C, S>,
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
        ensures
            out.0.matches_queue(self),
            out.0.is_bounded(),
            out.0.uses_fixed_storage(),
            out.0.namespace() == MP_LIVE_NAMESPACE,
            out.0.window() == 2 * capacity as int,
            out.0.owns_budget(&out.1),
            out.1.remaining() == (MP_TICKET_PERIOD - 1 - 2 * capacity as int) as nat,
            out.0.observer_ready(&out.2, out.4@),
            out.2.is_initial(),
            out.2.is_sole(),
            out.2.floor() == 0,
            out.0.consumer_head_ready(&out.3, out.4@),
            out.3.cycle_floor() == 0,
    {
        self.open_bounded_with_handles(capacity, &start, consumer);
        let ghost core = *self.arc();
        let tracked MpStartBundle {
            shared,
            ring,
            budget,
            observer,
            floor,
            seen,
        } = start.mp_bundle.tracked_unwrap();
        let tracked session = MpLiveSession {
            shared,
            ring,
            head_chunk_id: core.head_chunk_id(),
        };
        (
            session,
            MpCycleBudget { inner: budget.0, permits: budget.1 },
            MpCycleObserver { inner: observer },
            MpConsumerHead { floor, _phantom: PhantomData },
            seen,
        )
    }
}

} // verus!
