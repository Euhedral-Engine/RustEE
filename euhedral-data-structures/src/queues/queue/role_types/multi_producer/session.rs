// verus: proven
//! Live multi-producer session types and constructor-rooted activation proofs.

use super::super::{Consumer, Multi, Producer, Queue, Role, SlotStorage};
use crate::collections::vec_support::allocated_capacity;
use crate::queues::chunk::Chunk;
use crate::queues::chunk::returned::Published;
use crate::queues::core::assembly::activation::{BoundedHandleStart, GrowingStart};
use crate::queues::core::assembly::mp_reserve::{published_item, published_on_tail, published_pos};
use crate::queues::queue_utils::{MAX_SIZE, RESIZING};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id, budget_split,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerHeadTok, CycleObserver, LiveLease, LiveShared, enter_observer_from_zero,
    start_live_bounded, start_live_growing,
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
}

/// Renewable per-observation cycle budget for multi-producer claims and resizes.
pub tracked struct MpCycleBudget {
    pub(in crate::queues) tracked inner: CycleBudgetTok,
}

/// Registered per-producer observation floor token.
pub tracked struct MpCycleObserver {
    pub(in crate::queues) tracked inner: CycleObserver,
}

/// Sole-consumer head progress token synchronized with an `MpLiveSession`.
pub tracked struct MpConsumerHead {
    pub(in crate::queues) tracked inner: ConsumerHeadTok,
}

/// Verification receipt for one `Producer<T, Multi, S>::offer` call.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpOfferReceipt<T, S: SlotStorage<T>> {
    pub(in crate::queues) ghost tail_word: CellId,
    pub(in crate::queues) ghost position: int,
    pub(in crate::queues) ghost item: Option<T>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
}

/// Verification receipts for one `Producer<T, Multi, S>::fill` call.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpFillReceipt<T, S: SlotStorage<T>> {
    pub(in crate::queues) ghost tail_word: CellId,
    pub(in crate::queues) ghost entries: Map<int, (int, T)>,
    pub(in crate::queues) ghost _storage: PhantomData<S>,
}

impl<T, S: SlotStorage<T>> MpLiveSession<T, S> {
    /// Whether this live session belongs to `producer`'s underlying queue.
    pub closed spec fn matches_producer(&self, producer: &Producer<T, Multi, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(r),
            None => None,
        };
        &&& (*producer.arc()).live_mp_ready(&self.shared, ring)
        &&& self.shared.constant().observer.is_none()
    }

    /// Whether this live session belongs to `queue`'s underlying core.
    pub closed spec fn matches_queue<C: Role>(&self, queue: &Queue<T, Multi, C, S>) -> bool {
        let ring = match &self.ring {
            Some(r) => Some(r),
            None => None,
        };
        &&& (*queue.arc()).live_mp_ready(&self.shared, ring)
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

    /// Whether an offer receipt published `item` on this session's queue.
    pub closed spec fn published_offer(&self, receipt: &MpOfferReceipt<T, S>, item: T) -> bool {
        &&& receipt.tail_word == self.shared.constant().words.tail()
        &&& receipt.item == Some(item)
    }

    /// Whether a fill receipt published `item` at input index `idx` on this session's queue.
    pub closed spec fn published_fill_at(
        &self,
        receipt: &MpFillReceipt<T, S>,
        idx: int,
        item: T,
    ) -> bool {
        &&& receipt.tail_word == self.shared.constant().words.tail()
        &&& receipt.entries.contains_key(idx)
        &&& receipt.entries[idx].1 == item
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

    /// Registers a peer producer observer at the initial floor `0`.
    pub proof fn enter_peer_observer(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked witness_obs: &MpCycleObserver,
        view: ThreadView,
    ) -> (tracked peer: MpCycleObserver)
        requires
            self.observer_ready(witness_obs, view),
            witness_obs.is_initial(),
        ensures
            self.observer_ready(&peer, view),
            peer.is_initial(),
            peer.floor() == 0,
        opens_invariants [self.namespace()]
    {
        let tracked inner = enter_observer_from_zero(&self.shared, credit, &witness_obs.inner, view);
        MpCycleObserver { inner }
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

    pub(super) proof fn close_offer_call(
        &self,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        view: ThreadView,
        tracked event: Option<Published<S, Chunk<T, S>>>,
        result: Result<(), T>,
        item: T,
    ) -> (tracked receipt: MpOfferReceipt<T, S>)
        requires
            self.shared.constant().observer_ready(observer.inner, view),
            budget_id(budget.inner) == self.shared.constant().cycle.id(),
            event.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let sent = event.unwrap();
                &&& published_on_tail(sent, self.shared.constant().words.tail())
                &&& published_item(sent, item)
            },
        ensures
            self.observer_ready(observer, view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            receipt.accepted() == result.is_ok(),
            result.is_ok() ==> self.published_offer(&receipt, item),
    {
        let ghost position = if event.is_some() {
            published_pos(event.unwrap())
        } else {
            0int
        };
        let ghost accepted_item = if result.is_ok() { Some(item) } else { None };
        MpOfferReceipt {
            tail_word: self.shared.constant().words.tail(),
            position,
            item: accepted_item,
            _storage: PhantomData,
        }
    }

    pub(super) proof fn close_fill_call(
        &self,
        observer: &MpCycleObserver,
        budget: &MpCycleBudget,
        view: ThreadView,
        tracked events: Map<int, Published<S, Chunk<T, S>>>,
        old_items: Vec<T>,
        final_items: Vec<T>,
        moved: usize,
    ) -> (tracked receipt: MpFillReceipt<T, S>)
        requires
            self.shared.constant().observer_ready(observer.inner, view),
            budget_id(budget.inner) == self.shared.constant().cycle.id(),
            allocated_capacity(final_items) == allocated_capacity(old_items),
            forall |i: int| #[trigger] events.contains_key(i) <==> 0 <= i < moved,
            forall |i: int| #[trigger] events.contains_key(i) ==> {
                &&& published_on_tail(events[i], self.shared.constant().words.tail())
                &&& published_item(events[i], old_items@[i])
            },
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] published_pos(events[i]) < #[trigger] published_pos(events[j]),
        ensures
            self.observer_ready(observer, view),
            self.owns_budget(budget),
            budget.remaining() == budget_count(budget.inner),
            MpFillReceipt::<T, S>::preserves_capacity(old_items, final_items),
            forall |i: int| #[trigger] receipt.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] self.published_fill_at(&receipt, i, old_items@[i]),
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] receipt.slot_position(i) < #[trigger] receipt.slot_position(j),
    {
        let ghost entries = Map::new(
            events.dom(),
            |i: int| (published_pos(events[i]), old_items@[i]),
        );
        let tracked receipt = MpFillReceipt {
            tail_word: self.shared.constant().words.tail(),
            entries,
            _storage: PhantomData,
        };
        assert forall |i: int| 0 <= i < moved implies
            #[trigger] self.published_fill_at(&receipt, i, old_items@[i]) by {
            assert(events.contains_key(i));
            assert(entries.contains_key(i));
        };
        assert forall |i: int, j: int| 0 <= i < j < moved implies
            #[trigger] receipt.slot_position(i) < #[trigger] receipt.slot_position(j) by {
            assert(events.contains_key(i) && events.contains_key(j));
            assert(entries.contains_key(i) && entries.contains_key(j));
        };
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
}

impl MpCycleObserver {
    /// Logical floor position witnessed by this observer.
    pub closed spec fn floor(&self) -> int {
        self.inner.token.element()
    }

    /// Whether this observer starts at the initial unanchored floor `0`.
    pub closed spec fn is_initial(&self) -> bool {
        self.inner.token.element() == 0 && self.inner.anchor.is_none()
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
}

impl<T, S: SlotStorage<T>> MpFillReceipt<T, S> {
    /// Logical slot position published for input index `idx`.
    pub closed spec fn slot_position(&self, idx: int) -> int {
        self.entries[idx].0
    }

    /// Whether index `idx` was published.
    pub closed spec fn has_index(&self, idx: int) -> bool {
        self.entries.contains_key(idx)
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
        MpConsumerHead,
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
            out.2.floor() == 0,
    {
        self.bind_growing(max_pooled, start);
        rounded_slots_is_power_of_two(requested_slots);
        let ghost core = *self.arc();
        let tracked GrowingStart {
            slots: first_slots,
            owner,
            words: initial_words,
            entry: _,
            recycler,
        } = start;
        let tracked (binding, slots_init) = first_slots;
        let tracked (ring, take, _give, rec_seen) = recycler;
        let ghost slots_len = core.ring_layout().slots() as nat;
        core.first_slot_custody((binding, slots_init));
        let tracked (
            (tail, epoch, Ghost(words), progress, epochs),
            (lease, _front, chunk_word, successor, Ghost(successor_stamp)),
            ledger,
            head,
            _entry,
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
        let tracked (life, consumer, _reader, Ghost(key)) =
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
        ThreadView::contains_trans(seen@, pre_life, take@.view);
        tail.get_timestamp_monotonic(seen@, pre_rec);
        epoch.get_timestamp_monotonic(seen@, pre_rec);
        head.word().get_timestamp_monotonic(seen@, pre_rec);
        chunk_word.get_timestamp_monotonic(seen@, pre_rec);
        successor.get_timestamp_monotonic(seen@, pre_rec);
        let ghost generation = ledger.generation_at(progress.tip());
        let tracked (shared, budget, obs, consumer_tok, _witness) = start_live_growing(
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
            consumer.id(),
            life,
            seen,
        );
        let tracked session = MpLiveSession { shared, ring: Some(ring) };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: consumer_tok },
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
        MpConsumerHead,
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
            out.2.floor() == 0,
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
            _entry,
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
        let tracked (life, consumer, _reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(),
                slots_init,
                (None, Ghost(original)),
                0,
                &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac_join, pre_life);
        ThreadView::contains_trans(seen@, pre_life, ledger.base());
        tail.get_timestamp_monotonic(seen@, pre_life);
        epoch.get_timestamp_monotonic(seen@, pre_life);
        head.word().get_timestamp_monotonic(seen@, pre_life);
        core.bounded_tail_word().get_timestamp_monotonic(seen@, pre_life);
        let ghost generation = core.bounded_tail_stamp();
        let tracked (shared, budget, obs, consumer_tok, _witness) = start_live_bounded(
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
            consumer.id(),
            life,
            seen,
        );
        let tracked session = MpLiveSession { shared, ring: None };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: consumer_tok },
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
        MpConsumerHead,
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
            out.2.floor() == 0,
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
            _entry,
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
        let tracked (life, consumer_share, _reader, Ghost(key)) =
            S::begin_vacant_life::<LiveLease<T, S>>(
                original.chunk_value().slot_values(),
                slots_init,
                (None, Ghost(original)),
                0,
                &mut seen,
            );
        ThreadView::contains_trans(seen@, post_vac_join, pre_life);
        ThreadView::contains_trans(seen@, pre_life, ledger.base());
        tail.get_timestamp_monotonic(seen@, pre_life);
        epoch.get_timestamp_monotonic(seen@, pre_life);
        head.word().get_timestamp_monotonic(seen@, pre_life);
        core.bounded_tail_word().get_timestamp_monotonic(seen@, pre_life);
        let ghost generation = core.bounded_tail_stamp();
        let tracked (shared, budget, obs, consumer_tok, _witness) = start_live_bounded(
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
        let tracked session = MpLiveSession { shared, ring: None };
        (
            session,
            MpCycleBudget { inner: budget },
            MpCycleObserver { inner: obs },
            MpConsumerHead { inner: consumer_tok },
            seen,
        )
    }
}

} // verus!
