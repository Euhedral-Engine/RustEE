// verus: proven
//! Shared objective invariant and startup activation for stationary bounded multi-producer queues.

use super::logs::{
    CounterEntry, CounterLog, CounterSnap, WindowLog, WindowSnap, counter_log_empty,
    counter_log_valid, identities_only_facts, window_log_empty, window_log_valid,
};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::bounded_mp_slot::{BoundedMpSlotSpec, LinkWord};
use crate::queues::chunk::empty_slots::sealed::Sealed;
use crate::queues::consumer_reader::ReaderProgress;
use crate::queues::core::assembly::activation::{BoundedStart, UnpackedInitialSlots};
use crate::queues::core::assembly::{Core, FirstChunkBinding};
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::counter_limits::{
    LiveEpochObs, LiveHeadObs, LiveTailObs, tail_step_bounded,
};
use crate::queues::sp_access::verus::multi_producer::{
    coherent, coherent_initial, head_covered, head_covered_initial, seen_by,
};
use crate::queues::sp_access::verus::{
    HeadParts, HeadRight, MpEpochHistory, MpTailHistory, TicketEvidence,
};
use crate::queues::verus::bounded_reuse_view::{SlotRetirement, head_carries};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_physical::life::{
    Hold, Life, LifeKey, PosState, Reader, seen_at,
};
use crate::queues::verus::growing_physical::parts::LifeParts;
use crate::queues::verus::growing_physical::tickets::{TicketInstance, empty_tickets};
use crate::queues::verus::ownership::{
    Occurrence, QueueEvent, QueueFresh, QueueHistory, Reservation, Slot, Window,
    new_fresh_credential, new_ledger, queue_credential, queue_ledger,
};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewAt, ViewSeen, group_thread_view_axioms,
};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type MpLife<T, S> = Life<
    <S as BoundedMpSlotSpec<T>>::PublishedParts,
    ViewAt<<S as Sealed>::LinkCell>,
    <S as LinkWord>::MarkerWord,
>;

pub(in crate::queues) type MpLifeKey<T, S> = LifeKey<
    <S as BoundedMpSlotSpec<T>>::PublishedParts,
    ViewAt<<S as Sealed>::LinkCell>,
    <S as LinkWord>::MarkerWord,
>;

pub(in crate::queues) type MpLifeParts<T, S> = LifeParts<
    <S as BoundedMpSlotSpec<T>>::PublishedParts,
    ViewAt<<S as Sealed>::LinkCell>,
    <S as LinkWord>::MarkerWord,
>;

pub(in crate::queues) type MpLifeReader<T, S> = GhostVar<Reader<
    <S as BoundedMpSlotSpec<T>>::PublishedParts,
    ViewAt<<S as Sealed>::LinkCell>,
>>;

pub(in crate::queues) type LedgerState<T> = (
    (queue_ledger::window, queue_ledger::right_specs),
    (((Option<queue_credential::activated>, queue_credential::current), (Ghost<QueueHistory<T>>,
        Map<nat, (queue_ledger::commitments, (GhostVarAuth<Occurrence<T>>, Option<GhostVarAuth<Occurrence<T>>>))>)),
        (WindowLog<T>, Ghost<Map<int, Occurrence<T>>>)),
);

pub(in crate::queues) type CounterWords = (
    (AtomicPointsTo<i64>, Ghost<MpTailHistory>),
    ((AtomicPointsTo<i64>, Ghost<MpEpochHistory>), HeadParts),
);

pub(in crate::queues) type CounterLogs = (CounterLog, (CounterLog, CounterLog));

pub(in crate::queues) type CounterMeta = (
    Ghost<Map<nat, Option<nat>>>,
    (Ghost<Map<int, nat>>, Ghost<nat>),
);

pub(in crate::queues) type LifeState<T, S> = (
    MpLifeParts<T, S>,
    (MpLifeReader<T, S>, GhostVarAuth<ReaderProgress>),
);

pub(in crate::queues) type BoundedMpState<T, S> = (
    LedgerState<T>,
    ((CounterWords, (CounterLogs, CounterMeta)), LifeState<T, S>),
);

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct BoundedMpKey<T, S: SlotStorage<T>> {
    pub queue_id: Loc,
    pub capacity: usize,
    pub slots: Seq<S>,
    pub binding: FirstChunkBinding<T, S>,
    pub tail_loc: CellId,
    pub epoch_loc: CellId,
    pub head_loc: CellId,
    pub base_view: ThreadView,
    pub allocation_view: ThreadView,
    pub ledger: queue_ledger::Instance,
    pub credential_instance: InstanceId,
    pub credential_id: Loc,
    pub life_key: MpLifeKey<T, S>,
    pub life_instance: TicketInstance,
    pub win_log: TicketInstance,
    pub tail_log: TicketInstance,
    pub epoch_log: TicketInstance,
    pub head_log: TicketInstance,
    pub consumer_id: Loc,
}

impl<T, S: SlotStorage<T>> BoundedMpKey<T, S> {
    pub(in crate::queues) open spec fn window_width(self) -> int {
        2 * self.capacity as int
    }

    pub(in crate::queues) open spec fn key_valid(self) -> bool {
        &&& 0 < self.capacity < self.slots.len()
        &&& self.slots.len() <= usize::MAX
        &&& self.window_width() <= i64::MAX
        &&& self.window_width() < TICKET_PERIOD
        &&& self.binding.slot_values() == self.slots
        &&& self.binding.pointer().addr() != 0
        &&& self.ledger.queue() == self.queue_id
        &&& self.ledger.capacity() == self.capacity
        &&& self.credential_id == self.credential_instance
        &&& self.base_view.contains(self.allocation_view)
        &&& self.base_view.contains(self.life_key.initial)
        &&& self.life_key.cells == Seq::new(self.slots.len(), |i: int| self.slots[i].link_location())
        &&& self.life_key.first == 0
        &&& self.life_key.registry == self.life_instance.id()
        &&& self.life_instance.first() == 0
        &&& self.life_key.empty == S::link_vacancy()
        &&& self.life_key.full == (|word: S::MarkerWord| S::is_payload_word(word))
        &&& self.life_key.link == S::canonical_link()
        &&& self.life_key.vacant == (|i: usize, cell: ViewAt<S::LinkCell>, seen: ThreadView|
            i < self.slots.len() && S::link_cell_vacant(self.slots, i, cell.value())
            && seen.contains(cell.thread_view()))
        &&& self.life_key.records == (|i: usize, parts: S::PublishedParts,
            point: AtomicPointsTo<S::MarkerWord>, msg: FrontMessage<S::MarkerWord>|
            S::packed_records(self.slots, i, parts, point, msg))
        &&& self.life_key.link_records == (|_i: usize, _parts: S::PublishedParts,
            _point: AtomicPointsTo<S::MarkerWord>, _msg: FrontMessage<S::MarkerWord>| false)
    }
}

pub(in crate::queues) open spec fn full_window<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>, life: MpLife<T, S>, items: Map<int, Occurrence<T>>,
) -> Window<T> {
    Window {
        queue: key.queue_id,
        capacity: key.capacity,
        head: life.consumed as nat,
        slots: Seq::new((life.end - life.consumed) as nat, |i: int| Slot {
            item: items[life.consumed + i],
            published: !(life.state(life.consumed + i) is Claimed),
        }),
    }
}

#[verifier::opaque]
pub(in crate::queues) open spec fn ledger_inv<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>, ledger_state: LedgerState<T>, life: MpLife<T, S>,
) -> bool {
    let ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))) = ledger_state;
    let cur = full_window(key, life, items);
    &&& history.matches(cur)
    &&& forall|position: nat| #[trigger] recorded.dom().contains(position) <==> (
        position < history.slots.len() && history.slots[position as int].published)
    &&& forall|position: nat| #[trigger] recorded.dom().contains(position) ==> {
        let (ticket, (archive, live)) = recorded[position];
        &&& ticket.instance_id() == key.ledger.id() && ticket.key() == position
        &&& ticket.value().1 == archive.id() && archive@ == history.slots[position as int].item
        &&& live.is_some() == (position >= history.head)
        &&& live matches Some(auth) ==> ticket.value().0 == auth.id() && auth@ == archive@
    }
    &&& ledger_window.instance_id() == key.ledger.id()
    &&& right_specs.instance_id() == key.ledger.id()
    &&& current.instance_id() == key.credential_instance
    &&& current.value() matches Some(state) ==> {
        &&& state.tail == life.end
        &&& forall|p: int| life.consumed <= p < life.end - (state.pending as int) ==> {
            &&& !(#[trigger] life.state(p) is Claimed)
            &&& seen_at(life.points[key.life_key.index(p)], state.seen, life.stamp(p))
        }
    }
    &&& activated matches Some(tok) ==> tok.instance_id() == key.credential_instance
    &&& activated.is_none() ==> life.consumed == 0 && life.end == 0
    &&& life.end - life.consumed <= key.capacity
    &&& forall|p: int|
        #![trigger items.contains_key(p)]
        #![trigger items[p]]
        life.consumed <= p < life.end ==> {
        &&& items.contains_key(p)
        &&& (life.state(p) is Published ==> items[p].value == S::packed_item(life.records[p]))
        &&& (life.state(p) is Loaned ==> items[p].value == S::packed_item(life.reader@.lent.unwrap()))
    }
    &&& cur.valid()
    &&& ledger_window.value() == cur.identities_only()
    &&& window_log_valid(win_log, key.win_log, cur)
}

#[verifier::opaque]
pub(in crate::queues) open spec fn counter_words_inv<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>,
    words: CounterWords,
    meta: CounterMeta,
    life: MpLife<T, S>,
    reader_prog: ReaderProgress,
) -> bool {
    let ((tail, Ghost(tails)), ((epoch, Ghost(epochs)), head_parts)) = words;
    let head = HeadRight::from_parts(head_parts);
    let (Ghost(epoch_source), (Ghost(grant_tail), Ghost(tail_cover))) = meta;
    &&& tail.loc() == key.tail_loc
    &&& epoch.loc() == key.epoch_loc
    &&& head.word().loc() == key.head_loc
    &&& tails.valid(tail)
    &&& tail_step_bounded(tails)
    &&& epochs.valid(epoch)
    &&& head.valid()
    &&& coherent(tails, tail, epochs, epoch, key.window_width())
    &&& head_covered(tails, tail, head)
    &&& forall|s: nat| #[trigger] tails.positions().contains_key(s) ==> {
        &&& tail.hist().value(s) & RESIZING == 0
        &&& tail.hist().thread_view(s).contains(key.base_view)
        &&& 0 <= tails.positions()[s]
        &&& tails.positions()[s] % 2 == 0
    }
    &&& forall|e: nat| #[trigger] epochs.positions().contains_key(e) ==> {
        &&& epoch.hist().thread_view(e).contains(key.base_view)
        &&& epoch_source.contains_key(e)
        &&& match epoch_source[e] {
            None => epochs.positions()[e] == key.window_width(),
            Some(h) => {
                &&& head.positions().contains_key(h)
                &&& epochs.positions()[e] == head.positions()[h] + key.window_width()
                &&& epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
            }
        }
    }
    &&& forall|h: nat| #[trigger] head.positions().contains_key(h) ==> {
        &&& 0 <= head.positions()[h]
        &&& head.word().hist().thread_view(h).contains(key.base_view)
    }
    &&& tails.positions()[tails.tip()] == 2 * life.end
    &&& head.positions()[head.tip()] == 2 * reader_prog.published
    &&& sees_latest(head.word(), reader_prog.seen, head.tip())
    &&& tails.positions().contains_key(tail_cover)
    &&& tail.hist().value(tail_cover) & RESIZING == 0
    &&& 2 * life.consumed <= tails.positions()[tail_cover]
    &&& life.floor.contains(tail.hist().thread_view(tail_cover))
    &&& forall|p: int|
        #![trigger grant_tail.contains_key(p)]
        #![trigger grant_tail[p]]
        0 <= p < life.end ==> {
        &&& grant_tail.contains_key(p)
        &&& tails.positions().contains_key(grant_tail[p])
        &&& tails.positions()[grant_tail[p]] == 2 * (p + 1)
        &&& tail.hist().value(grant_tail[p]) & RESIZING == 0
        &&& life.marks[p]@.granted.contains(tail.hist().thread_view(grant_tail[p]))
    }
    &&& forall|i: usize| i < key.slots.len() && life.vacated.contains_key(i) && life.vacated[i].ticket >= 0 ==>
        head_carries(head, SlotRetirement {
            loc: key.life_key.cells[i as int],
            ticket: (#[trigger] life.vacated[i]).ticket,
            clear: life.empties[i],
            seen: life.vacated[i].seen,
        })
}

pub(in crate::queues) open spec fn counter_logs_inv<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>,
    words: CounterWords,
    logs: CounterLogs,
    meta: CounterMeta,
) -> bool {
    let ((tail, Ghost(tails)), ((epoch, Ghost(epochs)), head_parts)) = words;
    let head = HeadRight::from_parts(head_parts);
    let (tail_log, (epoch_log, head_log)) = logs;
    let (Ghost(epoch_source), _) = meta;
    &&& counter_log_valid(tail_log, key.tail_log, tail, tails.positions(), None)
    &&& counter_log_valid(epoch_log, key.epoch_log, epoch, epochs.positions(), Some(epoch_source))
    &&& counter_log_valid(head_log, key.head_log, head.word(), head.positions(), None)
}

#[verifier::opaque]
pub(in crate::queues) open spec fn life_inv<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>, life_state: LifeState<T, S>,
) -> bool {
    let (life_parts, (life_reader, consumer_auth)) = life_state;
    let life = Life::from_parts(life_parts);
    let rp = consumer_auth@;
    &&& life.valid()
    &&& life.loaned_word.is_none()
    &&& life.key == key.life_key
    &&& life.instance == key.life_instance
    &&& life.frozen.is_none()
    &&& life_reader.id() == key.life_key.reader
    &&& life_reader@ == life.reader@
    &&& !(life.hold() is Taken)
    &&& consumer_auth.id() == key.consumer_id
    &&& !rp.parked
    &&& !rp.claimed()
    &&& !rp.taken
    &&& rp.ticket == life.consumed
    &&& 0 <= rp.published <= rp.ticket
    &&& rp.seen.contains(life.floor)
    &&& life.floor.contains(key.base_view)
    &&& (rp.loan_floor.is_some() <==> life.hold() is Loaned)
    &&& (rp.loan_floor matches Some((stamp, fl)) ==> (fl == life.floor
        && (life.message(life.consumed) matches Some(msg) && stamp == msg.stamp)))
    &&& forall|p: int| #[trigger] life.records.contains_key(p) ==> {
        &&& life.message(p) matches Some(msg)
        &&& (msg.message.contains(S::parts_thread_view(life.records[p]))
            || (p == life.consumed && life.floor.contains(S::parts_thread_view(life.records[p]))))
    }
}

pub(in crate::queues) open spec fn state_inv<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>, state: BoundedMpState<T, S>,
) -> bool {
    let (ledger_state, ((words, (logs, meta)), life_state)) = state;
    let life = Life::from_parts(life_state.0);
    let rp = life_state.1.1@;
    &&& key.key_valid()
    &&& life_inv(key, life_state)
    &&& ledger_inv(key, ledger_state, life)
    &&& counter_words_inv(key, words, meta, life, rp)
    &&& counter_logs_inv(key, words, logs, meta)
}

pub(in crate::queues) proof fn expose_pred<T, S: SlotStorage<T>>(
    key: BoundedMpKey<T, S>, state: BoundedMpState<T, S>,
)
    ensures BoundedMpPred::inv(key, state) == state_inv(key, state),
{}

pub(in crate::queues) struct BoundedMpPred;

impl<T, S: SlotStorage<T>> InvariantPredicate<BoundedMpKey<T, S>, BoundedMpState<T, S>>
    for BoundedMpPred
{
    closed spec fn inv(key: BoundedMpKey<T, S>, state: BoundedMpState<T, S>) -> bool {
        state_inv(key, state)
    }
}

pub(in crate::queues) struct BoundedMpOptPred;

impl<T, S: SlotStorage<T>>
    InvariantPredicate<Option<BoundedMpKey<T, S>>, Option<BoundedMpState<T, S>>>
    for BoundedMpOptPred
{
    open spec fn inv(
        key: Option<BoundedMpKey<T, S>>,
        state: Option<BoundedMpState<T, S>>,
    ) -> bool {
        match (key, state) {
            (Some(k), Some(s)) => BoundedMpPred::inv(k, s),
            (None, None) => true,
            _ => false,
        }
    }
}

pub(in crate::queues) type BoundedMpOptInv<T, S> =
    ObjectiveInvariant<Option<BoundedMpKey<T, S>>, Option<BoundedMpState<T, S>>, BoundedMpOptPred>;

pub(in crate::queues) proof fn inactive_bounded_mp_inv<T, S: SlotStorage<T>>(
    namespace: int,
) -> (tracked inv: BoundedMpOptInv<T, S>)
    ensures
        inv.constant().is_none(),
        inv.namespace() == namespace,
{
    ObjectiveInvariant::new(None, None, namespace)
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[allow(private_bounds, reason = "bounded multi-producer slot spec stays inside crate::queues")]
pub(crate) tracked struct BoundedMpAccess<T, S: SlotStorage<T>> {
    pub(super) inv: BoundedMpOptInv<T, S>,
    pub(super) ledger: queue_ledger::Instance,
    pub(super) life_instance: TicketInstance,
    pub(super) win_log: TicketInstance,
    pub(super) tail_log: TicketInstance,
    pub(super) epoch_log: TicketInstance,
    pub(super) head_log: TicketInstance,
}

#[allow(private_bounds, reason = "bounded multi-producer slot spec stays inside crate::queues")]
impl<T, S: SlotStorage<T>> BoundedMpAccess<T, S> {
    #[verifier::type_invariant]
    pub(super) closed spec fn wf(&self) -> bool {
        self.inv.constant() matches Some(k) && {
            &&& k.key_valid()
            &&& self.ledger == k.ledger
            &&& self.life_instance == k.life_instance
            &&& self.win_log == k.win_log
            &&& self.tail_log == k.tail_log
            &&& self.epoch_log == k.epoch_log
            &&& self.head_log == k.head_log
        }
    }

    pub(in crate::queues) closed spec fn key(&self) -> BoundedMpKey<T, S> {
        self.inv.constant().unwrap()
    }

    pub(crate) closed spec fn namespace(&self) -> int {
        self.inv.namespace()
    }

    pub(crate) closed spec fn queue_id(&self) -> Loc {
        self.key().queue_id
    }

    pub(crate) closed spec fn capacity(&self) -> usize {
        self.key().capacity
    }

    pub(crate) closed spec fn ledger_id(&self) -> InstanceId {
        self.key().ledger.id()
    }

    pub(crate) closed spec fn credential_id(&self) -> Loc {
        self.key().credential_id
    }

    pub(in crate::queues) closed spec fn consumer_id(&self) -> Loc {
        self.key().consumer_id
    }

    pub(in crate::queues) closed spec fn slots(&self) -> Seq<S> {
        self.key().slots
    }

    pub(in crate::queues) closed spec fn binding(&self) -> FirstChunkBinding<T, S> {
        self.key().binding
    }

    pub(in crate::queues) closed spec fn allocation_view(&self) -> ThreadView {
        self.key().allocation_view
    }

    pub(in crate::queues) closed spec fn base_view(&self) -> ThreadView {
        self.key().base_view
    }

    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, S>) -> bool {
        &&& core.bounded_capacity() == Some(self.capacity() as u64)
        &&& core.ring_layout().slots() == self.slots().len()
        &&& core.retains_first_chunk(self.binding().pointer(), self.binding().slot_values())
        &&& core.initial_allocation_view() == Some(self.allocation_view())
        &&& core.tail_counter().loc() == self.key().tail_loc
        &&& core.epoch_counter().loc() == self.key().epoch_loc
        &&& core.head_counter().loc() == self.key().head_loc
        &&& self.key().key_valid()
    }

    pub(crate) closed spec fn matches_producer(
        &self,
        producer: &crate::queues::Producer<T, crate::queues::Multi, S>,
    ) -> bool {
        &&& self.matches_core(&producer.arc())
        &&& producer.queue_id() == self.queue_id()
    }

    pub(crate) closed spec fn matches_consumer<C: crate::queues::Role>(
        &self,
        consumer: &crate::queues::Consumer<T, C, S>,
    ) -> bool {
        &&& self.matches_core(&consumer.arc())
        &&& consumer.queue_id() == self.queue_id()
        &&& if C::MULTI {
            consumer.shared_mp_ready(self.consumer_id())
        } else {
            consumer.single_mp_ready(self.consumer_id())
        }
    }

    pub(crate) open spec fn matches_single_consumer(
        &self,
        consumer: &crate::queues::Consumer<T, crate::queues::Single, S>,
    ) -> bool {
        self.matches_consumer(consumer)
    }

    pub(crate) open spec fn matches_multi_consumer(
        &self,
        consumer: &crate::queues::Consumer<T, crate::queues::Multi, S>,
    ) -> bool {
        self.matches_consumer(consumer)
    }

    /// The stationary ring's slot for a logical reader position.
    pub(crate) closed spec fn front_index(&self, position: int) -> usize {
        self.key().life_key.index(position)
    }

    pub(in crate::queues) proof fn expose_front_index(&self, position: int)
        ensures self.front_index(position) == self.key().life_key.index(position),
    {}

    pub(crate) closed spec fn witnesses_empty_front(
        &self,
        empty_read: super::consumer::EmptyFrontRead<S::MarkerWord>,
        stopped: Window<T>,
    ) -> bool {
        &&& empty_read.slot_index < self.slots().len()
        &&& empty_read.witnesses_empty(
            self.slots()[empty_read.slot_index as int].link_location(),
            S::link_vacancy(),
        )
        &&& empty_read.front_published_stamp.is_none() == stopped.blocks_read()
    }

    pub(in crate::queues) proof fn expose_producer_match(
        &self,
        producer: &crate::queues::Producer<T, crate::queues::Multi, S>,
    )
        ensures
            self.matches_producer(producer)
                == (self.matches_core(&producer.arc()) && producer.queue_id() == self.queue_id()),
    {}

    pub(in crate::queues) proof fn expose_consumer_match<C: crate::queues::Role>(
        &self,
        consumer: &crate::queues::Consumer<T, C, S>,
    )
        ensures
            self.matches_consumer(consumer) == (
                self.matches_core(&consumer.arc())
                && consumer.queue_id() == self.queue_id()
                && if C::MULTI {
                    consumer.shared_mp_ready(self.consumer_id())
                } else {
                    consumer.single_mp_ready(self.consumer_id())
                }
            ),
    {}

    pub(in crate::queues) proof fn expose_single_consumer_match(
        &self,
        consumer: &crate::queues::Consumer<T, crate::queues::Single, S>,
    )
        ensures
            self.matches_single_consumer(consumer) == (
                self.matches_core(&consumer.arc())
                && consumer.queue_id() == self.queue_id()
                && consumer.single_mp_ready(self.consumer_id())
            ),
    {
        crate::queues::queue::role_types::single_requires_exclusive_ownership();
    }

    pub(in crate::queues) proof fn expose_multi_consumer_match(
        &self,
        consumer: &crate::queues::Consumer<T, crate::queues::Multi, S>,
    )
        ensures
            self.matches_multi_consumer(consumer) == (
                self.matches_core(&consumer.arc())
                && consumer.queue_id() == self.queue_id()
                && consumer.shared_mp_ready(self.consumer_id())
            ),
    {
        crate::queues::Multi::permits_shared_ownership();
    }

    pub(in crate::queues) proof fn expose_empty_front(
        &self,
        empty_read: super::consumer::EmptyFrontRead<S::MarkerWord>,
        stopped: Window<T>,
    )
        ensures
            self.witnesses_empty_front(empty_read, stopped) == (
                empty_read.slot_index < self.slots().len()
                && empty_read.witnesses_empty(
                    self.slots()[empty_read.slot_index as int].link_location(),
                    S::link_vacancy(),
                )
                && empty_read.front_published_stamp.is_none() == stopped.blocks_read()
            ),
    {}

    pub(super) proof fn expose_fields(tracked &self)
        ensures
            self.inv.constant() == Some(self.key()),
            self.namespace() == self.inv.namespace(),
            self.queue_id() == self.key().queue_id,
            self.capacity() == self.key().capacity,
            self.ledger_id() == self.key().ledger.id(),
            self.credential_id() == self.key().credential_id,
            self.consumer_id() == self.key().consumer_id,
            self.slots() == self.key().slots,
            self.binding() == self.key().binding,
            self.allocation_view() == self.key().allocation_view,
            self.base_view() == self.key().base_view,
            self.key().key_valid(),
            self.ledger == self.key().ledger,
            self.life_instance == self.key().life_instance,
            self.win_log == self.key().win_log,
            self.tail_log == self.key().tail_log,
            self.epoch_log == self.key().epoch_log,
            self.head_log == self.key().head_log,
    {
        use_type_invariant(self);
    }

    pub(in crate::queues) proof fn expose_key(tracked &self)
        ensures
            self.queue_id() == self.key().queue_id,
            self.capacity() == self.key().capacity,
            self.ledger_id() == self.key().ledger.id(),
            self.credential_id() == self.key().credential_id,
            self.consumer_id() == self.key().consumer_id,
            self.slots() == self.key().slots,
            self.binding() == self.key().binding,
            self.allocation_view() == self.key().allocation_view,
            self.base_view() == self.key().base_view,
            self.key().key_valid(),
    {
        use_type_invariant(self);
    }

    /// This snapshot classifies one published position even if a consumer is
    /// holding a claim on the current front.
    pub(crate) proof fn locate(
        tracked &self, tracked credit: OpenInvariantCredit, tracked sent: &Reservation<T>,
        item: Occurrence<T>,
    ) -> (snapshot: (Window<T>, QueueEvent, QueueHistory<T>))
        requires sent.transfers(self.ledger_id(), self.queue_id(), self.capacity(), item),
        ensures sent.located(snapshot, item),
        opens_invariants [self.namespace()]
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked inv = self.inner_invariant();
        let ghost snapshot;
        open_atomic_invariant_in_proof!(credit => inv.inner() => opt_state => {
            let tracked state = opt_state.tracked_unwrap();
            expose_pred(key, state);
            reveal(ledger_inv);
            let ghost life = Life::from_parts(state.1.1.0);
            assert(0 <= life.consumed <= life.end) by { reveal(life_inv); }
            let ghost window = full_window(key, life, state.0.1.1.1@);
            let ghost pos = sent.before.tail();
            self.ledger.locate(pos, sent.accepted.0.value(), &state.0.0.0, &sent.accepted.0);
            assert(pos < window.tail());
            let ghost history = state.0.1.0.1.0@;
            if pos >= window.head {
                let ghost index = pos - window.head;
                assert(window.identities_only().slots[index].published);
                assert(window.slots[index].published);
                assert(history.slots[pos as int] == window.slots[index]);
            }
            assert(history.slots[pos as int].published);
            assert(state.0.1.0.1.1.dom().contains(pos));
            let tracked held = state.0.1.0.1.1.tracked_borrow(pos);
            self.ledger.same_publication(pos, sent.accepted.0.value(), held.0.value(),
                &sent.accepted.0, &held.0);
            held.1.0.agree(&sent.archived);
            history.locate(window, pos, item);
            let tracked evidence = self.ledger.observe(&state.0.0.0);
            let tracked event = QueueEvent::from_token(evidence);
            snapshot = (window, event, history);
            opt_state = Some(state);
        });
        snapshot
    }

    pub(in crate::queues) proof fn inner_invariant(tracked &self)
        -> (tracked inv: &BoundedMpOptInv<T, S>)
        ensures inv.constant() == Some(self.key()), inv.namespace() == self.namespace(),
    {
        use_type_invariant(self);
        &self.inv
    }

    pub(in crate::queues) proof fn from_start(
        core: &Core<T, S>,
        capacity: usize,
        queue_id: Loc,
        namespace: int,
        tracked start: BoundedStart<T, S>,
    ) -> (tracked out: (Self, QueueFresh))
        requires
            0 < capacity <= usize::MAX,
            core.starts_bounded_unpacked(capacity as u64, start),
            start.reader_authority().is_some(),
        ensures
            out.0.queue_id() == queue_id,
            out.0.capacity() == capacity,
            out.0.namespace() == namespace,
            out.0.credential_id() == out.1.id(),
            out.0.consumer_id() == start.reader_authority().unwrap().id(),
            start.reader_authority().unwrap()@.published == 0,
            out.0.matches_core(core),
            out.0.binding() == start.binding(),
            out.0.base_view().contains(out.0.allocation_view()),
    {
        let tracked (
            Ghost(binding),
            unpacked,
            tickets,
            head,
            _entry,
            words_seen,
            allocation_seen,
            consumer_auth,
        ) = core.into_bounded_mp_start(capacity as u64, start);

        let ghost slots = binding.slot_values();
        let tracked (vacant_cells, slot_points, Ghost(empties), init_slots_seen) = unpacked;
        let ghost tail_stamp = tickets.positions().tail_stamp;
        let ghost epoch_stamp = tickets.positions().epoch_stamp;
        let ghost head_stamp = head.tip();
        let ghost base_view = tickets.epoch_word().hist().thread_view(epoch_stamp);

        let tracked (tail_pt, epoch_pt, Ghost(mp_words), tails, epochs) = tickets.into_mp();

        S::canonical_link_valid();
        S::word_classified(S::link_vacancy());

        let ghost cells_seq = Seq::new(slots.len(), |i: int| slots[i].link_location());
        let tracked (life_instance, life_next) = empty_tickets(0);
        let tracked (life_reader_auth, mut life_reader) = GhostVarAuth::new(Reader {
            consumed: 0,
            floor: init_slots_seen@,
            hold: Hold::Free,
            taken: None,
            lent: None,
        });

        let ghost life_key: MpLifeKey<T, S> = LifeKey {
            cells: cells_seq,
            first: 0,
            initial: init_slots_seen@,
            registry: life_instance.id(),
            reader: life_reader_auth.id(),
            empty: S::link_vacancy(),
            full: |word: S::MarkerWord| S::is_payload_word(word),
            link: S::canonical_link(),
            vacant: |i: usize, cell: ViewAt<S::LinkCell>, seen: ThreadView|
                i < slots.len() && S::link_cell_vacant(slots, i, cell.value())
                && seen.contains(cell.thread_view()),
            records: |i: usize, parts: S::PublishedParts,
                point: AtomicPointsTo<S::MarkerWord>, msg: FrontMessage<S::MarkerWord>|
                S::packed_records(slots, i, parts, point, msg),
            link_records: |_i: usize, _parts: S::PublishedParts,
                _point: AtomicPointsTo<S::MarkerWord>, _msg: FrontMessage<S::MarkerWord>| false,
        };

        assert(life_key.sound()) by {
            assert forall|i: usize, e: ViewAt<S::LinkCell>, a: ThreadView, b: ThreadView|
                #![trigger (life_key.vacant)(i, e, a), b.contains(a)]
                (life_key.vacant)(i, e, a) && b.contains(a) implies (life_key.vacant)(i, e, b)
            by {
                ThreadView::contains_trans(b, a, e.thread_view());
            };
        };

        assert forall|i: usize| #[trigger] vacant_cells.contains_key(i) implies
            (life_key.vacant)(i, vacant_cells[i], life_key.initial)
        by {
            assert(i < slots.len());
            assert(vacant_cells.contains_key(i));
            assert(S::link_cell_vacant(slots, i, vacant_cells[i].value()));
        };

        assert forall|i: usize| #[trigger] slot_points.contains_key(i) implies {
            &&& slot_points[i].loc() == life_key.cells[i as int]
            &&& crate::queues::verus::front_history::front_history(slot_points[i], empties[i], life_key.empty, None)
            &&& seen_at(slot_points[i], life_key.initial, empties[i])
            &&& slot_points[i].covers_messages(empties[i], life_key.initial)
        } by {
            assert(i < slots.len());
            assert(slot_points[i].loc() == slots[i as int].link_location());
            assert(slot_points[i].hist().is_singleton(empties[i], (S::link_vacancy(), slot_points[i].hist().thread_view(empties[i]))));
            assert(slot_points[i].get_timestamp(init_slots_seen@) matches Some(s) && empties[i] <= s);
            slot_points[i].covers_initial(empties[i], S::link_vacancy(),
                slot_points[i].hist().thread_view(empties[i]), life_key.initial);
        };

        let tracked mut life = Life::begin(
            life_key, life_instance.clone(), life_next, life_reader_auth,
            vacant_cells, slot_points, empties,
        );

        // Advance life.floor from init_slots_seen@ to words_seen@ (which contains base_view and tail_0.thread_view).
        assert(words_seen@.contains(init_slots_seen@));
        assert(tail_pt.hist().thread_view(tail_stamp).contains(base_view));
        assert(head.word().hist().thread_view(head_stamp).contains(tail_pt.hist().thread_view(tail_stamp)));
        assert(words_seen@.contains(head.word().hist().thread_view(head_stamp)));
        ThreadView::contains_trans(words_seen@, head.word().hist().thread_view(head_stamp), tail_pt.hist().thread_view(tail_stamp));
        ThreadView::contains_trans(words_seen@, tail_pt.hist().thread_view(tail_stamp), base_view);
        ThreadView::contains_trans(head.word().hist().thread_view(head_stamp), tail_pt.hist().thread_view(tail_stamp), base_view);

        assert forall|i: usize| i < slots.len() implies
            seen_at(#[trigger] life.points[i], words_seen@, life.empties[i])
            && words_seen@.contains(life.vacated[i].seen)
            && life.points[i].covers_messages(life.empties[i], words_seen@)
        by {
            life.slot_words(i);
            life.points[i].get_timestamp_monotonic(words_seen@, init_slots_seen@);
            life.points[i].covers_later(life.empties[i], init_slots_seen@, words_seen@);
            assert(life.vacated[i].seen == init_slots_seen@);
        };

        let ghost orig_life = life;
        assert(orig_life.valid());
        life.floor = words_seen@;
        life.reader.update(&mut life_reader, Reader {
            consumed: 0,
            floor: words_seen@,
            hold: Hold::Free,
            taken: None,
            lent: None,
        });
        assert(life.rights_valid());
        assert(life.records_valid());
        assert(life.words_valid()) by {
            assert(orig_life.words_valid());
            assert forall|i: usize| #[trigger] life.points.contains_key(i) <==> i < life.key.slots() by {
                assert(life.points == orig_life.points);
            };
            assert forall|i: usize| i < life.key.slots() implies {
                &&& #[trigger] life.empties.contains_key(i) && life.messages.contains_key(i) && life.vacated.contains_key(i)
                &&& life.points[i].loc() == life.key.cells[i as int]
                &&& crate::queues::verus::front_history::front_history(life.points[i], life.empties[i], life.key.empty, life.messages[i])
                &&& seen_at(life.points[i], life.floor, life.empties[i])
                &&& life.floor.contains(life.points[i].hist().thread_view(life.empties[i]))
                &&& life.points[i].covers_messages(life.empties[i], life.floor)
                &&& life.vacated.contains_key(i) ==> life.floor.contains(life.vacated[i].seen)
            } by {
                orig_life.slot_words(i);
                assert(life.points[i] == orig_life.points[i]);
                assert(life.empties[i] == orig_life.empties[i]);
                assert(life.messages[i] == orig_life.messages[i]);
                assert(life.vacated[i] == orig_life.vacated[i]);
                ThreadView::contains_trans(
                    life.floor,
                    orig_life.floor,
                    orig_life.points[i].hist().thread_view(orig_life.empties[i]),
                );
            };
            assert forall|p: int| #[trigger] life.marks.contains_key(p) && (life.state(p) is Loaned || life.state(p) is Taken) implies
                life.floor.contains(life.marks[p]@.granted)
            by {
                assert(orig_life.marks.contains_key(p));
                assert(orig_life.state(p) == life.state(p));
                ThreadView::contains_trans(life.floor, orig_life.floor, life.marks[p]@.granted);
            };
        };
        assert(life.vacancies_valid());
        assert(life.valid());

        assert(0i64 & RESIZING == 0) by (compute);
        assert(tails.positions().dom() =~= set![tail_stamp]);
        assert(tail_step_bounded(tails)) by {
            assert(tails.positions().contains_key(tail_stamp));
            assert(tails.positions()[tail_stamp] == 0);
            assert forall|s: nat| #[trigger] tails.positions().contains_key(s) implies tail_stamp <= s by {
                assert(s == tail_stamp);
            };
        };
        assert(epochs.positions().dom() =~= set![epoch_stamp]);
        assert(head.positions().dom() =~= set![head_stamp]);
        epoch_pt.get_timestamp_monotonic(tail_pt.hist().thread_view(tail_stamp), base_view);
        assert(seen_by(epoch_pt, tail_pt.hist().thread_view(tail_stamp), epoch_stamp));
        coherent_initial(tails, tail_pt, epochs, epoch_pt, 2 * capacity as int, tail_stamp, epoch_stamp);
        head_covered_initial(tails, tail_pt, head, head_stamp, tail_stamp);

        let tracked (ledger, ledger_window, right_specs) = new_ledger(queue_id, capacity);
        let tracked (fresh, current) = new_fresh_credential();
        fresh.id_is_instance();
        let ghost credential_id = fresh.id();
        let ghost credential_instance = fresh.credential_instance();

        let ghost empty_full: Window<T> = Window {
            queue: queue_id,
            capacity,
            head: 0,
            slots: Seq::empty(),
        };
        let ghost empty_items: Map<int, Occurrence<T>> = Map::empty();
        assert(empty_full.slots.map_values(|s: Slot<T>| s.item.id) =~= Seq::<Loc>::empty());
        identities_only_facts(empty_full);
        assert(empty_full.identities_only().slots =~= ledger_window.value().slots);
        assert(empty_full.identities_only() == ledger_window.value());

        let tracked (win_log_inst, win_log) = window_log_empty::<T>(empty_full);
        let ghost epoch_source: Map<nat, Option<nat>> = Map::empty().insert(epoch_stamp, None);
        let tracked (tail_log_inst, tail_log) = counter_log_empty(tail_pt, tails.positions(), None);
        let tracked (epoch_log_inst, epoch_log) = counter_log_empty(epoch_pt, epochs.positions(), Some(epoch_source));
        let tracked (head_log_inst, head_log) = counter_log_empty(head.word(), head.positions(), None);

        let ghost key: BoundedMpKey<T, S> = BoundedMpKey {
            queue_id,
            capacity,
            slots,
            binding,
            tail_loc: tail_pt.loc(),
            epoch_loc: epoch_pt.loc(),
            head_loc: head.word().loc(),
            base_view,
            allocation_view: allocation_seen@,
            ledger: ledger.clone(),
            credential_instance,
            credential_id,
            life_key,
            life_instance: life_instance.clone(),
            win_log: win_log_inst.clone(),
            tail_log: tail_log_inst.clone(),
            epoch_log: epoch_log_inst.clone(),
            head_log: head_log_inst.clone(),
            consumer_id: consumer_auth.id(),
        };

        assert(2 * capacity as int == tickets.positions().window as int);
        assert(2 * capacity as int <= i64::MAX);
        assert(full_window(key, life, empty_items).slots =~= empty_full.slots);
        assert(full_window(key, life, empty_items) == empty_full);
        let tracked head_parts = head.pack();
        let tracked life_parts = life.pack();
        let tracked state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((None, current), (Ghost(QueueHistory { slots: Seq::empty(), head: 0 }), Map::tracked_empty())), (win_log, Ghost(empty_items)))),
            (
                (
                    ((tail_pt, Ghost(tails)), ((epoch_pt, Ghost(epochs)), head_parts)),
                    (
                        (tail_log, (epoch_log, head_log)),
                        (Ghost(epoch_source), (Ghost(Map::empty()), Ghost(tail_stamp))),
                    ),
                ),
                (life_parts, (life_reader, consumer_auth)),
            ),
        );
        assert(life_inv(key, state.1.1)) by { reveal(life_inv); };
        assert(ledger_inv(key, state.0, life)) by { reveal(ledger_inv); };
        assert(counter_words_inv(key, state.1.0.0, state.1.0.1.1, life, state.1.1.1.1@)) by {
            reveal(counter_words_inv);
        };
        assert(BoundedMpPred::inv(key, state));
        let tracked inv = ObjectiveInvariant::new(Some(key), Some(state), namespace);
        let tracked access = Self {
            inv,
            ledger,
            life_instance,
            win_log: win_log_inst,
            tail_log: tail_log_inst,
            epoch_log: epoch_log_inst,
            head_log: head_log_inst,
        };
        (access, fresh)
    }
}

/// Producer's authenticated sample of the tail counter.
pub(in crate::queues) tracked struct TailSample {
    pub snap: CounterSnap,
    pub live: LiveTailObs,
    pub ghost evidence: TicketEvidence,
    pub ghost at_load: AtomicPointsTo<i64>,
}

impl TailSample {
    pub(in crate::queues) proof fn into_parts(
        tracked self,
    ) -> (tracked out: (CounterSnap, LiveTailObs, Ghost<TicketEvidence>, Ghost<AtomicPointsTo<i64>>))
        ensures
            out.0 == self.snap,
            out.1 == self.live,
            out.2@ == self.evidence,
            out.3@ == self.at_load,
    {
        (self.snap, self.live, Ghost(self.evidence), Ghost(self.at_load))
    }

    pub(in crate::queues) open spec fn valid_parts<T, S: SlotStorage<T>>(
        snap: CounterSnap,
        evidence: TicketEvidence,
        at_load: AtomicPointsTo<i64>,
        access: &BoundedMpAccess<T, S>,
        ticket: i64,
        view: ThreadView,
    ) -> bool {
        let obs = evidence.observation();
        let entry = snap.1@;
        &&& super::logs::counter_snap_valid(snap, access.key().tail_log)
        &&& obs.word == access.key().tail_loc
        &&& obs.ticket == ticket
        &&& obs.stamp == entry.stamp
        &&& obs.ticket == entry.ticket
        &&& obs.message == entry.message
        &&& at_load.loc() == obs.word
        &&& at_load.get_timestamp(obs.seen) matches Some(s) && obs.stamp <= s
        &&& obs.seen.contains(obs.message)
        &&& view.contains(obs.seen)
        &&& obs.seen.contains(access.key().base_view)
        &&& ticket & RESIZING == 0
        &&& entry.pos % 2 == 0
        &&& 0 <= entry.pos
        &&& represents(ticket, entry.pos)
    }

    pub(in crate::queues) open spec fn valid<T, S: SlotStorage<T>>(
        self, access: &BoundedMpAccess<T, S>, ticket: i64, view: ThreadView,
    ) -> bool {
        &&& self.live.observation() == self.evidence.observation()
        &&& Self::valid_parts(self.snap, self.evidence, self.at_load, access, ticket, view)
    }
}

/// Producer's authenticated sample of the epoch counter (either loaded or renewed).
pub(in crate::queues) tracked struct EpochSample {
    pub snap: CounterSnap,
    pub live: LiveEpochObs,
    pub ghost evidence: TicketEvidence,
    pub ghost at_load: AtomicPointsTo<i64>,
}

impl EpochSample {
    pub(in crate::queues) proof fn into_parts(
        tracked self,
    ) -> (tracked out: (CounterSnap, LiveEpochObs, Ghost<TicketEvidence>, Ghost<AtomicPointsTo<i64>>))
        ensures
            out.0 == self.snap,
            out.1 == self.live,
            out.2@ == self.evidence,
            out.3@ == self.at_load,
    {
        (self.snap, self.live, Ghost(self.evidence), Ghost(self.at_load))
    }

    pub(in crate::queues) open spec fn valid_parts<T, S: SlotStorage<T>>(
        snap: CounterSnap,
        evidence: TicketEvidence,
        at_load: AtomicPointsTo<i64>,
        access: &BoundedMpAccess<T, S>,
        ticket: i64,
        view: ThreadView,
    ) -> bool {
        let obs = evidence.observation();
        let entry = snap.1@;
        &&& super::logs::counter_snap_valid(snap, access.key().epoch_log)
        &&& obs.word == access.key().epoch_loc
        &&& obs.ticket == ticket
        &&& obs.stamp == entry.stamp
        &&& obs.ticket == entry.ticket
        &&& obs.message == entry.message
        &&& at_load.loc() == obs.word
        &&& at_load.get_timestamp(obs.seen) matches Some(s) && obs.stamp <= s
        &&& obs.seen.contains(obs.message)
        &&& view.contains(obs.seen)
        &&& obs.seen.contains(access.key().base_view)
        &&& entry.pos % 2 == 0
        &&& represents(ticket, entry.pos)
    }

    pub(in crate::queues) open spec fn valid<T, S: SlotStorage<T>>(
        self, access: &BoundedMpAccess<T, S>, ticket: i64, view: ThreadView,
    ) -> bool {
        &&& self.live.observation() == self.evidence.observation()
        &&& Self::valid_parts(self.snap, self.evidence, self.at_load, access, ticket, view)
    }
}

/// Producer's authenticated sample of the head counter.
pub(in crate::queues) tracked struct HeadObs {
    pub snap: CounterSnap,
    pub live: LiveHeadObs,
    pub ghost evidence: TicketEvidence,
    pub ghost at_load: AtomicPointsTo<i64>,
}

impl HeadObs {
    pub(in crate::queues) proof fn into_parts(
        tracked self,
    ) -> (tracked out: (CounterSnap, LiveHeadObs, Ghost<TicketEvidence>, Ghost<AtomicPointsTo<i64>>))
        ensures
            out.0 == self.snap,
            out.1 == self.live,
            out.2@ == self.evidence,
            out.3@ == self.at_load,
    {
        (self.snap, self.live, Ghost(self.evidence), Ghost(self.at_load))
    }

    pub(in crate::queues) open spec fn valid_parts<T, S: SlotStorage<T>>(
        snap: CounterSnap,
        evidence: TicketEvidence,
        at_load: AtomicPointsTo<i64>,
        access: &BoundedMpAccess<T, S>,
        ticket: i64,
        view: ThreadView,
    ) -> bool {
        let obs = evidence.observation();
        let entry = snap.1@;
        &&& super::logs::counter_snap_valid(snap, access.key().head_log)
        &&& obs.word == access.key().head_loc
        &&& obs.ticket == ticket
        &&& obs.stamp == entry.stamp
        &&& obs.ticket == entry.ticket
        &&& obs.message == entry.message
        &&& at_load.loc() == obs.word
        &&& at_load.get_timestamp(obs.seen) matches Some(s) && obs.stamp <= s
        &&& obs.seen.contains(obs.message)
        &&& view.contains(obs.seen)
        &&& obs.seen.contains(access.key().base_view)
        &&& entry.pos % 2 == 0
        &&& 0 <= entry.pos
        &&& represents(ticket, entry.pos)
    }

    pub(in crate::queues) open spec fn valid<T, S: SlotStorage<T>>(
        self, access: &BoundedMpAccess<T, S>, ticket: i64, view: ThreadView,
    ) -> bool {
        &&& self.live.observation() == self.evidence.observation()
        &&& Self::valid_parts(self.snap, self.evidence, self.at_load, access, ticket, view)
    }
}

/// Receipt handed from a successful tail CAS claim to the subsequent slot publish.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct ClaimReceipt<T, S: SlotStorage<T>> {
    pub ghost position: int,
    pub ghost tail_word: i64,
    pub slot_right: crate::queues::verus::growing_physical::life::SlotRight,
    pub vac_cell: ViewAt<S::LinkCell>,
    pub ghost occ: Occurrence<T>,
    pub ghost before_win: Window<T>,
    pub ghost reserved_win: Window<T>,
    pub win_snap: WindowSnap<T>,
    pub reserve_event: QueueEvent,
}

/// Proof-only half of [`ClaimReceipt`] after handing `vac_cell` to slot staging.
#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct ClaimProof<T> {
    pub ghost position: int,
    pub ghost tail_word: i64,
    pub slot_right: crate::queues::verus::growing_physical::life::SlotRight,
    pub ghost occ: Occurrence<T>,
    pub ghost before_win: Window<T>,
    pub ghost reserved_win: Window<T>,
    pub win_snap: WindowSnap<T>,
    pub reserve_event: QueueEvent,
}

impl<T> ClaimProof<T> {
    pub(in crate::queues) open spec fn valid<S: SlotStorage<T>>(
        self, access: &BoundedMpAccess<T, S>, item: T, view: ThreadView,
    ) -> bool {
        let key = access.key();
        let idx = key.life_key.index(self.position);
        &&& 0 <= self.position
        &&& represents(self.tail_word, 2 * self.position)
        &&& self.occ.value == item
        &&& self.slot_right.position == self.position
        &&& self.slot_right.ticket.instance_id() == key.life_key.registry
        &&& view.contains(self.slot_right.mark@.seen)
        &&& view.contains(self.slot_right.mark@.granted)
        &&& view.contains(key.base_view)
        &&& idx < key.slots.len()
        &&& super::logs::window_snap_valid(self.win_snap, key.win_log)
        &&& self.win_snap.1@ == self.reserved_win
        &&& self.before_win.queue == key.queue_id
        &&& self.before_win.capacity == key.capacity
        &&& self.before_win.valid()
        &&& self.reserved_win.valid()
        &&& self.before_win.same_queue(self.reserved_win)
        &&& self.before_win.slots.len() < key.capacity
        &&& self.before_win.tail() == self.position as nat
        &&& self.reserved_win.head == self.before_win.head
        &&& self.reserved_win.slots == self.before_win.slots.push(Slot { item: self.occ, published: false })
        &&& self.reserve_event.attests(
            key.ledger.id(),
            crate::queues::verus::ownership::LedgerEvent::Reserved {
                before_reserve: self.before_win.identities_only(),
                reserved: self.reserved_win.identities_only(),
            },
        )
    }
}

impl<T, S: SlotStorage<T>> ClaimReceipt<T, S> {
    pub(in crate::queues) proof fn split_vacancy(tracked self)
        -> (tracked out: (ClaimProof<T>, ViewAt<S::LinkCell>))
        ensures
            out.0.position == self.position,
            out.0.tail_word == self.tail_word,
            out.0.slot_right == self.slot_right,
            out.0.occ == self.occ,
            out.0.before_win == self.before_win,
            out.0.reserved_win == self.reserved_win,
            out.0.win_snap == self.win_snap,
            out.0.reserve_event == self.reserve_event,
            out.1 == self.vac_cell,
    {
        let tracked Self {
            position, tail_word, slot_right, vac_cell, occ,
            before_win, reserved_win, win_snap, reserve_event,
        } = self;
        (
            ClaimProof {
                position,
                tail_word,
                slot_right,
                occ,
                before_win,
                reserved_win,
                win_snap,
                reserve_event,
            },
            vac_cell,
        )
    }

    pub(in crate::queues) open spec fn valid(
        self, access: &BoundedMpAccess<T, S>, item: T, view: ThreadView,
    ) -> bool {
        let key = access.key();
        let idx = key.life_key.index(self.position);
        &&& 0 <= self.position
        &&& represents(self.tail_word, 2 * self.position)
        &&& self.occ.value == item
        &&& self.slot_right.position == self.position
        &&& self.slot_right.ticket.instance_id() == key.life_key.registry
        &&& view.contains(self.slot_right.mark@.seen)
        &&& view.contains(self.slot_right.mark@.granted)
        &&& view.contains(key.base_view)
        &&& idx < key.slots.len()
        &&& S::link_cell_vacant(key.slots, idx, self.vac_cell.value())
        &&& self.slot_right.mark@.seen.contains(self.vac_cell.thread_view())
        &&& super::logs::window_snap_valid(self.win_snap, key.win_log)
        &&& self.win_snap.1@ == self.reserved_win
        &&& self.before_win.queue == key.queue_id
        &&& self.before_win.capacity == key.capacity
        &&& self.before_win.valid()
        &&& self.reserved_win.valid()
        &&& self.before_win.same_queue(self.reserved_win)
        &&& self.before_win.slots.len() < key.capacity
        &&& self.before_win.tail() == self.position as nat
        &&& self.reserved_win.head == self.before_win.head
        &&& self.reserved_win.slots == self.before_win.slots.push(Slot { item: self.occ, published: false })
        &&& self.reserve_event.attests(
            key.ledger.id(),
            crate::queues::verus::ownership::LedgerEvent::Reserved {
                before_reserve: self.before_win.identities_only(),
                reserved: self.reserved_win.identities_only(),
            },
        )
    }
}

} // verus!
