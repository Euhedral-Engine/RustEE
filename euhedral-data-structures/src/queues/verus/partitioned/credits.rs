// verus: proven
//! Reservation units precede a claim. Only a deposited entry authorizes release.

use crate::atomics::{CountMachine, LeavingHandle};
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, CycleMeter, CyclePermits, budget_count, budget_id, budget_join, budget_split,
};
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerHeadTok, LiveShared, pay_offer, redeem_publication,
};
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
use crate::queues::{
    Consumer, MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpDequeue, MpLiveSession,
    MpOfferReceipt, Single, SlotStorage,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::shared::Shared;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::queues) tracked struct Entry {
    pub tracked value: Option<CountMachine::entries_multiset>,
}

pub(in crate::queues) tracked struct Payment {
    pub tracked value: Option<(LeavingHandle, DrainCredits)>,
}

pub(in crate::queues) tracked struct Payments {
    pub tracked value: Option<(LeavingHandle, Map<int, DrainCredits>)>,
}

type Key = (InstanceId, InstanceId, Loc);
type State = (CycleMeter, (GhostVarAuth<int>, Map<int, CountMachine::entries>));

struct Protocol;

impl InvariantPredicate<Key, State> for Protocol {
    closed spec fn inv(key: Key, state: State) -> bool {
        let (meter, (cursor, entries)) = state;
        let (issued, next) = meter.value();
        &&& meter.instance_id() == key.0
        &&& cursor.id() == key.2 && cursor@ == next
        &&& next <= issued
        &&& forall |p: int| #[trigger] entries.contains_key(p) <==> next <= p < issued
        &&& forall |p: int| next <= p < issued ==> (#[trigger] entries[p]).instance_id() == key.1
    }
}

pub tracked struct OfferCredits {
    tracked escrow: Shared<ObjectiveInvariant<Key, State, Protocol>>,
}

pub tracked struct OfferBudget {
    pub(in crate::queues) tracked credits: OfferCredits,
    pub(in crate::queues) tracked units: CycleBudgetTok,
}

pub tracked struct OfferMeter {
    tracked floor: GhostVar<int>,
}

impl OfferMeter {
    pub closed spec fn ready<T, S: SlotStorage<T>>(
        &self, session: &MpLiveSession<T, S>, issued: nat,
    ) -> bool {
        session.reserving(&self.floor, issued)
    }

    pub proof fn refill<T, S: SlotStorage<T>>(
        tracked &mut self, tracked session: &MpLiveSession<T, S>, issued: nat,
        tracked budget: &mut OfferBudget, count: InstanceId, tracked credit: OpenInvariantCredit,
    )
        requires old(self).ready(session, issued), old(budget).bound(session, count),
        ensures final(self).ready(session, issued + 1), final(budget).bound(session, count),
            final(budget).remaining() == old(budget).remaining() + 2,
        opens_invariants [session.namespace()]
    {
        let tracked units = session.reserve_offer(credit, &mut self.floor, issued);
        budget_join(&mut budget.units, units);
    }

    pub proof fn publication_bound<T, S: SlotStorage<T>>(
        tracked &self, tracked session: &MpLiveSession<T, S>, issued: nat,
        tracked receipt: &MpOfferReceipt<T, S>, item: T, tracked credit: OpenInvariantCredit,
    )
        requires self.ready(session, issued), session.published_offer(receipt, item),
        ensures 0 <= receipt.slot_position() < issued,
        opens_invariants [session.namespace()]
    {
        session.metered_position(credit, &self.floor, issued, receipt, item);
    }
}

impl OfferBudget {
    pub closed spec fn bound<T, S: SlotStorage<T>>(&self, session: &MpLiveSession<T, S>, count: InstanceId) -> bool {
        &&& self.credits.bound(session, count)
        &&& budget_id(self.units) == session.shared@.constant().cycle.id()
    }

    pub closed spec fn remaining(&self) -> nat { budget_count(self.units) }

    pub(in crate::queues) proof fn open<T, S: SlotStorage<T>>(&self, session: &MpLiveSession<T, S>, count: InstanceId)
        requires self.bound(session, count),
        ensures self.credits.bound(session, count),
            budget_id(self.units) == session.shared@.constant().cycle.id(),
            budget_count(self.units) == self.remaining(),
    {}

    pub(in crate::queues) proof fn close<T, S: SlotStorage<T>>(&self, session: &MpLiveSession<T, S>, count: InstanceId)
        requires self.credits.bound(session, count),
            budget_id(self.units) == session.shared@.constant().cycle.id(),
        ensures self.bound(session, count), budget_count(self.units) == self.remaining(),
    {}

    /// Deposit before reserving when startup already owns the entry outright.
    pub proof fn prepay<T, S: SlotStorage<T>>(
        tracked &mut self, tracked session: &MpLiveSession<T, S>, tracked entry: CountMachine::entries_multiset,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked paid: MpCycleBudget)
        requires old(self).bound(session, entry.instance_id()), old(self).remaining() >= 2,
            entry.multiset().len() == 1,
        ensures final(self).bound(session, entry.instance_id()),
            final(self).remaining() + 2 == old(self).remaining(),
            session.owns_budget(&paid), paid.remaining() == 2,
        opens_invariants any
    {
        let tracked permits = self.credits.fund(session, entry, outer, inner);
        let tracked units = budget_split(&mut self.units, 2);
        session.paid_budget(units, permits)
    }

    pub proof fn split<T, S: SlotStorage<T>>(
        tracked &mut self, session: &MpLiveSession<T, S>, count: InstanceId, amount: nat,
    ) -> (tracked peer: Self)
        requires old(self).bound(session, count), amount <= old(self).remaining(),
        ensures final(self).bound(session, count), peer.bound(session, count),
            peer.remaining() == amount, final(self).remaining() == old(self).remaining() - amount,
    {
        Self {
            credits: OfferCredits { escrow: Shared::clone(&self.credits.escrow) },
            units: budget_split(&mut self.units, amount),
        }
    }
}

impl OfferCredits {
    pub closed spec fn bound<T, S: SlotStorage<T>>(
        &self, session: &MpLiveSession<T, S>, count: InstanceId,
    ) -> bool {
        &&& self.escrow@.constant().0 == session.shared@.constant().cycle.id()
        &&& self.escrow@.constant().1 == count
        &&& self.escrow@.namespace() != session.namespace()
    }

    pub closed spec fn reader(&self, cursor: GhostVar<int>) -> bool {
        cursor.id() == self.escrow@.constant().2
    }

    pub proof fn start<T, S: SlotStorage<T>>(
        tracked session: &MpLiveSession<T, S>, count: InstanceId, namespace: int,
        tracked head: MpConsumerHead<T, S>, tracked budget: &mut MpCycleBudget,
        view: ThreadView, tracked credit: OpenInvariantCredit,
    ) -> (tracked out: (Self, GhostVar<int>, OfferMeter, OfferBudget))
        requires
            namespace != session.namespace(),
            session.consumer_head_ready(&head, view), head.cycle_floor() == 0,
            session.owns_budget(old(budget)),
            old(budget).remaining() == (MP_TICKET_PERIOD - 1 - session.window()) as nat,
        ensures
            out.0.bound(session, count), out.0.reader(out.1), out.1@ == 0,
            out.2.ready(session, 0), out.3.bound(session, count), out.3.remaining() == 0,
            session.owns_budget(final(budget)), final(budget).remaining() == 0,
        opens_invariants [session.namespace()]
    {
        let tracked full = budget.split_for(session, budget.remaining());
        let tracked (floor, meter) = session.start_meter(credit, head, full, view);
        let tracked (auth, cursor) = GhostVarAuth::new(0int);
        let tracked state: State = (meter, (auth, Map::tracked_empty()));
        let tracked escrow = Shared::new(ObjectiveInvariant::<_, _, Protocol>::new(
            (session.shared@.constant().cycle.id(), count, cursor.id()), state, namespace,
        ));
        let tracked units = budget.split_for(session, 0);
        session.reveal_budget(&units);
        let tracked producer = OfferBudget {
            credits: Self { escrow: Shared::clone(&escrow) }, units: units.inner,
        };
        (Self { escrow }, cursor, OfferMeter { floor }, producer)
    }

    pub(in crate::queues) proof fn fund<T, S: SlotStorage<T>>(
        tracked &self, tracked session: &MpLiveSession<T, S>, tracked mut entry: CountMachine::entries_multiset,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked payment: CyclePermits)
        requires self.bound(session, entry.instance_id()), entry.multiset().len() == 1,
        ensures payment.instance_id() == session.shared@.constant().cycle.id(), payment.count() == 2,
        opens_invariants any
    {
        let tracked token = entry.remove(entry.multiset().choose());
        session.reveal_namespace();
        let tracked payment;
        let tracked escrow = self.escrow.borrow();
        open_atomic_invariant_in_proof!(outer => escrow.inner() => state => {
            let tracked (meter, (cursor, mut entries)) = state;
            entries.tracked_insert(meter.value().0 as int, token);
            let tracked (updated, permits) = pay_offer(session.shared.borrow(), inner, meter);
            payment = permits;
            state = (updated, (cursor, entries));
        });
        payment
    }

    /// A release consumes its payment even when its producer has yet to return.
    pub proof fn redeem<T, S: SlotStorage<T>>(
        tracked &self, tracked session: &MpLiveSession<T, S>, count: InstanceId,
        tracked cursor: &mut GhostVar<int>, tracked removal: &MpDequeue<T, S>,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked entry: CountMachine::entries_multiset)
        requires
            self.bound(session, count), self.reader(*old(cursor)),
            session.dequeued(removal), removal.position() == old(cursor)@,
        ensures
            self.reader(*final(cursor)), final(cursor)@ == old(cursor)@ + 1,
            entry.instance_id() == count, entry.multiset().len() == 1,
        opens_invariants any
    {
        session.expose_dequeued_publication(removal);
        session.reveal_namespace();
        self.redeem_at(session.shared.borrow(), count, cursor, &removal.receipt, outer, inner)
    }

    pub(in crate::queues) closed spec fn bound_at<T, S: SlotStorage<T>>(
        &self, shared: LiveShared<T, S>, count: InstanceId,
    ) -> bool {
        &&& self.escrow@.constant().0 == shared.constant().cycle.id()
        &&& self.escrow@.constant().1 == count
        &&& self.escrow@.namespace() != shared.namespace()
    }

    proof fn redeem_at<T, S: SlotStorage<T>>(
        tracked &self, tracked shared: &LiveShared<T, S>, count: InstanceId,
        tracked cursor: &mut GhostVar<int>, tracked receipt: &PubReceipt<T>,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked entry: CountMachine::entries_multiset)
        requires
            self.bound_at(*shared, count), self.reader(*old(cursor)),
            observations::pub_issued(*receipt, shared.constant().pub_log), receipt.1@.0 == old(cursor)@,
        ensures
            self.reader(*final(cursor)), final(cursor)@ == old(cursor)@ + 1,
            entry.instance_id() == count, entry.multiset().len() == 1,
        opens_invariants any
    {
        let tracked token;
        let tracked escrow = self.escrow.borrow();
        open_atomic_invariant_in_proof!(outer => escrow.inner() => state => {
            let tracked (meter, (mut auth, mut entries)) = state;
            auth.agree(cursor);
            let ghost (issued, next) = meter.value();
            let tracked updated = redeem_publication(shared, inner, meter, receipt);
            token = entries.tracked_remove(receipt.1@.0);
            auth.update(cursor, receipt.1@.0 + 1);
            state = (updated, (auth, entries));
        });
        let tracked mut entry = CountMachine::entries_multiset::empty(count);
        entry.insert(token);
        entry
    }
}

/// Exclusive right to redeem payments in the partition's FIFO order.
pub tracked struct DrainCredits {
    tracked credits: OfferCredits,
    tracked cursor: GhostVar<int>,
}

impl DrainCredits {
    pub proof fn new(tracked credits: OfferCredits, tracked cursor: GhostVar<int>) -> (tracked result: Self)
        requires credits.reader(cursor),
        ensures result.credits() == credits, result.position() == cursor@, result.valid(),
    {
        Self { credits, cursor }
    }

    pub closed spec fn valid(&self) -> bool { self.credits.reader(self.cursor) }
    pub closed spec fn position(&self) -> int { self.cursor@ }
    pub closed spec fn credits(&self) -> OfferCredits { self.credits }

    pub closed spec fn matches_reader<T, S: SlotStorage<T>>(
        &self, reader: &Consumer<T, Single, S>, count: InstanceId,
    ) -> bool {
        &&& reader.arc().mp_attached()
        &&& self.ready(reader.arc().mp_live_shared(), count, reader.mp_consumed())
    }

    pub(in crate::queues) proof fn explain<T, S: SlotStorage<T>>(
        &self, reader: &Consumer<T, Single, S>, count: InstanceId,
    )
        ensures self.matches_reader(reader, count) == (reader.arc().mp_attached()
            && self.ready(reader.arc().mp_live_shared(), count, reader.mp_consumed())),
    {}

    pub proof fn bind<T, S: SlotStorage<T>>(
        &self, session: &MpLiveSession<T, S>, count: InstanceId, reader: &Consumer<T, Single, S>,
    )
        requires self.valid(), self.credits().bound(session, count),
            self.position() == reader.mp_consumed(), session.matches_consumer(reader),
        ensures self.matches_reader(reader, count),
    {
        session.expose_consumer_publications(reader);
    }

    pub(in crate::queues) open spec fn ready<T, S: SlotStorage<T>>(
        &self, shared: LiveShared<T, S>, count: InstanceId, position: int,
    ) -> bool {
        &&& self.valid()
        &&& self.position() == position
        &&& self.credits().bound_at(shared, count)
    }

    pub(in crate::queues) proof fn take<T, S: SlotStorage<T>>(
        tracked &mut self, tracked shared: &LiveShared<T, S>, count: InstanceId,
        tracked receipt: &PubReceipt<T>, tracked head: &ConsumerHeadTok,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked entry: CountMachine::entries_multiset)
        requires old(self).ready(*shared, count, receipt.1@.0),
            head.id() == shared.constant().consumer_id, head@.gen_consumed == receipt.1@.0 + 1,
            observations::pub_issued(*receipt, shared.constant().pub_log),
        ensures final(self).ready(*shared, count, receipt.1@.0 + 1),
            entry.instance_id() == count, entry.multiset().len() == 1,
        opens_invariants any
    {
        self.credits.redeem_at(shared, count, &mut self.cursor, receipt, outer, inner)
    }
}

}
