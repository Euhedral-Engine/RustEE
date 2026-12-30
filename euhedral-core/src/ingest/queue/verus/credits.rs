// verus: proven
//! One count entry funds one FIFO position. Producers can finish in any order.

use euhedral_data_structures::atomics::CountMachine;
use euhedral_data_structures::queues::{
    CompactPointer, MpCycleBudget, MpDequeue, MpLiveSession, PointerSlot,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::{InvariantPredicate, OpenInvariantCredit};
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::tokens::InstanceId;

verus! {

type Session<T> = MpLiveSession<T, PointerSlot<T>>;
type Key<T> = (Session<T>, InstanceId, Loc);
type State = (
    (GhostVar<int>, Ghost<nat>),
    (GhostVarAuth<int>, Map<int, CountMachine::entries>),
);

struct Protocol;

impl<T: CompactPointer> InvariantPredicate<Key<T>, State> for Protocol {
    closed spec fn inv(key: Key<T>, state: State) -> bool {
        let ((meter, issued), (cursor, entries)) = state;
        &&& key.0.metered(&meter, issued@)
        &&& cursor.id() == key.2
        &&& 0 <= cursor@ <= issued@
        &&& forall |p: int| #[trigger] entries.contains_key(p) <==> cursor@ <= p < issued@
        &&& forall |p: int| cursor@ <= p < issued@ ==>
            (#[trigger] entries[p]).instance_id() == key.1
    }
}

#[verifier::reject_recursive_types(T)]
pub(crate) tracked struct Credits<T: CompactPointer> {
    tracked escrow: ObjectiveInvariant<Key<T>, State, Protocol>,
}

impl<T: CompactPointer> Credits<T> {
    pub(crate) closed spec fn bound(&self, session: Session<T>, count: InstanceId) -> bool {
        &&& self.escrow.constant().0 == session
        &&& self.escrow.constant().1 == count
        &&& self.escrow.namespace() != session.namespace()
    }

    pub(crate) closed spec fn reader(&self, cursor: GhostVar<int>) -> bool {
        cursor.id() == self.escrow.constant().2
    }

    /// Until checkout, startup may fund a prefix using the same exclusive authority.
    pub(crate) proof fn share(
        tracked session: &Session<T>, count: InstanceId, namespace: int,
        tracked meter: GhostVar<int>, issued: nat, tracked entries: Map<int, CountMachine::entries>,
    ) -> (tracked pair: (Self, GhostVar<int>))
        requires
            namespace != session.namespace(), session.metered(&meter, issued),
            forall |p: int| #[trigger] entries.contains_key(p) <==> 0 <= p < issued,
            forall |p: int| 0 <= p < issued ==> (#[trigger] entries[p]).instance_id() == count,
        ensures
            pair.0.bound(*session, count),
            pair.0.reader(pair.1), pair.1@ == 0,
    {
        let tracked (auth, cursor) = GhostVarAuth::new(0int);
        let tracked state: State = ((meter, Ghost(issued)), (auth, entries));
        let tracked escrow = ObjectiveInvariant::<_, _, Protocol>::new(
            (*session, count, cursor.id()), state, namespace,
        );
        (Self { escrow }, cursor)
    }

    /// The entry becomes reachable before its grant can advance the tail.
    pub(crate) proof fn fund(
        tracked &self, tracked session: &Session<T>, tracked mut entry: CountMachine::entries_multiset,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked budget: MpCycleBudget)
        requires self.bound(*session, entry.instance_id()), entry.multiset().len() == 1,
        ensures session.owns_budget(&budget), budget.remaining() == 2,
        opens_invariants any
    {
        let tracked token = entry.remove(entry.multiset().choose());
        let tracked budget;
        open_atomic_invariant_in_proof!(outer => self.escrow.inner() => state => {
            let tracked ((mut meter, issued), (cursor, mut entries)) = state;
            budget = session.fund_offer(inner, &mut meter, issued@);
            entries.tracked_insert(issued@ as int, token);
            state = ((meter, Ghost((issued@ + 1) as nat)), (cursor, entries));
        });
        budget
    }

    /// Only the next authenticated position may debit this partition.
    pub(crate) proof fn redeem(
        tracked &self, tracked session: &Session<T>, count: InstanceId,
        tracked cursor: &mut GhostVar<int>, tracked removal: &MpDequeue<T, PointerSlot<T>>,
        tracked outer: OpenInvariantCredit, tracked inner: OpenInvariantCredit,
    ) -> (tracked entry: CountMachine::entries_multiset)
        requires
            self.bound(*session, count), self.reader(*old(cursor)),
            session.dequeued(removal), removal.position() == old(cursor)@,
        ensures
            self.reader(*final(cursor)), final(cursor)@ == old(cursor)@ + 1,
            entry.instance_id() == count, entry.multiset().len() == 1,
        opens_invariants any
    {
        let tracked token;
        open_atomic_invariant_in_proof!(outer => self.escrow.inner() => state => {
            let tracked ((meter, issued), (mut auth, mut entries)) = state;
            auth.agree(cursor);
            session.funded_dequeue(inner, &meter, issued@, removal);
            token = entries.tracked_remove(removal.position());
            auth.update(cursor, removal.position() + 1);
            state = ((meter, issued), (auth, entries));
        });
        let tracked mut entry = CountMachine::entries_multiset::empty(count);
        entry.insert(token);
        entry
    }
}

}
