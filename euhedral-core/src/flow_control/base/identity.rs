// verus: proven
//! Checked allocation of identities that may outlive the object that issued them.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[allow(dead_code, reason = "erased identity ledger entries")]
enum Issuance<Label> {
    Empty,
    Unpublished,
    Published(Label),
    Conflict,
}

impl<Label> Issuance<Label> {
    spec fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, entry) | (entry, Self::Empty) => entry,
            (Self::Published(left), Self::Published(right)) if left == right => self,
            _ => Self::Conflict,
        }
    }
}

#[allow(dead_code, reason = "erased identity resource algebra")]
struct IdentityLedger<Label>(spec_fn(u64) -> Issuance<Label>);

impl<Label> IdentityLedger<Label> {
    spec fn unpublished(ids: ISet<u64>) -> Self {
        Self(|epoch: u64| if ids.contains(epoch) { Issuance::Unpublished } else { Issuance::Empty })
    }

    spec fn published(epoch: u64, label: Label) -> Self {
        Self(|key: u64| if key == epoch { Issuance::Published(label) } else { Issuance::Empty })
    }

    proof fn split_unpublished(left: ISet<u64>, right: ISet<u64>)
        requires left.disjoint(right),
        ensures Self::op(Self::unpublished(left), Self::unpublished(right))
            == Self::unpublished(left.union(right)),
    {
        assert(Self::op(Self::unpublished(left), Self::unpublished(right)).0
            =~= Self::unpublished(left.union(right)).0);
    }
}

impl<Label> ResourceAlgebra for IdentityLedger<Label> {
    closed spec fn valid(self) -> bool {
        forall|epoch: u64| !(#[trigger] (self.0)(epoch) is Conflict)
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        Self(|epoch: u64| (a.0)(epoch).combine((b.0)(epoch)))
    }

    proof fn associative(a: Self, b: Self, c: Self) {
        assert forall|epoch: u64| #[trigger] (Self::op(a, Self::op(b, c)).0)(epoch)
            == (Self::op(Self::op(a, b), c).0)(epoch) by {
            let left = (a.0)(epoch);
            let middle = (b.0)(epoch);
            let right = (c.0)(epoch);
            assert(left.combine(middle.combine(right)) == left.combine(middle).combine(right));
        }
        assert(Self::op(a, Self::op(b, c)).0 =~= Self::op(Self::op(a, b), c).0);
    }

    proof fn commutative(a: Self, b: Self) {
        assert(Self::op(a, b).0 =~= Self::op(b, a).0);
    }

    proof fn valid_op(a: Self, b: Self) {
        assert forall|epoch: u64| !(#[trigger] (a.0)(epoch) is Conflict) by {
            assert(!((Self::op(a, b).0)(epoch) is Conflict));
        }
    }
}

#[allow(dead_code, reason = "erased identity allocation receipt")]
pub(super) tracked struct AllocationReceipt<Label = ()> {
    issued: Resource<IdentityLedger<Label>>,
    identity: u64,
}

impl<Label> View for AllocationReceipt<Label> {
    type V = u64;

    closed spec fn view(&self) -> u64 { self.identity }
}

impl<Label> AllocationReceipt<Label> {
    pub(super) closed spec fn id(&self) -> Loc { self.issued.loc() }

    #[verifier::type_invariant]
    closed spec fn singleton(&self) -> bool {
        self.issued.value() == IdentityLedger::unpublished(ISet::empty().insert(self.identity))
    }

    pub(super) proof fn disjoint(tracked &mut self, tracked other: &Self)
        requires old(self).id() == other.id(),
        ensures *final(self) == *old(self), final(self)@ != other@,
    {
        use_type_invariant(&*self);
        use_type_invariant(other);
        self.issued.validate_2(&other.issued);
        if self.identity == other.identity {
            let ids = ISet::empty().insert(self.identity);
            assert(ids.contains(self.identity));
            assert((IdentityLedger::op(self.issued.value(), other.issued.value()).0)(self.identity) is Conflict);
        }
    }

    pub(super) proof fn distinct_from_publication(
        tracked &mut self,
        tracked other: &PublicationFact<Label>,
    )
        requires old(self).id() == other.id(),
        ensures *final(self) == *old(self), final(self)@ != other@,
    {
        use_type_invariant(&*self);
        use_type_invariant(other);
        self.issued.validate_2(&other.issued);
        if self.identity == other.identity {
            let ids = ISet::empty().insert(self.identity);
            assert(ids.contains(self.identity));
            assert((IdentityLedger::op(self.issued.value(), other.issued.value()).0)(self.identity) is Conflict);
        }
    }

    pub(super) proof fn publish(tracked self, label: Label)
        -> (tracked fact: PublicationFact<Label>)
        ensures fact.id() == self.id(), fact@ == self@, fact.label() == label,
    {
        use_type_invariant(&self);
        let source = self.issued.value();
        let target = IdentityLedger::published(self.identity, label);
        assert forall|frame: Option<IdentityLedger<Label>>|
            #![trigger Option::op(Some(source), frame), Option::op(Some(target), frame)]
            Option::op(Some(source), frame).valid()
            implies Option::op(Some(target), frame).valid() by {
            if let Some(frame) = frame {
                assert((frame.0)(self.identity) is Empty) by {
                    assert(!((IdentityLedger::op(source, frame).0)(self.identity) is Conflict));
                }
                assert forall|epoch: u64|
                    !(#[trigger] (IdentityLedger::op(target, frame).0)(epoch) is Conflict) by {
                    if epoch != self.identity {
                        assert(!((IdentityLedger::op(source, frame).0)(epoch) is Conflict));
                    }
                }
            }
        }
        let tracked issued = self.issued.update(target);
        PublicationFact { issued, identity: self.identity, label }
    }
}

#[allow(dead_code, reason = "erased identity publication fact")]
pub(super) tracked struct PublicationFact<Label> {
    issued: Resource<IdentityLedger<Label>>,
    identity: u64,
    ghost label: Label,
}

impl<Label> View for PublicationFact<Label> {
    type V = u64;

    closed spec fn view(&self) -> u64 { self.identity }
}

impl<Label> PublicationFact<Label> {
    pub(super) closed spec fn id(&self) -> Loc { self.issued.loc() }

    pub(super) closed spec fn label(&self) -> Label { self.label }

    #[verifier::type_invariant]
    closed spec fn singleton(&self) -> bool {
        self.issued.value() == IdentityLedger::published(self.identity, self.label)
    }

    pub(super) proof fn duplicate(tracked &self) -> (tracked fact: Self)
        ensures fact.id() == self.id(), fact@ == self@, fact.label() == self.label(),
    {
        use_type_invariant(self);
        let published = self.issued.value();
        assert(IdentityLedger::op(published, published).0 =~= published.0);
        let tracked issued = self.issued.duplicate_previous(published);
        Self { issued, identity: self.identity, label: self.label }
    }

    pub(super) proof fn agree(tracked &self, tracked other: &Self)
        requires self.id() == other.id(), self@ == other@,
        ensures self.label() == other.label(),
    {
        use_type_invariant(self);
        use_type_invariant(other);
        let tracked mut copy = self.duplicate();
        use_type_invariant(&copy);
        copy.issued.validate_2(&other.issued);
        assert(!((IdentityLedger::op(copy.issued.value(), other.issued.value()).0)(self.identity)
            is Conflict));
    }

}

type AllocatorKey = (CellId, nat, Loc);
type Shared<Label> = (AtomicPointsTo<u64>, (Ghost<nat>, Resource<IdentityLedger<Label>>));

struct IdentityHistory;

spec fn unissued(next: u64) -> ISet<u64> {
    ISet::new(|id: u64| next <= id < u64::MAX)
}

impl<Label> InvariantPredicate<AllocatorKey, Shared<Label>> for IdentityHistory {
    closed spec fn inv(key: AllocatorKey, state: Shared<Label>) -> bool {
        &&& state.0.loc() == key.0
        &&& state.0.hist().is_max_timestamp(state.1.0@)
        &&& state.1.1.loc() == key.2
        &&& state.1.1.value() == IdentityLedger::unpublished(unissued(state.0.hist().value(state.1.0@)))
        &&& forall|t: nat| #[trigger] state.0.hist().contains_timestamp(t)
            <==> key.1 <= t <= state.1.0@
        &&& forall|t: nat| (#[trigger] state.0.hist().get_value(t)).is_some()
            ==> state.0.hist().get_value(t).unwrap() as int == t as int - key.1 as int + 1
    }
}

pub(super) struct IdentityAllocator<Label = ()> {
    next: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased identity history")]
    history: Tracked<ObjectiveInvariant<AllocatorKey, Shared<Label>, IdentityHistory>>,
}

impl<Label> IdentityAllocator<Label> {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.next.loc() == self.history@.constant().0
    }

    pub(super) const fn new() -> Self {
        let (next, Tracked(points), _, Ghost(start)) = PAtomicWeakU64::new(1);
        let tracked available = Resource::alloc(IdentityLedger::<Label>::unpublished(unissued(1)));
        let tracked history = ObjectiveInvariant::new(
            (next.loc(), start, available.loc()), (points, (Ghost(start), available)), 0,
        );
        Self { next, history: Tracked(history) }
    }

    pub(super) closed spec fn receipt_domain(&self) -> Loc {
        self.history@.constant().2
    }

    pub(super) fn try_allocate(&self) -> (identity: Option<u64>)
        ensures identity.is_some() ==> 0 < identity.unwrap() < u64::MAX,
    {
        self.try_allocate_with_receipt().0
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn try_allocate_with_receipt(&self)
        -> (outcome: (Option<u64>, Tracked<Option<AllocationReceipt<Label>>>))
        ensures
            outcome.0.is_some() == outcome.1@.is_some(),
            outcome.0.is_some() ==> {
                &&& 0 < outcome.0.unwrap() < u64::MAX
                &&& outcome.1@.unwrap()@ == outcome.0.unwrap()
                &&& outcome.1@.unwrap().id() == self.receipt_domain()
            },

    {
        let tracked mut view = ViewSeen::new();
        proof { use_type_invariant(self); }
        let mut current;
        open_atomic_invariant!(self.history.borrow().inner() => state => {
            let (value, Ghost(sample)) =
                self.next.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0));
            assert(state.0.hist().get_value(sample.timestamp) == Some(value));
            current = value;
        });
        loop
            invariant self.linked(), current > 0,
        {
            let Some(next) = successor(current) else {
                return (None, Tracked(None));
            };
            let result;
            let tracked mut receipt = None;
            open_atomic_invariant!(self.history.borrow().inner() => state => {
                let ghost prior = state.0.hist();
                let ghost tip = state.1.0@;
                let ghost start = self.history@.constant().1;
                let (outcome, Ghost(change)) = self.next.compare_exchange_weak(
                    current, next, Ordering::Relaxed, Ordering::Relaxed,
                    Tracked(&mut view), Tracked(&mut state.0),
                );
                result = outcome;
                proof {
                    if outcome.is_ok() {
                        let source = change.load_timestamp;
                        assert(source == tip) by {
                            if source < tip {
                                assert(prior.contains_timestamp(source + 1));
                            }
                        }
                        assert forall|t: nat| t < source && (#[trigger] prior.get_value(t)).is_some()
                            implies prior.get_value(t).unwrap() < current by {};
                        let updated = state.0.hist();
                        assert forall|t: nat| #[trigger] updated.contains_timestamp(t)
                            <==> start <= t <= source + 1 by {
                            if t != source + 1 {
                                assert(prior.contains_timestamp(t) <==> start <= t <= source);
                            }
                        }
                        assert forall|t: nat| (#[trigger] updated.get_value(t)).is_some()
                            implies updated.get_value(t).unwrap() as int == t as int - start as int + 1 by {
                            if t == source + 1 {
                                assert(prior.get_value(source) == Some(current));
                            } else {
                                assert(prior.get_value(t) == updated.get_value(t));
                            }
                        }
                        assert(prior.get_value(source) == Some(current));
                        let singleton = ISet::empty().insert(current);
                        assert(unissued(next).union(singleton) =~= unissued(current));
                        IdentityLedger::<Label>::split_unpublished(unissued(next), singleton);
                        let tracked (available, issued) = state.1.1.extract().split(
                            IdentityLedger::unpublished(unissued(next)),
                            IdentityLedger::unpublished(singleton),
                        );
                        state.1.1 = available;
                        receipt = Some(AllocationReceipt { issued, identity: current });
                        state.1.0 = Ghost(source + 1);
                    } else {
                        assert(prior.get_value(change.load_timestamp) == Some(outcome.unwrap_err()));
                    }
                }
            });
            match result {
                Ok(_) => return (Some(current), Tracked(receipt)),
                Err(observed) => current = observed,
            }
        }
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl<Label> IdentityAllocator<Label> {
    pub(super) fn allocate(&self) -> u64 {
        self.try_allocate()
            .expect("flow control identities exhausted")
    }
}

#[verus_verify]
#[verus_spec(next =>
    ensures
        next.is_none() <==> current == u64::MAX,
        next.is_some() ==> next.unwrap() as int == current as int + 1,
)]
pub(super) fn successor(current: u64) -> Option<u64> {
    current.checked_add(1)
}
