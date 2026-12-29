// verus: proven
//! Proof state and actor-checkout lemmas for cohort drain.

use super::super::cohort_admission::proof::verus::system::{Admissions, Success};
use super::super::cohort_remove::CohortEmptySample;
use super::super::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, MemberId, MemberKey, SettledBacking,
};
use super::super::trusted::chain::OwnedChain;
use super::super::trusted::slot_actors::{HeadActors, actors_accounted};
use super::super::trusted::{ActorPhase, RawActorRight, SlotActor, SlotActorCatalog};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

verus! {

/// Every detached slot in `order` carries a returning actor and idle raw right.
pub(in crate::pool) open spec fn returning_actors(
    order: Seq<u32>, actors: Map<nat, (SlotActor, RawActorRight)>, catalog: InstanceId,
) -> bool {
    forall|slot: u32| #[trigger] order.contains(slot) ==> {
        &&& actors.dom().contains(slot as nat)
        &&& actors[slot as nat].0.instance_id() == catalog
        &&& actors[slot as nat].0.value() == ActorPhase::Returning(slot)
        &&& actors[slot as nat].1.instance_id() == catalog
        &&& actors[slot as nat].1.key() == actors[slot as nat].0.key()
        &&& actors[slot as nat].1.value().is_none()
    }
}

pub(super) tracked struct DetachAttempt {
    pub ghost admission_cas: Option<Success>,
    pub tracked loss: Option<super::super::cohort_admission::AdmissionLoss>,
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked chain: Option<OwnedChain>,
    pub tracked actors: Option<Map<nat, (SlotActor, RawActorRight)>>,
}

pub(in crate::pool::banked_lifo) tracked struct CohortDetach {
    pub ghost admissions: Admissions,
    pub tracked empty: Option<CohortEmptySample>,
    pub tracked chain: Option<OwnedChain>,
    pub tracked actors: Option<Map<nat, (SlotActor, RawActorRight)>>,
}

proof fn checkout_drain_actors_open(
    tracked registered: &mut BackingState,
    tracked catalog: &SlotActorCatalog,
    tracked settled: &SettledBacking,
    member: MemberKey,
    order: Seq<u32>,
    tracked actors: HeadActors,
) -> (tracked returning: Map<nat, (SlotActor, RawActorRight)>)
    requires
        BackingPred::well_formed(*old(registered), old(registered).0.id()),
        settled.instance_id() == old(registered).0.id(),
        settled.element() == member,
        member.member == MemberId::Drain,
        catalog.id() == old(registered).0.catalog(),
        order.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < catalog.capacity(),
        actors.dom().len() == order.len(),
        actors_accounted(catalog.id(), catalog.capacity(), ActorPhase::for_member(member), actors),
    ensures
        BackingPred::well_formed(*final(registered), old(registered).0.id()),
        final(registered).0 == old(registered).0,
        returning_actors(order, returning, catalog.id()),
    decreases order.len(),
{
    if order.len() == 0 {
        Map::tracked_empty()
    } else {
        let slot = order[0];
        let rest = order.drop_first();
        let tracked mut actors = actors;
        range_set_properties(0nat, catalog.capacity() as nat);
        assert(actors.dom().subset_of(Set::<nat>::range(0, catalog.capacity() as nat))) by {
            assert forall|id: nat| #[trigger] actors.dom().contains(id) implies
                Set::<nat>::range(0, catalog.capacity() as nat).contains(id) by {}
        };
        assert(!actors.dom().is_empty());
        let id = actors.dom().choose();
        let tracked (actor, raw) = actors.tracked_remove(id);
        let tracked checked = BackingPred::checkout_enrolled(
            registered, catalog, actor, settled, member, slot, None,
        );
        assert(rest.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < rest.len() && 0 <= b < rest.len() && a != b implies
                #[trigger] rest[a] != #[trigger] rest[b] by {
                assert(rest[a] == order[a + 1]);
                assert(rest[b] == order[b + 1]);
            }
        };
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] < catalog.capacity() by {
            assert(rest[i] == order[i + 1]);
        };
        let tracked mut returned = checkout_drain_actors_open(
            registered, catalog, settled, member, rest, actors,
        );
        let ghost before = returned;
        returned.tracked_insert(slot as nat, (checked, raw));
        assert forall|s: u32| #[trigger] order.contains(s) implies {
            &&& returned.dom().contains(s as nat)
            &&& returned[s as nat].0.instance_id() == catalog.id()
            &&& returned[s as nat].0.value() == ActorPhase::Returning(s)
            &&& returned[s as nat].1.instance_id() == catalog.id()
            &&& returned[s as nat].1.key() == returned[s as nat].0.key()
            &&& returned[s as nat].1.value().is_none()
        } by {
            if s != slot {
                let at = choose|at: int| 0 <= at < order.len() && order[at] == s;
                assert(at > 0);
                assert(rest[at - 1] == s);
                assert(rest.contains(s));
                assert(returned[s as nat] == before[s as nat]);
            }
        };
        returned
    }
}

pub(super) proof fn checkout_drain_actors(
    tracked credit: OpenInvariantCredit,
    tracked backing: &BackingInvariant,
    tracked catalog: &SlotActorCatalog,
    tracked settled: &SettledBacking,
    member: MemberKey,
    order: Seq<u32>,
    tracked actors: HeadActors,
) -> (tracked returning: Map<nat, (SlotActor, RawActorRight)>)
    requires
        backing.constant().2 == catalog.id(),
        settled.instance_id() == backing.constant().1,
        settled.element() == member,
        member.member == MemberId::Drain,
        order.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < catalog.capacity(),
        actors.dom().len() == order.len(),
        actors_accounted(catalog.id(), catalog.capacity(), ActorPhase::for_member(member), actors),
    ensures
        returning_actors(order, returning, catalog.id()),
    opens_invariants [backing.namespace()]
{
    let tracked returning;
    open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
        BackingPred::opened(backing.constant(), &registered);
        returning = checkout_drain_actors_open(&mut registered, catalog, settled, member, order, actors);
    });
    returning
}

} // verus!
