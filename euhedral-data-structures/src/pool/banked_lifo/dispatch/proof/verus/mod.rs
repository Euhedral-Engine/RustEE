// verus: proven
//! A slot carries the same three exclusive rights through bitmap and head operations.

use crate::pool::banked_lifo::cohort_detach::{CohortDetach, returning_actors};
use crate::pool::banked_lifo::cohort_push::{PushAttempt, PushHistory};
use crate::pool::banked_lifo::cohort_remove::CohortPop;
use crate::pool::banked_lifo::trusted::slot_actors::{HeadActors, actors_accounted};
use crate::pool::banked_lifo::trusted::tags::{
    CohortReady, LatestSample, MarkObservation, TaggedMutation,
};
use crate::pool::banked_lifo::trusted::{
    ActorPhase, LinkDirectory, LinkOwner, RawActorRight, SlotActor, SlotActorCatalog, owns_write,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

pub(in crate::pool) mod attachment;
pub(in crate::pool) mod progress;

verus! {

pub(in crate::pool) type ReadyOnRollover = Option<CohortReady>;
pub(in crate::pool) type SlotCustody = (LinkOwner, SlotActor, RawActorRight);
pub(in crate::pool) type TaggedStep = (Option<TaggedMutation>, Option<LatestSample>, Option<MarkObservation>);

pub(in crate::pool::banked_lifo::dispatch) ghost struct CohortPublication<'a> {
    pub(in crate::pool::banked_lifo::dispatch) word: u64,
    pub(in crate::pool::banked_lifo::dispatch) ready: CohortReady,
    pub(in crate::pool::banked_lifo::dispatch) entered: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) input: SlotCustody,
    pub(in crate::pool::banked_lifo::dispatch) retries: PushHistory<'a>,
    pub(in crate::pool::banked_lifo::dispatch) before: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) held: SlotCustody,
    pub(in crate::pool::banked_lifo::dispatch) installed: PushAttempt<'a>,
}

/// The tagged selector either published the link or handed the same reservation
/// to the cohort. Both cases retain their tagged retries.
pub(in crate::pool) ghost struct Pushed<'a> {
    pub(in crate::pool::banked_lifo::dispatch) route: crate::pool::banked_lifo::banks::turns::Trace,
    pub(in crate::pool::banked_lifo::dispatch) tagged: TaggedStep,
    pub(in crate::pool::banked_lifo::dispatch) checked: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) fallback: Option<CohortPublication<'a>>,
}

pub(in crate::pool::banked_lifo::dispatch) ghost struct CohortPopFallback {
    pub(in crate::pool::banked_lifo::dispatch) word: u64,
    pub(in crate::pool::banked_lifo::dispatch) ready: CohortReady,
    pub(in crate::pool::banked_lifo::dispatch) entered: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) outcome: CohortPop,
}

/// The tagged selector either resolved the pop directly or rolled over into the cohort.
pub(in crate::pool) ghost struct Popped {
    pub(in crate::pool::banked_lifo::dispatch) readers: crate::pool::banked_lifo::banks::counts::ReaderHistory,
    pub(in crate::pool::banked_lifo::dispatch) tagged: TaggedStep,
    pub(in crate::pool::banked_lifo::dispatch) checked: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) fallback: Option<CohortPopFallback>,
}

pub(in crate::pool::banked_lifo::dispatch) ghost struct CohortDetachFallback {
    pub(in crate::pool::banked_lifo::dispatch) word: u64,
    pub(in crate::pool::banked_lifo::dispatch) ready: CohortReady,
    pub(in crate::pool::banked_lifo::dispatch) entered: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) outcome: CohortDetach,
}

/// The tagged selector either detached the stack directly or rolled over into the cohort.
pub(in crate::pool) ghost struct Detached {
    pub(in crate::pool::banked_lifo::dispatch) route: crate::pool::banked_lifo::banks::turns::Trace,
    pub(in crate::pool::banked_lifo::dispatch) tagged: TaggedStep,
    pub(in crate::pool::banked_lifo::dispatch) checked: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) fallback: Option<CohortDetachFallback>,
}

pub(in crate::pool::banked_lifo::dispatch) proof fn checkout_detached_actors(
    tracked catalog: &SlotActorCatalog,
    order: Seq<u32>,
    tracked actors: HeadActors,
    head_ordinal: nat,
    history_id: InstanceId,
    revision: nat,
) -> (tracked returning: Map<nat, (SlotActor, RawActorRight)>)
    requires
        order.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < catalog.capacity(),
        actors.dom().len() == order.len(),
        actors_accounted(
            catalog.id(), catalog.capacity(),
            ActorPhase::Detached(head_ordinal, history_id, revision), actors,
        ),
    ensures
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
        let tracked checked = catalog.take_detached(
            id, head_ordinal, history_id, revision, slot, actor, &raw,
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
        let tracked mut returned = checkout_detached_actors(
            catalog, rest, actors, head_ordinal, history_id, revision,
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

pub(in crate::pool) open spec fn slot_custody(
    owner: SlotCustody, directory: LinkDirectory, catalog: InstanceId, slot: nat, phase: ActorPhase,
    view: ThreadView,
) -> bool {
    &&& owns_write(directory, slot, owner.0, view)
    &&& owner.1.instance_id() == catalog
    &&& owner.1.value() == phase
    &&& owner.2.instance_id() == catalog
    &&& owner.2.key() == owner.1.key()
    &&& owner.2.value().is_none()
}

} // verus!
