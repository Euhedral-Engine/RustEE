// verus: proven
//! Generic generation-indexed handoff table atomically coupled to `GrowingSpscParts` at `LINK`.

use super::super::front_history::FrontMessage;
use super::super::growing_physical::loan::Released;
use super::super::growing_physical::tickets::TicketInstance;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{Objective, ThreadView};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

/// Per-generation metadata shared between `GrowingSpscParts` and `HandoffTableInvariant`.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub ghost struct HandoffMeta<R, E, V> {
    pub position: int,
    pub link_stamp: nat,
    pub link_word: V,
    pub link_view: ThreadView,
    pub link_cell: CellId,
    pub old_share_id: Loc,
    pub old_marker_claim: Loc,
    pub next_first: int,
    pub next_initial: ThreadView,
    pub next_cells: Seq<CellId>,
    pub next_vacant: spec_fn(usize, E, ThreadView) -> bool,
    pub next_records: spec_fn(usize, Option<R>, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    pub next_link_records: spec_fn(usize, Option<R>, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    pub next_entry_bound: Loc,
    pub next_instance: TicketInstance,
    pub next_share_id: Loc,
    pub next_marker_claim: Loc,
}

/// Key for the generation-indexed handoff table invariant (namespace 20).
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(X)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub ghost struct HandoffTableKey<L, P, X, R, E, V> {
    pub meta_loc: Loc,
    pub entry_valid: spec_fn(nat, HandoffMeta<R, E, V>, X, P, Released<Frac<L>>) -> bool,
}

/// State held inside `HandoffTableInvariant`: authoritative generation metadata plus linear entries.
pub(in crate::queues) type HandoffTableState<L, P, X, R, E, V> = (
    GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    Map<nat, ((X, P), Released<Frac<L>>)>,
);

pub struct HandoffTablePred;

impl<L, P: Objective, X: Objective, R, E, V>
    InvariantPredicate<HandoffTableKey<L, P, X, R, E, V>, HandoffTableState<L, P, X, R, E, V>>
    for HandoffTablePred
{
    closed spec fn inv(
        key: HandoffTableKey<L, P, X, R, E, V>,
        state: HandoffTableState<L, P, X, R, E, V>,
    ) -> bool {
        let (meta_auth, entries) = state;
        &&& meta_auth.id() == key.meta_loc
        &&& entries.dom() == meta_auth@.dom()
        &&& forall |g: nat| #[trigger] entries.contains_key(g) ==> {
            let ((extra, pub_rec), old_share) = entries[g];
            (key.entry_valid)(g, meta_auth@[g], extra, pub_rec, old_share)
        }
    }
}

pub(in crate::queues) type HandoffTableInvariant<L, P, X, R, E, V> =
    ObjectiveInvariant<
        HandoffTableKey<L, P, X, R, E, V>,
        HandoffTableState<L, P, X, R, E, V>,
        HandoffTablePred,
    >;

pub(in crate::queues) proof fn open_handoff_table<L, P: Objective, X: Objective, R, E, V>(
    key: HandoffTableKey<L, P, X, R, E, V>,
    tracked state: HandoffTableState<L, P, X, R, E, V>,
) -> (tracked out: (
    GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    Map<nat, ((X, P), Released<Frac<L>>)>,
))
    requires HandoffTablePred::inv(key, state),
    ensures
        out.0.id() == key.meta_loc,
        out.1.dom() == out.0@.dom(),
        forall |g: nat| #[trigger] out.1.contains_key(g) ==> {
            let ((extra, pub_rec), old_share) = out.1[g];
            (key.entry_valid)(g, out.0@[g], extra, pub_rec, old_share)
        },
{
    state
}

pub(in crate::queues) proof fn close_handoff_table<L, P: Objective, X: Objective, R, E, V>(
    key: HandoffTableKey<L, P, X, R, E, V>,
    tracked meta_auth: GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    tracked entries: Map<nat, ((X, P), Released<Frac<L>>)>,
) -> (tracked state: HandoffTableState<L, P, X, R, E, V>)
    requires
        meta_auth.id() == key.meta_loc,
        entries.dom() == meta_auth@.dom(),
        forall |g: nat| #[trigger] entries.contains_key(g) ==> {
            let ((extra, pub_rec), old_share) = entries[g];
            (key.entry_valid)(g, meta_auth@[g], extra, pub_rec, old_share)
        },
    ensures HandoffTablePred::inv(key, state),
{
    (meta_auth, entries)
}

/// Creates an empty handoff table invariant and its matching `GhostVar` for `GrowingSpscParts`.
pub(in crate::queues) proof fn new_handoff_table<L, P: Objective, X: Objective, R, E, V>(
    entry_valid: spec_fn(nat, HandoffMeta<R, E, V>, X, P, Released<Frac<L>>) -> bool,
    ns: int,
) -> (tracked out: (
    HandoffTableInvariant<L, P, X, R, E, V>,
    vstd::resource::ghost_var::GhostVar<Map<nat, HandoffMeta<R, E, V>>>,
))
    ensures
        out.0.namespace() == ns,
        out.0.constant().meta_loc == out.1.id(),
        out.0.constant().entry_valid == entry_valid,
        out.1@ == Map::<nat, HandoffMeta<R, E, V>>::empty(),
{
    let tracked (meta_auth, meta_var) = GhostVarAuth::<Map<nat, HandoffMeta<R, E, V>>>::new(Map::empty());
    let ghost key = HandoffTableKey { meta_loc: meta_auth.id(), entry_valid };
    let tracked inv = HandoffTableInvariant::new(key, (meta_auth, Map::tracked_empty()), ns);
    (inv, meta_var)
}

/// Builds an empty `HandoffTableInvariant` from a pre-allocated `GhostVarAuth`.
pub(in crate::queues) proof fn make_empty_handoff_table<L, P: Objective, X: Objective, R, E, V>(
    tracked meta_auth: GhostVarAuth<Map<nat, HandoffMeta<R, E, V>>>,
    entry_valid: spec_fn(nat, HandoffMeta<R, E, V>, X, P, Released<Frac<L>>) -> bool,
    ns: int,
) -> (tracked inv: HandoffTableInvariant<L, P, X, R, E, V>)
    requires meta_auth@ == Map::<nat, HandoffMeta<R, E, V>>::empty(),
    ensures
        inv.namespace() == ns,
        inv.constant().meta_loc == meta_auth.id(),
        inv.constant().entry_valid == entry_valid,
{
    let ghost key = HandoffTableKey { meta_loc: meta_auth.id(), entry_valid };
    let tracked empty_entries = Map::tracked_empty();
    assert(empty_entries.dom() =~= meta_auth@.dom());
    HandoffTableInvariant::new(key, (meta_auth, empty_entries), ns)
}

} // verus!
