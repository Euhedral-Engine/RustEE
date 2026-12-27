// verus: proven
//! The marker right of an active chunk, shared between allocation and retirement.
//!
//! One invariant per chunk holds the marker's right from the chunk's registration until its
//! retirement. The producer keeps an [`ActiveClaim`] while the chunk is the one it writes to; it
//! releases the claim before publishing LINK. The consumer keeps an [`EntrySeen`], the view it had at
//! its last change of the right, and may retire the chunk only once the claim is released.

use crate::queues::sp_access::verus::{EntryParts, EntryRight, HeadFloor};
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_thread_view_axioms;

/// The marker activation and the two ghost variables that tie the threads' tokens to the invariant.
pub(in crate::queues) ghost struct MarkerKey {
    pub activation: (CellId, nat),
    pub claim: Loc,
    pub seen: Loc,
    pub head: CellId,
    pub bound: Option<(Loc, ThreadView, int, bool)>,
}

impl MarkerKey {
    pub(in crate::queues) open spec fn bound_loc(self) -> Option<Loc> {
        match self.bound {
            Some((loc, _, _, _)) => Some(loc),
            None => None,
        }
    }

    pub(in crate::queues) open spec fn bound_reset_seen(self) -> ThreadView
        recommends self.bound.is_some(),
    {
        self.bound.unwrap().1
    }

    pub(in crate::queues) open spec fn bound_start(self) -> int
        recommends self.bound.is_some(),
    {
        self.bound.unwrap().2
    }

    pub(in crate::queues) open spec fn bound_initial_entered(self) -> bool
        recommends self.bound.is_some(),
    {
        self.bound.unwrap().3
    }
}

/// The right (until retirement) and the authority over both tokens. `claim` is 0 while the producer
/// holds the chunk as its active one, 1 once it released it at the link, 2 after retirement.
/// `seen` carries `(view, retired, published)` so the consumer's `EntrySeen` token proves the marker
/// is neither retired nor yet published when entering a successor chunk.
pub(in crate::queues) type MarkerStateInner = (
    Option<EntryParts>,
    ((GhostVarAuth<int>, GhostVarAuth<(ThreadView, bool, bool)>), Option<GhostVar<Option<HeadFloor>>>),
);

pub(in crate::queues) type MarkerState = Option<MarkerStateInner>;

pub(in crate::queues) struct MarkerHeld {}

impl InvariantPredicate<MarkerKey, MarkerState> for MarkerHeld {
    closed spec fn inv(key: MarkerKey, state: MarkerState) -> bool {
        state matches Some(inner) && {
            let (right, ((claim, seen), bound)) = inner;
            &&& claim.id() == key.claim
            &&& seen.id() == key.seen
            &&& bound.is_some() == key.bound.is_some()
            &&& bound matches Some(var) ==> var.id() == key.bound.unwrap().0
            &&& claim@ == 0 || claim@ == 1 || claim@ == 2
            &&& (claim@ == 2) <==> seen@.1
            &&& claim@ != 2 ==> right.is_some()
            &&& right matches Some(parts) ==> {
                let right = EntryRight::of_parts(parts);
                &&& right.valid()
                &&& right.activation() == key.activation
                &&& right.owner().is_none() || right.owner() == Some(key.head)
                &&& seen@.0.contains(right.reset_seen())
                &&& sees_latest(right.word(), seen@.0, right.latest())
                &&& right.entry().is_some() == seen@.2
                &&& (key.bound matches Some((_, reset_seen, start, initial_entered)) ==> {
                    &&& right.owner() == Some(key.head)
                    &&& right.reset_seen() == reset_seen
                    &&& right.start() == start
                    &&& right.initial_entered() == initial_entered
                })
                &&& (match (bound, right.entry()) { (Some(var), Some(w)) => var@ == Some(w.floor), _ => true })
            }
        }
    }
}

pub(in crate::queues) struct MarkerOptHeld {}

impl InvariantPredicate<Option<MarkerKey>, MarkerState> for MarkerOptHeld {
    open spec fn inv(key: Option<MarkerKey>, state: MarkerState) -> bool {
        match key {
            Some(k) => MarkerHeld::inv(k, state),
            None => state.is_none(),
        }
    }
}

pub(in crate::queues) type MarkerOptInv =
    ObjectiveInvariant<Option<MarkerKey>, MarkerState, MarkerOptHeld>;

pub(in crate::queues) tracked struct MarkerInvariant {
    tracked inv: MarkerOptInv,
}

impl MarkerInvariant {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.inv.constant().is_some()
    }

    pub(in crate::queues) closed spec fn constant(&self) -> MarkerKey {
        self.inv.constant().unwrap()
    }

    pub(in crate::queues) closed spec fn namespace(&self) -> int {
        self.inv.namespace()
    }

    pub(in crate::queues) proof fn new(
        key: MarkerKey,
        tracked state: MarkerState,
        ns: int,
    ) -> (tracked out: Self)
        requires MarkerHeld::inv(key, state),
        ensures out.constant() == key, out.namespace() == ns,
    {
        Self { inv: ObjectiveInvariant::new(Some(key), state, ns) }
    }

    pub(in crate::queues) proof fn objective(tracked &self) -> (tracked inv: &MarkerOptInv)
        ensures inv.constant() == Some(self.constant()), inv.namespace() == self.namespace(),
    {
        use_type_invariant(self);
        &self.inv
    }
}

pub(in crate::queues) proof fn inactive_marker_inv(ns: int) -> (tracked inv: MarkerOptInv)
    ensures
        inv.constant().is_none(),
        inv.namespace() == ns,
{
    ObjectiveInvariant::new(None, None, ns)
}

/// The producer's claim on the chunk's marker: the chunk is its active one and not yet linked past.
pub(in crate::queues) tracked struct ActiveClaim {
    held: GhostVar<int>,
}

/// The producer's release of the claim, handed to the consumer with the link.
pub(in crate::queues) tracked struct ReleasedClaim {
    held: GhostVar<int>,
}

/// The consumer's view at its last change of the marker's right.
pub(in crate::queues) tracked struct EntrySeen {
    seen: GhostVar<(ThreadView, bool, bool)>,
}

impl ActiveClaim {
    pub(in crate::queues) closed spec fn of(self, marker: MarkerInvariant) -> bool {
        &&& self.held.id() == marker.constant().claim
        &&& self.held@ == 0
    }
}

impl ReleasedClaim {
    pub(in crate::queues) closed spec fn of(self, marker: MarkerInvariant) -> bool {
        &&& self.held.id() == marker.constant().claim
        &&& self.held@ == 1
    }

    pub(in crate::queues) closed spec fn claim_id(self) -> Loc {
        self.held.id()
    }

    pub(in crate::queues) closed spec fn is_released(self) -> bool {
        self.held@ == 1
    }

    pub(in crate::queues) proof fn expose_of(self, marker: MarkerInvariant)
        requires self.of(marker),
        ensures self.claim_id() == marker.constant().claim, self.is_released(),
    {}

    pub(in crate::queues) proof fn of_from_id(self, marker: MarkerInvariant)
        requires self.claim_id() == marker.constant().claim, self.is_released(),
        ensures self.of(marker),
    {}
}

impl EntrySeen {
    pub(in crate::queues) closed spec fn of(self, marker: MarkerInvariant) -> bool {
        self.seen.id() == marker.constant().seen && !self.seen@.1
    }

    pub(in crate::queues) closed spec fn view(self) -> ThreadView {
        self.seen@.0
    }

    pub(in crate::queues) closed spec fn published(self) -> bool {
        self.seen@.2
    }

    pub(in crate::queues) closed spec fn var_id(self) -> Loc {
        self.seen.id()
    }

    pub(in crate::queues) closed spec fn raw_state(self) -> (ThreadView, bool, bool) {
        self.seen@
    }
}

/// A chunk's marker right enters a new invariant, seen by `view`.
pub(in crate::queues) proof fn register(tracked right: EntryRight, view: ThreadView, head: CellId, ns: int)
    -> (tracked out: (MarkerInvariant, ActiveClaim, EntrySeen))
    requires
        right.valid(), right.owner().is_none() || right.owner() == Some(head),
        view.contains(right.reset_seen()), sees_latest(right.word(), view, right.latest()),
    ensures
        out.0.constant().activation == right.activation(), out.0.constant().head == head,
        out.0.namespace() == ns,
        out.1.of(out.0), out.2.of(out.0), out.2@ == view, out.2.published() == right.entry().is_some(),
{
    let tracked (claim_auth, claim) = GhostVarAuth::<int>::new(0);
    let tracked (seen_auth, seen) = GhostVarAuth::<(ThreadView, bool, bool)>::new((view, false, right.entry().is_some()));
    let ghost key = MarkerKey { activation: right.activation(), claim: claim_auth.id(), seen: seen_auth.id(), head, bound: None };
    let tracked parts = right.into_parts();
    let tracked state = Some((Some(parts), ((claim_auth, seen_auth), None)));
    let tracked marker = MarkerInvariant::new(key, state, ns);
    (marker, ActiveClaim { held: claim }, EntrySeen { seen })
}

/// Registers a chunk's marker right with an entry-floor witness coupled to the queue protocol.
pub(in crate::queues) proof fn register_bound(
    tracked right: EntryRight, view: ThreadView, head: CellId, ns: int,
) -> (tracked out: (MarkerInvariant, ActiveClaim, EntrySeen, GhostVarAuth<Option<HeadFloor>>))
    requires
        right.valid(), right.entry().is_none(),
        right.owner() == Some(head),
        view.contains(right.reset_seen()), sees_latest(right.word(), view, right.latest()),
    ensures
        out.0.constant().activation == right.activation(), out.0.constant().head == head,
        out.0.constant().bound == Some((out.3.id(), right.reset_seen(), right.start(), right.initial_entered())),
        out.0.constant().bound_loc() == Some(out.3.id()),
        out.0.constant().bound_reset_seen() == right.reset_seen(),
        out.0.constant().bound_start() == right.start(),
        out.0.constant().bound_initial_entered() == right.initial_entered(),
        out.0.namespace() == ns,
        out.1.of(out.0), out.2.of(out.0), out.2@ == view, !out.2.published(),
        out.3@.is_none(),
{
    let tracked (claim_auth, claim) = GhostVarAuth::<int>::new(0);
    let tracked (seen_auth, seen) = GhostVarAuth::<(ThreadView, bool, bool)>::new((view, false, false));
    let tracked (bound_auth, bound_var) = GhostVarAuth::<Option<HeadFloor>>::new(None);
    let ghost key = MarkerKey {
        activation: right.activation(), claim: claim_auth.id(), seen: seen_auth.id(), head,
        bound: Some((bound_auth.id(), right.reset_seen(), right.start(), right.initial_entered())),
    };
    let tracked parts = right.into_parts();
    let tracked state = Some((Some(parts), ((claim_auth, seen_auth), Some(bound_var))));
    let tracked marker = MarkerInvariant::new(key, state, ns);
    (marker, ActiveClaim { held: claim }, EntrySeen { seen }, bound_auth)
}

/// Opens a bound marker's active right for a single read while keeping the producer's claim intact.
pub(in crate::queues) proof fn open_active_bound(
    tracked marker: &MarkerInvariant, tracked state: MarkerState, tracked claim: &ActiveClaim,
) -> (tracked out: (EntryRight, GhostVarAuth<int>, GhostVarAuth<(ThreadView, bool, bool)>, GhostVar<Option<HeadFloor>>))
    requires
        MarkerHeld::inv(marker.constant(), state),
        claim.of(*marker),
        marker.constant().bound.is_some(),
    ensures
        out.0.valid(), out.0.activation() == marker.constant().activation,
        out.0.owner() == Some(marker.constant().head),
        out.0.reset_seen() == marker.constant().bound_reset_seen(),
        out.0.start() == marker.constant().bound_start(),
        out.0.initial_entered() == marker.constant().bound_initial_entered(),
        out.1.id() == marker.constant().claim, out.1@ == 0,
        out.2.id() == marker.constant().seen, !out.2@.1,
        out.2@.2 == out.0.entry().is_some(),
        out.2@.0.contains(out.0.reset_seen()),
        sees_latest(out.0.word(), out.2@.0, out.0.latest()),
        out.3.id() == marker.constant().bound_loc().unwrap(),
        out.0.entry() matches Some(w) ==> out.3@ == Some(w.floor),
{
    let tracked (right, ((claim_auth, seen_auth), bound)) = state.tracked_unwrap();
    claim_auth.agree(&claim.held);
    let tracked bound_var = bound.tracked_unwrap();
    let tracked held = EntryRight::from_parts(right.tracked_unwrap());
    (held, claim_auth, seen_auth, bound_var)
}

/// Closes an active bound marker after a read-only observation of its right.
pub(in crate::queues) proof fn close_active_bound(
    key: MarkerKey, tracked right: EntryRight, tracked claim_auth: GhostVarAuth<int>,
    tracked seen_auth: GhostVarAuth<(ThreadView, bool, bool)>, tracked bound_var: GhostVar<Option<HeadFloor>>,
) -> (tracked state: MarkerState)
    requires
        right.valid(), right.activation() == key.activation,
        right.owner() == Some(key.head),
        claim_auth.id() == key.claim, claim_auth@ == 0,
        seen_auth.id() == key.seen, !seen_auth@.1,
        seen_auth@.2 == right.entry().is_some(),
        seen_auth@.0.contains(right.reset_seen()),
        sees_latest(right.word(), seen_auth@.0, right.latest()),
        key.bound == Some((bound_var.id(), right.reset_seen(), right.start(), right.initial_entered())),
        right.entry() matches Some(w) ==> bound_var@ == Some(w.floor),
    ensures MarkerHeld::inv(key, state),
{
    Some((Some(right.into_parts()), ((claim_auth, seen_auth), Some(bound_var))))
}

/// Opens a bound marker's right for consumer entry publication (Relaxed read or Release store `true`).
pub(in crate::queues) proof fn open_bound_for_publish(
    tracked marker: &MarkerInvariant, tracked state: MarkerState, tracked seen: &EntrySeen,
) -> (tracked out: (EntryRight, GhostVarAuth<int>, GhostVarAuth<(ThreadView, bool, bool)>, GhostVar<Option<HeadFloor>>))
    requires
        MarkerHeld::inv(marker.constant(), state),
        seen.of(*marker),
        marker.constant().bound.is_some(),
    ensures
        out.0.valid(), out.0.activation() == marker.constant().activation,
        out.0.owner() == Some(marker.constant().head),
        out.0.reset_seen() == marker.constant().bound_reset_seen(),
        out.0.start() == marker.constant().bound_start(),
        out.0.initial_entered() == marker.constant().bound_initial_entered(),
        out.0.entry().is_some() == seen.published(),
        out.1.id() == marker.constant().claim, out.1@ == 0 || out.1@ == 1,
        out.2.id() == marker.constant().seen, out.2@ == seen.raw_state(),
        seen.var_id() == marker.constant().seen, !seen.raw_state().1,
        out.2@.0 == seen@, !out.2@.1, out.2@.2 == seen.published(),
        out.2@.0.contains(out.0.reset_seen()),
        sees_latest(out.0.word(), out.2@.0, out.0.latest()),
        out.3.id() == marker.constant().bound_loc().unwrap(),
        out.0.entry() matches Some(w) ==> out.3@ == Some(w.floor),
{
    let tracked (right, ((claim_auth, seen_auth), bound)) = state.tracked_unwrap();
    seen_auth.agree(&seen.seen);
    let tracked bound_var = bound.tracked_unwrap();
    let tracked held = EntryRight::from_parts(right.tracked_unwrap());
    (held, claim_auth, seen_auth, bound_var)
}

/// Closes a bound marker after consumer entry publication, advancing `EntrySeen`.
pub(in crate::queues) proof fn close_bound_published(
    tracked marker: &MarkerInvariant,
    tracked right: EntryRight,
    tracked claim_auth: GhostVarAuth<int>,
    tracked mut seen_auth: GhostVarAuth<(ThreadView, bool, bool)>,
    tracked seen: &mut EntrySeen,
    tracked bound_var: GhostVar<Option<HeadFloor>>,
    after: ThreadView,
) -> (tracked state: MarkerState)
    requires
        right.valid(), right.activation() == marker.constant().activation,
        right.owner() == Some(marker.constant().head),
        claim_auth.id() == marker.constant().claim, claim_auth@ == 0 || claim_auth@ == 1,
        seen_auth.id() == marker.constant().seen, old(seen).var_id() == marker.constant().seen, !old(seen).raw_state().1,
        seen_auth@ == old(seen).raw_state(),
        after.contains(right.reset_seen()),
        sees_latest(right.word(), after, right.latest()),
        marker.constant().bound == Some((bound_var.id(), right.reset_seen(), right.start(), right.initial_entered())),
        right.entry() matches Some(w) ==> bound_var@ == Some(w.floor),
    ensures
        MarkerHeld::inv(marker.constant(), state),
        final(seen).of(*marker),
        final(seen).var_id() == old(seen).var_id(),
        final(seen)@ == after,
        !final(seen).raw_state().1,
        final(seen).published() == right.entry().is_some(),
{
    seen_auth.update(&mut seen.seen, (after, false, right.entry().is_some()));
    Some((Some(right.into_parts()), ((claim_auth, seen_auth), Some(bound_var))))
}

/// The right of another chunk that a thread holds is for a different word than an active chunk's.
pub(in crate::queues) proof fn distinct(
    tracked marker: &MarkerInvariant, tracked claim: &ActiveClaim, tracked other: &mut EntryRight,
    tracked credit: OpenInvariantCredit,
)
    requires claim.of(*marker),
    ensures
        *final(other) == *old(other),
        final(other).word().loc() != marker.constant().activation.0,
    opens_invariants [marker.namespace()]
{
    open_atomic_invariant_in_proof!(credit => marker.objective().inner() => state => {
        let tracked (right, ((mut claim_auth, seen), bound)) = state.tracked_unwrap();
        claim_auth.agree(&claim.held);
        let tracked held = EntryRight::from_parts(right.tracked_unwrap());
        other.separate(&held);
        state = Some((Some(held.into_parts()), ((claim_auth, seen), bound)));
    });
}

/// The producer links past the chunk: its claim is released.
pub(in crate::queues) proof fn release(tracked marker: &MarkerInvariant, tracked claim: ActiveClaim, tracked credit: OpenInvariantCredit)
    -> (tracked released: ReleasedClaim)
    requires claim.of(*marker),
    ensures released.of(*marker),
    opens_invariants [marker.namespace()]
{
    let tracked mut held = claim.held;
    open_atomic_invariant_in_proof!(credit => marker.objective().inner() => state => {
        let tracked (right, ((mut claim_auth, seen), bound)) = state.tracked_unwrap();
        claim_auth.agree(&held);
        claim_auth.update(&mut held, 1);
        state = Some((right, ((claim_auth, seen), bound)));
    });
    ReleasedClaim { held }
}

/// The consumer retires the chunk: it takes the right out, as its own view saw it last.
pub(in crate::queues) proof fn retire(
    tracked marker: &MarkerInvariant, tracked released: ReleasedClaim, tracked mut seen: EntrySeen, view: ThreadView,
    tracked credit: OpenInvariantCredit,
) -> (tracked right: EntryRight)
    requires released.of(*marker), seen.of(*marker), view.contains(seen@),
    ensures
        right.valid(), right.activation() == marker.constant().activation,
        right.owner().is_none() || right.owner() == Some(marker.constant().head),
        view.contains(right.reset_seen()), sees_latest(right.word(), view, right.latest()),
    opens_invariants [marker.namespace()]
{
    let tracked mut held = released.held;
    let tracked mut out;
    open_atomic_invariant_in_proof!(credit => marker.objective().inner() => state => {
        let tracked (right, ((mut claim_auth, mut seen_auth), bound)) = state.tracked_unwrap();
        claim_auth.agree(&held);
        seen_auth.agree(&seen.seen);
        let tracked taken = EntryRight::from_parts(right.tracked_unwrap());
        ThreadView::contains_trans(view, seen_auth@.0, taken.reset_seen());
        taken.word().get_timestamp_monotonic(view, seen_auth@.0);
        claim_auth.update(&mut held, 2);
        seen_auth.update(&mut seen.seen, (view, true, seen_auth@.2));
        out = taken;
        state = Some((None, ((claim_auth, seen_auth), bound)));
    });
    out
}

} // verus!
