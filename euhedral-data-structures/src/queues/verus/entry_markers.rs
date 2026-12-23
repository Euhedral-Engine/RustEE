// verus: proven
//! The marker right of an active chunk, shared between allocation and retirement.
//!
//! One invariant per chunk holds the marker's right from the chunk's registration until its
//! retirement. The producer keeps an [`ActiveClaim`] while the chunk is the one it writes to; it
//! releases the claim before publishing LINK. The consumer keeps an [`EntrySeen`], the view it had at
//! its last change of the right, and may retire the chunk only once the claim is released.

use crate::queues::sp_access::verus::{EntryParts, EntryRight};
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
}

/// The right (until retirement) and the authority over both tokens. `claim` is 0 while the producer
/// holds the chunk as its active one, 1 once it released it at the link, 2 after retirement.
pub(in crate::queues) type MarkerState = (Option<EntryParts>, (GhostVarAuth<int>, GhostVarAuth<ThreadView>));

pub(in crate::queues) struct MarkerHeld {}

impl InvariantPredicate<MarkerKey, MarkerState> for MarkerHeld {
    closed spec fn inv(key: MarkerKey, state: MarkerState) -> bool {
        let (right, (claim, seen)) = state;
        &&& claim.id() == key.claim
        &&& seen.id() == key.seen
        &&& claim@ == 0 || claim@ == 1 || claim@ == 2
        &&& claim@ != 2 ==> right.is_some()
        &&& right matches Some(parts) ==> {
            let right = EntryRight::of_parts(parts);
            &&& right.valid()
            &&& right.activation() == key.activation
            &&& right.owner().is_none() || right.owner() == Some(key.head)
            &&& seen@.contains(right.reset_seen())
            &&& sees_latest(right.word(), seen@, right.latest())
        }
    }
}

pub(in crate::queues) type MarkerInvariant = ObjectiveInvariant<MarkerKey, MarkerState, MarkerHeld>;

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
    seen: GhostVar<ThreadView>,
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
}

impl EntrySeen {
    pub(in crate::queues) closed spec fn of(self, marker: MarkerInvariant) -> bool {
        self.seen.id() == marker.constant().seen
    }

    pub(in crate::queues) closed spec fn view(self) -> ThreadView {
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
        out.1.of(out.0), out.2.of(out.0), out.2@ == view,
{
    let tracked (claim_auth, claim) = GhostVarAuth::<int>::new(0);
    let tracked (seen_auth, seen) = GhostVarAuth::<ThreadView>::new(view);
    let ghost key = MarkerKey { activation: right.activation(), claim: claim_auth.id(), seen: seen_auth.id(), head };
    let tracked parts = right.into_parts();
    let tracked state = (Some(parts), (claim_auth, seen_auth));
    let tracked marker = MarkerInvariant::new(key, state, ns);
    (marker, ActiveClaim { held: claim }, EntrySeen { seen })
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
    open_atomic_invariant_in_proof!(credit => marker.inner() => state => {
        let tracked (right, (mut claim_auth, seen)) = state;
        claim_auth.agree(&claim.held);
        let tracked held = EntryRight::from_parts(right.tracked_unwrap());
        other.separate(&held);
        state = (Some(held.into_parts()), (claim_auth, seen));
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
    open_atomic_invariant_in_proof!(credit => marker.inner() => state => {
        let tracked (right, (mut claim_auth, seen)) = state;
        claim_auth.agree(&held);
        claim_auth.update(&mut held, 1);
        state = (right, (claim_auth, seen));
    });
    ReleasedClaim { held }
}

/// The consumer retires the chunk: it takes the right out, as its own view saw it last.
pub(in crate::queues) proof fn retire(
    tracked marker: &MarkerInvariant, tracked released: ReleasedClaim, tracked seen: &EntrySeen, view: ThreadView,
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
    open_atomic_invariant_in_proof!(credit => marker.inner() => state => {
        let tracked (right, (mut claim_auth, seen_auth)) = state;
        claim_auth.agree(&held);
        seen_auth.agree(&seen.seen);
        let tracked taken = EntryRight::from_parts(right.tracked_unwrap());
        ThreadView::contains_trans(view, seen_auth@, taken.reset_seen());
        taken.word().get_timestamp_monotonic(view, seen_auth@);
        claim_auth.update(&mut held, 2);
        out = taken;
        state = (None, (claim_auth, seen_auth));
    });
    out
}

} // verus!
