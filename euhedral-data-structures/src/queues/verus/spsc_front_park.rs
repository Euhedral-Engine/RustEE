// verus: proven
//! Parked unwrapped front item custody (namespace 24) shared by bounded and growing SPSC queues.

use crate::queues::consumer_reader::{FrontClaim, PhysicalReader, ReaderProgress};
use crate::queues::verus::bounded_physical::PhysicalInvariant;
use crate::queues::verus::bounded_physical::live::{park_front_live_spsc, unpark_front_live_spsc};
use crate::queues::verus::front_history::FrontMessage;
use crate::queues::verus::growing_spsc::{spsc_bounded, spsc_into_bounded};
use crate::queues::verus::publication_registry::ClaimedPublication;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{
    Objective, ThreadView, ViewAt, ViewSeen, group_thread_view_axioms,
};
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_thread_view_axioms;

/// Disjoint invariant namespace for consumer front/cursor parking (matches `consumer_park_namespace`).
pub(in crate::queues) open spec fn spsc_front_park_namespace() -> int {
    24
}

/// Unwrapped readable front payload and FIFO claim parked across a consumer role handback.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(Rec)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct ParkedFrontEntry<R, Rec, W> {
    pub tracked readable: R,
    pub tracked claim: ClaimedPublication<Rec, W>,
    pub ghost point: AtomicPointsTo<W>,
    pub ghost message: FrontMessage<W>,
    pub ghost ticket: int,
    pub ghost index: usize,
    pub ghost empty_stamp: nat,
    pub ghost was_republished: bool,
    pub ghost seen: ThreadView,
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(Rec)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) ghost struct BoundedFrontParkKey<R, Rec, W> {
    pub park_token: Loc,
    pub entry_valid: spec_fn(FrontClaim, ThreadView, ParkedFrontEntry<R, Rec, W>) -> bool,
}

pub(in crate::queues) type BoundedFrontParkState<R, Rec, W> = (
    GhostVarAuth<Option<(ThreadView, (int, FrontClaim))>>,
    Option<ViewAt<ParkedFrontEntry<R, Rec, W>>>,
);

pub struct BoundedFrontParkPred;

impl<R, Rec, W> InvariantPredicate<BoundedFrontParkKey<R, Rec, W>, BoundedFrontParkState<R, Rec, W>>
    for BoundedFrontParkPred
{
    closed spec fn inv(
        key: BoundedFrontParkKey<R, Rec, W>,
        state: BoundedFrontParkState<R, Rec, W>,
    ) -> bool {
        let (auth, parked) = state;
        &&& auth.id() == key.park_token
        &&& auth@.is_some() == parked.is_some()
        &&& parked matches Some(wrapped) ==> {
            &&& auth@ matches Some((pv, (t, fc)))
            &&& pv == wrapped.thread_view()
            &&& wrapped.value().ticket == t
            &&& (key.entry_valid)(fc, pv, wrapped.value())
        }
    }
}

pub(in crate::queues) type BoundedFrontPark<R, Rec, W> = ObjectiveInvariant<
    BoundedFrontParkKey<R, Rec, W>,
    BoundedFrontParkState<R, Rec, W>,
    BoundedFrontParkPred,
>;

pub(in crate::queues) proof fn new_bounded_front_park<R, Rec, W>(
    tracked auth: GhostVarAuth<Option<(ThreadView, (int, FrontClaim))>>,
    entry_valid: spec_fn(FrontClaim, ThreadView, ParkedFrontEntry<R, Rec, W>) -> bool,
) -> (tracked park: BoundedFrontPark<R, Rec, W>)
    requires auth@.is_none(),
    ensures
        park.namespace() == spsc_front_park_namespace(),
        park.constant().park_token == auth.id(),
        park.constant().entry_valid == entry_valid,
{
    let ghost key = BoundedFrontParkKey { park_token: auth.id(), entry_valid };
    BoundedFrontPark::new(key, (auth, None), spsc_front_park_namespace())
}

/// Parks a claimed bounded front entry (opens ns 24 outer -> ns 3 inner), leaving
/// `reader@.at_published_head()` true with `front_parked == true`.
pub(in crate::queues) proof fn park_bounded_front<R, Rec: Objective, E: Objective, W>(
    tracked park: &BoundedFrontPark<R, Rec, W>,
    tracked shared: &PhysicalInvariant<Rec, E, W>,
    tracked reader: &mut PhysicalReader,
    tracked entry: ParkedFrontEntry<R, Rec, W>,
    tracked view: &mut ViewSeen,
    tracked park_credit: OpenInvariantCredit,
    tracked shared_credit: OpenInvariantCredit,
)
    requires
        shared.is_bounded(),
        park.namespace() != shared.namespace(),
        park.constant().park_token == shared.constant().front_park,
        old(reader).id() == shared.constant().reader,
        old(reader)@.claimed(),
        !old(reader)@.loaned(),
        !old(reader)@.taken,
        !old(reader)@.parked,
        !old(reader)@.front_parked,
        old(reader)@.ticket == old(reader)@.published + 1,
        entry.ticket == old(reader)@.published,
        old(view)@.contains(old(reader)@.seen),
        forall |v: ThreadView| #[trigger] v.contains(old(view)@) ==>
            (park.constant().entry_valid)(old(reader)@.claim.unwrap(), v, entry),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published,
            claim: None,
            front_parked: true,
            seen: final(view)@,
            ..old(reader)@
        }),
        final(reader)@.at_published_head(),
        final(view)@.contains(old(view)@),
    opens_invariants [park.namespace(), shared.namespace()]
{
    let ghost before = view@;
    let tracked (wrapped, next_seen) = ViewAt::new_incl(entry, *view);
    *view = next_seen;
    ThreadView::contains_trans(next_seen@, before, reader@.seen);
    assert((park.constant().entry_valid)(reader@.claim.unwrap(), next_seen@, wrapped.value()));
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        open_atomic_invariant_in_proof!(shared_credit => shared.objective().inner() => spsc => {
            let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
            let tracked next = park_front_live_spsc(
                shared.constant(), live, reader, &mut auth, next_seen@,
            );
            spsc = spsc_bounded(shared.constant(), next);
        });
        assert(parked.is_none());
        state = (auth, Some(wrapped));
    });
}

/// Unparks a previously parked bounded front entry (opens ns 24 outer -> ns 3 inner), restoring
/// `reader@.claim` and `reader@.ticket == published + 1`.
pub(in crate::queues) proof fn unpark_bounded_front<R, Rec: Objective, E: Objective, W>(
    tracked park: &BoundedFrontPark<R, Rec, W>,
    tracked shared: &PhysicalInvariant<Rec, E, W>,
    tracked reader: &mut PhysicalReader,
    tracked view: ViewSeen,
    tracked park_credit: OpenInvariantCredit,
    tracked shared_credit: OpenInvariantCredit,
) -> (tracked entry: ParkedFrontEntry<R, Rec, W>)
    requires
        shared.is_bounded(),
        park.namespace() != shared.namespace(),
        park.constant().park_token == shared.constant().front_park,
        old(reader).id() == shared.constant().reader,
        old(reader)@.front_parked,
        old(reader)@.at_published_head(),
        !old(reader)@.parked,
        view@.contains(old(reader)@.seen),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@.claimed(),
        !final(reader)@.front_parked,
        !final(reader)@.loaned(),
        !final(reader)@.taken,
        !final(reader)@.parked,
        final(reader)@ == (ReaderProgress {
            ticket: old(reader)@.published + 1,
            claim: final(reader)@.claim,
            front_parked: false,
            seen: view@,
            ..old(reader)@
        }),
        entry.ticket == old(reader)@.published,
        exists |pv: ThreadView| #[trigger] view@.contains(pv)
            && (park.constant().entry_valid)(final(reader)@.claim.unwrap(), pv, entry),
    opens_invariants [park.namespace(), shared.namespace()]
{
    let tracked mut wrapped_opt: Option<ViewAt<ParkedFrontEntry<R, Rec, W>>> = None;
    open_atomic_invariant_in_proof!(park_credit => park.inner() => state => {
        let tracked (mut auth, parked) = state;
        open_atomic_invariant_in_proof!(shared_credit => shared.objective().inner() => spsc => {
            let tracked live = spsc_into_bounded(spsc, shared.spsc_key());
            let tracked next = unpark_front_live_spsc(
                shared.constant(), live, reader, &mut auth, view@,
            );
            spsc = spsc_bounded(shared.constant(), next);
        });
        wrapped_opt = parked;
        state = (auth, None);
    });
    let tracked wrapped = wrapped_opt.tracked_unwrap();
    let ghost pv = wrapped.thread_view();
    assert(view@.contains(pv));
    wrapped.into_inner(view)
}

} // verus!
