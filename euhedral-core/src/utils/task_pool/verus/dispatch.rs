// verus: proven
//! Evidence passed between pool admission, dispatch and shutdown.

use super::*;

verus! {

pub type Session<T> = MpLiveSession<T, TaggedSlot<T>>;
pub type Offer<T> = MpOfferReceipt<T, TaggedSlot<T>>;
pub type Submission<T> = (Ghost<Admission>, Ghost<Option<(Write, Posted, Wake)>>, Tracked<Option<Offer<T>>>, Tracked<Credit>);
pub type Start<T> = (Initial, Session<T>, MpCycleBudget, MpCycleObserver, ViewSeen);
pub type Transfer<T> = (MpRead<T, TaggedSlot<T>>, Option<MpDequeue<T, TaggedSlot<T>>>);
#[verifier::reject_recursive_types(T)]
pub ghost struct Poll<T> {
    pub cleared: Posted,
    pub before: ThreadView,
    pub after: ThreadView,
    pub reader: Reader<T>,
    pub state: Option<gate::Sample>,
    pub size: Option<(SizeObservation, ThreadView, ThreadView)>,
    pub chain: Option<Posted>,
    pub release: Event,
    pub fence: Event,
    pub recheck: Option<signals::Sample>,
    pub wake: Option<Wake>,
}
pub type Retry = (Posted, Mark, Event, Mark);
pub type Attempt = (Event, Option<Retry>);
pub type Idle = (signals::Sample, Option<(Mark, gate::Sample, signals::Sample, Mark)>);
#[verifier::reject_recursive_types(T)]
pub ghost struct Step<'a, T> {
    pub attempt: Attempt,
    pub guard: Option<ClaimGuard<'a, Reader<T>>>,
    pub poll: Option<PollOutcome<T>>,
    pub idle: Option<Idle>,
    pub exit: Option<Wake>,
}

} // verus!
