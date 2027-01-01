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


broadcast use group_thread_view_axioms;

impl<T,H> Shared<T,H> {
    /// Combine the initial queue and gate views and allocate the first submission right.
    pub proof fn prepare(&self, tracked live: Initial, tracked observer_view: ViewSeen,
        session: &Session<T>, observer: &MpCycleObserver, budget: &MpCycleBudget)
        -> (tracked first: (ViewSeen, Started, Credit, Credit))
        requires
            self.state.ready(live.1, live.0@), self.state.capacity(live.2, MASK as nat),
            self.queue(session, observer, budget, observer_view@),
        ensures
            self.state.ready(first.1, first.0@), self.state.token(first.2, false),
            self.state.capacity(first.3, (MASK - 1) as nat),
            self.queue(session, observer, budget, first.0@),
            first.0@.contains(live.0@), first.0@.contains(observer_view@),
    {
        let tracked view = live.0.join(observer_view);
        self.state.later(live.1, live.0@, view@);
        session.observer_ready_monotonic(observer, observer_view@, view@);
        assert(MASK > 0) by(bit_vector);
        let tracked (unit, rest) = self.state.split(live.2, MASK as nat);
        (view, live.1, unit, rest)
    }

    /// A contender that loses its retry publishes before the holder's post-fence recheck.
    /// The recheck can read a later signal, including a later worker's clear.
    pub proof fn after_lost_retry<P: Fn(), F: Fn(&H)>(&self, slot: &WorkerSlot<H>, park: P,
        attempt: Attempt, holder: ClaimGuard<'_, Reader<T>>, notify: F, poll: Poll<T>,
        transfer: Transfer<T>, task: T, end: ThreadView, busy_at: nat, released_at: nat)
        requires
            self.attempted(slot, park, None, true, attempt),
            self.polled(holder, notify, poll, transfer, PollOutcome::Task(task), end),
            poll.recheck.is_some(),
            attempt.1.unwrap().2.kind() == (EventKind::FailedCas {
                location: self.jobs_consumer.location(), source: busy_at,
            }),
            poll.release.kind() == (EventKind::Write {
                location: self.jobs_consumer.location(), timestamp: released_at, seq_cst: false,
            }),
            busy_at < released_at,
        ensures
            attempt.1.unwrap().0.2.load_timestamp + 1 <= poll.recheck.unwrap().2,
            poll.recheck.unwrap().3 ==> poll.wake.is_some(),
            poll.recheck.unwrap().1.get_value(attempt.1.unwrap().0.2.load_timestamp + 1) == Some(true)
                && !poll.recheck.unwrap().3 ==>
                    attempt.1.unwrap().0.2.load_timestamp + 1 < poll.recheck.unwrap().2,
    {
        let retry = attempt.1.unwrap();
        let recheck = poll.recheck.unwrap();
        recheck_after_publication(retry.0.0, retry.2, poll.release, poll.fence, recheck.0,
            self.needs_poll.loc(), self.jobs_consumer.location(), retry.0.2.load_timestamp + 1,
            busy_at, released_at, recheck.2);
    }
}

} // verus!
