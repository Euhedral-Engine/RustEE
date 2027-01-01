// verus: proven
//! Evidence passed between pool admission, dispatch and shutdown.

use super::*;
use vstd::invariant::OpenInvariantCredit;

verus! {

pub type Session<T> = MpLiveSession<T, TaggedSlot<T>>;
pub type Offer<T> = MpOfferReceipt<T, TaggedSlot<T>>;
pub type Submission<T> = (Ghost<Admission>, Ghost<Option<(Write, Posted, Wake)>>, Tracked<Option<Offer<T>>>, Tracked<Credit>);
pub type Start<T> = (Initial, Session<T>, MpCycleBudget, MpCycleObserver, ViewSeen);
pub type Handoff = (ReleasedMessage, Ghost<Event>);
pub type Transfer<T> = (MpRead<T, TaggedSlot<T>>, Option<MpDequeue<T, TaggedSlot<T>>>, Option<Observation>, Handoff);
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
pub type Retry = (Posted, Mark, Event);
pub type Attempt = (Event, Option<(Retry, Mark)>);
pub type Idle = (signals::Sample, Option<(Mark, gate::Sample, signals::Sample, Mark)>);
#[verifier::reject_recursive_types(T)]
pub ghost struct Step<'a, T> {
    pub attempt: Attempt,
    pub acquired_at: ThreadView,
    pub guard: Option<ClaimGuard<'a, Reader<T>>>,
    pub poll: Option<(PollOutcome<T>, Poll<T>, ThreadView)>,
    pub idle: Option<Idle>,
    pub exit: Option<Wake>,
}


broadcast use group_thread_view_axioms;

impl<T,H> Shared<T,H> {
    pub open spec fn acquired(&self, g: ClaimGuard<'_, Reader<T>>, view: ThreadView) -> bool {
        &&& g.cell() == &self.jobs_consumer && g.active() && g.ready(view)
        &&& g.previous_release().is_none() == (g.claim_timestamp() == self.jobs_consumer.local_edit() + 1)
        &&& g.published() ==> view.contains(g.publication_view())
            && self.jobs_consumer.valid_at(*g.payload_value(), g.publication_view())
    }

    pub open spec fn released(&self, h: Handoff) -> bool {
        &&& self.jobs_consumer.witnesses_release(h.0, h.1@)
        &&& self.jobs_consumer.local_edit() < h.0.element().stamp
        &&& h.0.element().published
        &&& h.0.element().view.contains(h.0.element().publication_view)
    }

    pub open spec fn preceded_by(&self, g: ClaimGuard<'_, Reader<T>>, previous: Option<Handoff>) -> bool {
        match previous {
            None => g.claim_timestamp() == self.jobs_consumer.local_edit() + 1,
            Some(h) => self.released(h) && h.0.element().stamp + 1 == g.claim_timestamp(),
        }
    }

    /// The initial publication or the immediately preceding release carries the reader.
    pub proof fn attach(&self, tracked credit: OpenInvariantCredit,
        tracked guard: &ClaimGuard<'_, Reader<T>>, view: ThreadView, tracked previous: Option<Handoff>)
        requires self.ready(), self.acquired(*guard, view), self.preceded_by(*guard, previous),
        ensures guard.published(), guard.payload_value().mp_attached_at(view),
            forall|s: Session<T>| #[trigger] self.paired(s) ==> s.matches_consumer(guard.payload_value()),
            previous matches Some(h) ==> guard.previous_release() == Some(h.0.element())
                && view.contains(h.0.element().publication_view),
        opens_invariants any
    {
        if let Some((message, write)) = previous {
            guard.acquire_includes_release(credit, &message, write@);
        }
        let ghost session = choose|s: Session<T>| self.paired(s);
        assert(self.jobs_consumer.valid_at(*guard.payload_value(), guard.publication_view()));
        guard.payload_value().mp_attached_later(guard.publication_view(), view);
    }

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
    pub proof fn after_lost_retry<F: Fn(&H)>(tracked &self, tracked credit: OpenInvariantCredit,
        slot: &WorkerSlot<H>, tracked posted: &Observation,
        retry: Retry, holder: ClaimGuard<'_, Reader<T>>, notify: F, poll: Poll<T>,
        tracked transfer: &Transfer<T>, task: T, end: ThreadView, busy_at: nat, released_at: nat)
        requires
            self.retry_attempt(slot, None, retry),
            self.needs_poll.observed(*posted, retry.0.2.load_timestamp + 1, true),
            self.polled(holder, notify, poll, *transfer, PollOutcome::Task(task), end),
            poll.recheck.is_some(),
            retry.2.kind() == (EventKind::FailedCas {
                location: self.jobs_consumer.location(), source: busy_at,
            }),
            poll.release.kind() == (EventKind::Write {
                location: self.jobs_consumer.location(), timestamp: released_at, seq_cst: false,
            }),
            busy_at < released_at,
        ensures
            retry.0.2.load_timestamp + 1 <= poll.recheck.unwrap().2,
            poll.recheck.unwrap().3 ==> poll.wake.is_some(),
            !poll.recheck.unwrap().3 ==> retry.0.2.load_timestamp + 1 < poll.recheck.unwrap().2,
        opens_invariants any
    {
        let recheck = poll.recheck.unwrap();
        recheck_after_publication(retry.0.0, retry.2, poll.release, poll.fence, recheck.0,
            self.needs_poll.loc(), self.jobs_consumer.location(), retry.0.2.load_timestamp + 1,
            busy_at, released_at, recheck.2);
        if recheck.2 == retry.0.2.load_timestamp + 1 {
            self.needs_poll.agree(credit, posted,
                transfer.2.tracked_borrow(), recheck.2, true, recheck.3);
        }
    }
}

} // verus!
