// verus: proven
#[cfg(verus_keep_ghost)]
use super::registrations::JoinReceipt;
use super::registrations::{MembershipObservation, Registrations};
use super::{DeadlineObservation, Loc, WaiterGuard, Waiters, remaining};
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

#[allow(dead_code, reason = "only the proof reads the observation")]
pub ghost struct ConditionObservation {
    satisfied: bool,
}

impl ConditionObservation {
    pub closed spec fn satisfied(&self) -> bool {
        self.satisfied
    }
}

pub(super) fn evaluate<F: FnMut() -> bool>(mut done: F) -> (after: (F, bool, Ghost<ConditionObservation>))
    requires done.requires(()),
    ensures
        after.0 == done,
        after.0.requires(()),
        done.ensures((), after.1),
        after.1 == after.2@.satisfied(),
{
    let satisfied = done();
    (done, satisfied, Ghost(ConditionObservation { satisfied }))
}

#[allow(dead_code, reason = "the registration event is tracked only in the proof")]
pub(super) tracked struct RegisteredAttempt {
    ghost owner: Waiters,
    ghost generation: Loc,
    ghost index: nat,
}

impl RegisteredAttempt {
    pub(super) closed spec fn owner(&self) -> Waiters {
        self.owner
    }

    pub(super) closed spec fn generation(&self) -> Loc {
        self.generation
    }

    pub(super) closed spec fn index(&self) -> nat {
        self.index
    }

    pub(super) proof fn from_join(joined: JoinReceipt, index: nat) -> (tracked result: Self)
        requires joined.owner().is_some(),
        ensures
            result.owner() == joined.owner().unwrap(),
            result.generation() == joined.entry().generation(),
            result.index() == index,
    {
        Self { owner: joined.owner().unwrap(), generation: joined.entry().generation(), index }
    }
}

#[allow(dead_code, reason = "the condition and clock events are tracked only in the proof")]
pub(super) tracked struct CheckedAttempt {
    tracked registration: RegisteredAttempt,
    ghost condition: ConditionObservation,
    ghost deadline: Option<DeadlineObservation>,
}

impl CheckedAttempt {
    pub(super) closed spec fn observation(&self) -> ConditionObservation {
        self.condition
    }

    pub(super) closed spec fn registration(&self) -> RegisteredAttempt {
        self.registration
    }

    pub(super) closed spec fn deadline_observation(&self) -> Option<DeadlineObservation> {
        self.deadline
    }
}

#[allow(dead_code, reason = "only the verifier consumes the park permission")]
pub(super) tracked struct ParkPermission {
    tracked checked: CheckedAttempt,
    tracked membership: Option<MembershipObservation>,
}

impl ParkPermission {
    pub(super) closed spec fn listed(&self) -> bool {
        self.membership.is_some() && self.membership.unwrap().listed()
    }

    pub(super) closed spec fn checked(&self) -> CheckedAttempt {
        self.checked
    }

    pub(super) closed spec fn observed_guard(&self, guard: &WaiterGuard<'_>) -> bool {
        self.membership.is_some()
            && self.membership.unwrap().owner() == *guard.waiters
            && guard.registration.is_some()
            && self.membership.unwrap().checked() == guard.registration.unwrap().entry
    }

    pub(super) closed spec fn for_guard(&self, guard: &WaiterGuard<'_>) -> bool {
        self.listed()
            && self.observed_guard(guard)
            && !self.checked.observation().satisfied()
            && self.checked.registration.owner == *guard.waiters
            && Some(self.checked.registration.generation) == guard.generation()
    }

    pub(super) closed spec fn index(&self) -> nat {
        self.checked.registration.index
    }

    pub(super) closed spec fn untimed(&self) -> bool {
        self.checked.deadline_observation().is_none()
    }

    pub(super) closed spec fn remaining(&self) -> Option<Duration> {
        match self.checked.deadline {
            Some(deadline) => deadline.remaining(),
            None => None,
        }
    }
}

pub(super) fn evaluate_registered<F: FnMut() -> bool>(
    done: F,
    Tracked(registration): Tracked<RegisteredAttempt>,
) -> (out: (F, bool, Ghost<ConditionObservation>, Tracked<CheckedAttempt>))
    requires done.requires(()),
    ensures
        out.0 == done,
        done.ensures((), out.1),
        out.2@.satisfied() == out.1,
        out.3@.observation() == out.2@,
        out.3@.registration() == registration,
        out.3@.deadline_observation().is_none(),
{
    let (done, ready, observed) = evaluate(done);
    let tracked checked = CheckedAttempt {
        registration,
        condition: observed@,
        deadline: None,
    };
    (done, ready, observed, Tracked(checked))
}

pub(super) fn check_deadline(
    deadline: Instant,
    Tracked(checked): Tracked<CheckedAttempt>,
) -> (out: (Option<Duration>, Ghost<DeadlineObservation>, Tracked<CheckedAttempt>))
    requires !checked.observation().satisfied(), checked.deadline_observation().is_none(),
    ensures
        out.0 == out.1@.remaining(),
        out.0.is_none() == out.1@.elapsed(),
        out.1@.deadline() == deadline,
        out.2@.registration() == checked.registration(),
        out.2@.observation() == checked.observation(),
        out.2@.deadline_observation() == Some(out.1@),
{
    let (left, observed) = remaining(deadline);
    let tracked checked = CheckedAttempt {
        registration: checked.registration,
        condition: checked.condition,
        deadline: Some(observed@),
    };
    (left, observed, Tracked(checked))
}

impl WaiterGuard<'_> {
    pub(super) fn observe_registration(
        &self,
        Tracked(checked): Tracked<CheckedAttempt>,
        Ghost(index): Ghost<nat>,
    ) -> (out: (bool, Tracked<ParkPermission>))
        requires
            checked.registration().owner() == *self.waiters,
            Some(checked.registration().generation()) == self.generation(),
            checked.registration().index() == index,
            !checked.observation().satisfied(),
        ensures
            out.1@.observed_guard(self),
            out.0 == out.1@.listed(),
            out.0 ==> out.1@.for_guard(self),
            out.1@.index() == index,
            out.1@.checked() == checked,
            out.1@.untimed() == checked.deadline_observation().is_none(),
            out.1@.remaining() == match checked.deadline_observation() {
                Some(deadline) => deadline.remaining(),
                None => None,
            },
    {
        match &self.registration {
            Some(active) => {
                let (held, _) = self.waiters.threads.lock_observed();
                let (listed, _observed) = Registrations::contains_locked(self.waiters, &held, &active.entry);
                let tracked membership = _observed.get();
                (listed, Tracked(ParkPermission { checked, membership: Some(membership) }))
            },
            _absent @ None => (false, Tracked(ParkPermission { checked, membership: None })),
        }
    }

}

} // verus!
