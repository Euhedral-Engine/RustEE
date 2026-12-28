// verus: proven
use super::registrations::{JoinReceipt, LockedList, MembershipObservation};
use super::{DeadlineObservation, WaiterGuard, remaining};
#[cfg(verus_keep_ghost)]
use super::{Loc, Waiters};
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

#[allow(dead_code, reason = "only the proof reads the observation")]
pub ghost struct ConditionObservation {
    satisfied: bool,
    revision: nat,
}

impl ConditionObservation {
    pub closed spec fn satisfied(&self) -> bool {
        self.satisfied
    }

    pub(super) closed spec fn revision(&self) -> nat {
        self.revision
    }
}

pub(super) struct Callback<F> {
    value: F,
    #[allow(dead_code, reason = "the callback revision is only used in the proof")]
    revision: Ghost<nat>,
}

impl<F: FnMut() -> bool> Callback<F> {
    pub(super) closed spec fn function(&self) -> F {
        self.value
    }

    pub(super) closed spec fn revision(&self) -> nat {
        self.revision@
    }

    pub(super) fn new(value: F) -> (callback: Self)
        ensures callback.function() == value, callback.revision() == 0,
    {
        Self { value, revision: Ghost(0nat) }
    }

    pub(super) fn evaluate(self) -> (after: (Self, bool, Ghost<ConditionObservation>))
        requires self.function().requires(()),
        ensures
            after.0.function() == self.function(),
            after.0.function().requires(()),
            self.function().ensures((), after.1),
            after.0.revision() == self.revision() + 1,
            after.1 == after.2@.satisfied(),
            after.0.revision() == after.2@.revision(),
    {
        let ghost revision = self.revision() + 1;
        let mut value = self.value;
        let satisfied = value();
        (Self { value, revision: Ghost(revision) }, satisfied, Ghost(ConditionObservation { satisfied, revision }))
    }
}

#[allow(dead_code, reason = "the registration event is tracked only in the proof")]
pub(super) tracked struct RegisteredAttempt {
    tracked joined: JoinReceipt,
    ghost index: nat,
    ghost callback_revision: nat,
}

impl RegisteredAttempt {
    pub(super) closed spec fn join(&self) -> JoinReceipt {
        self.joined
    }

    pub(super) closed spec fn owner(&self) -> Waiters {
        self.joined.owner()
    }

    pub(super) closed spec fn generation(&self) -> Loc {
        self.joined.entry().generation()
    }

    pub(super) closed spec fn entry(&self) -> std::sync::Arc<super::Registration> {
        self.joined.entry()
    }

    pub(super) closed spec fn inserted(&self) -> bool {
        self.joined.inserted()
    }

    pub(super) closed spec fn index(&self) -> nat {
        self.index
    }

    pub(super) closed spec fn callback_revision(&self) -> nat {
        self.callback_revision
    }

    pub(super) proof fn from_join(tracked joined: JoinReceipt, index: nat, callback_revision: nat) -> (tracked result: Self)
        ensures
            result.join() == joined,
            result.owner() == joined.owner(),
            result.entry() == joined.entry(),
            result.inserted() == joined.inserted(),
            result.generation() == joined.entry().generation(),
            result.index() == index,
            result.callback_revision() == callback_revision,
    {
        Self { joined, index, callback_revision }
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
            && self.membership.unwrap().precise()
            && self.membership.unwrap().owner() == *guard.waiters
            && self.membership.unwrap().checked() == self.checked.registration().entry()
            && guard.registration.is_some()
            && self.membership.unwrap().checked() == guard.registration.unwrap().entry
    }

    pub(super) closed spec fn for_guard(&self, guard: &WaiterGuard<'_>) -> bool {
        self.listed()
            && self.observed_guard(guard)
            && !self.checked.observation().satisfied()
            && self.checked.registration.owner() == *guard.waiters
            && Some(self.checked.registration.generation()) == guard.generation()
    }

    pub(super) closed spec fn index(&self) -> nat {
        self.checked.registration.index()
    }

    pub(super) closed spec fn callback_revision(&self) -> nat {
        self.checked.condition.revision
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
    done: Callback<F>,
    Tracked(registration): Tracked<RegisteredAttempt>,
) -> (out: (Callback<F>, bool, Ghost<ConditionObservation>, Tracked<CheckedAttempt>))
    requires done.function().requires(()), registration.callback_revision() == done.revision(),
    ensures
        out.0.function() == done.function(),
        out.0.revision() == done.revision() + 1,
        out.0.revision() == out.2@.revision(),
        done.function().ensures((), out.1),
        out.2@.satisfied() == out.1,
        out.3@.observation() == out.2@,
        out.3@.registration() == registration,
        out.3@.deadline_observation().is_none(),
{
    let (done, ready, observed) = done.evaluate();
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
            self.registration.is_some(), self.registration.unwrap().entry == checked.registration().entry(),
            Some(checked.registration().generation()) == self.generation(),
            checked.registration().index() == index,
            !checked.observation().satisfied(),
        ensures
            out.1@.observed_guard(self),
            out.0 == out.1@.listed(),
            out.0 ==> out.1@.for_guard(self),
            out.1@.index() == index,
            out.1@.checked() == checked,
            out.1@.callback_revision() == checked.observation().revision(),
            out.1@.untimed() == checked.deadline_observation().is_none(),
            out.1@.remaining() == match checked.deadline_observation() {
                Some(deadline) => deadline.remaining(),
                None => None,
            },
    {
        match &self.registration {
            Some(active) => {
                let held = LockedList::acquire(self.waiters);
                let (listed, _observed) = held.contains(&active.entry);
                let tracked membership = _observed.get();
                (listed, Tracked(ParkPermission { checked, membership: Some(membership) }))
            },
            _absent @ None => (false, Tracked(ParkPermission { checked, membership: None })),
        }
    }

}

} // verus!
