// verus: proven
#![cfg(verus_keep_ghost)]
//! Both waiter entry points check the condition before they need a registration.

use crate::sync::waiters::{ConditionObservation, DeadlineObservation, WaitExit, Waiters};
use std::time::Instant;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result => ensures result,)]
fn ready() -> bool {
    true
}

#[verus_verify]
#[verus_spec(result => ensures !result,)]
fn waiting() -> bool {
    false
}

#[verus_verify]
fn ready_on_entry_skips_registration(deadline: Instant) {
    let waiters = Waiters::new();
    proof_decl! { let ghost result: (ConditionObservation, WaitExit); }
    {
        proof_with! { => Ghost(result) }
        waiters.park_until(ready);
    }
    proof! {
        result.1.cleanup(waiters);
        assert(result.0.satisfied());
        assert(result.0.revision() == 1);
        assert(result.1.registration().is_none());
        assert(!result.1.released());
    }

    proof_decl! { let ghost timed: (Result<ConditionObservation, DeadlineObservation>, WaitExit); }
    let found = {
        proof_with! { => Ghost(timed) }
        waiters.park_until_deadline(deadline, ready)
    };
    proof! {
        timed.1.cleanup(waiters);
        assert(found && timed.0.is_ok());
        assert(timed.1.checks() == 1);
        assert(timed.1.registration().is_none());
        assert(!timed.1.removed());
    }
}

#[verus_verify]
fn a_false_condition_requires_the_callers_deadline(deadline: Instant) {
    let waiters = Waiters::new();
    proof_decl! { let ghost timed: (Result<ConditionObservation, DeadlineObservation>, WaitExit); }
    let found = {
        proof_with! { => Ghost(timed) }
        waiters.park_until_deadline(deadline, waiting)
    };
    proof! {
        timed.1.cleanup(waiters);
        assert(!found && timed.0.is_err());
        assert(timed.0 matches Err(observation) && observation.deadline() == deadline && observation.elapsed());
        assert(timed.1.released() ==> timed.1.registration().is_some());
        assert(timed.1.removed() ==> timed.1.inserted_at().is_some());
        if timed.1.released() {
            let entry = timed.1.registration().unwrap();
            assert(!timed.1.remaining().contains(entry));
            if let Some(i) = timed.1.removed_at() {
                assert(timed.1.previous()[i] == entry);
                assert(timed.1.previous().len() == timed.1.remaining().len() + 1);
                assert(timed.1.remaining() == timed.1.previous().remove(i));
            } else {
                assert(timed.1.remaining() == timed.1.previous());
            }
        }
    }
}
