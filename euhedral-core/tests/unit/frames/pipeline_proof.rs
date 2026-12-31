use super::super::pipeline_payload::{filter_input, transform};
use super::{Transition, transition};
use vstd::prelude::*;

verus! {

fn a_two_stage_pipeline_carries_output_into_its_successful_consumer() {
    let mut intermediate = None;
    let first = transform(
        Some(40u64),
        &mut intermediate,
        |value: u64| -> (result: Result<u64, ()>)
            requires value < 100,
            ensures result == Ok((value + 1) as u64),
        { Ok(value + 1) },
        || -> (error: ()) ensures error == () { () },
    );
    proof! {
        assert(first == Ok(true));
        assert(intermediate == Some(41u64));
    }
    let passed = filter_input(
        intermediate.as_ref(),
        Some(|value: &u64| -> (accepted: bool)
            ensures accepted == (*value > 40),
        { *value > 40 }),
    );
    let decision = transition(0, 2, false, !passed);
    let Transition::Advance(stage) = decision else {
        proof! { assert(false); }
        return;
    };
    let mut consumed = None;
    let terminal = transform(
        intermediate,
        &mut consumed,
        |value: u64| -> (result: Result<(), ()>)
            requires value == 41,
            ensures result == Ok(()),
        { Ok(()) },
        || -> (error: ()) ensures error == () { () },
    );
    let decision = transition(stage, 2, false, terminal != Ok(true));
    proof! {
        assert(consumed == Some(()));
        assert(decision is Success);
    }
}

} // verus!
