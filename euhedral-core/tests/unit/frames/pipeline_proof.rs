// verus: proven
use super::pipeline_payload::{filter_input, transform};
use super::pipeline_report::report;
use super::pipeline_transition::{Transition, transition};
use super::step_terminal::retire;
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

fn a_recycle_panic_still_delivers_the_report_payload() {
    let recycled = retire(
        1u64,
        9u64,
        |frame: u64, terminal: u64| -> (ready: (u64, u64))
            ensures ready == (frame, terminal),
        { (frame, terminal) },
        |frame: u64, after: u64| -> (receipt: (Result<(), u64>, u64))
            requires frame == 1 && after == 9,
            ensures receipt == (Err(7), after),
        { (Err(7), after) },
        |receipt: u64| requires receipt == 9 {},
    );
    proof! { assert(recycled == Err(7)); }
}

fn completion_runs_without_a_slot() {
    report(
        (),
        None::<u64>,
        Some(9u64),
        |slot: u64, outcome: (), completion: Option<u64>| -> (receipt: Option<u64>)
            requires completion == Some(slot) && slot == 7,
            ensures receipt == completion,
        { completion },
        |callback: u64| requires callback == 9 {},
    );
}

} // verus!
