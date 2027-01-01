// verus: proven

use super::generic_batch::drain;
use super::generic_execution::{dispatched, finish, finish_caught, recover, report_unwind};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

proof fn success_and_cancellation_use_the_same_finalizer<
    F, E, P, C: FnOnce(&E) -> bool, N: FnOnce(F), H: FnOnce(F, E), U: FnOnce(F, P),
>(frame: F, result: Result<(), E>, cancelled: C, normal: N, failed: H, panicked: U)
    requires
        normal.requires((frame,)),
        result matches Err(error) ==> failed.requires((frame, error)) && cancelled.requires((&error,))
            && !cancelled.ensures((&error,), false),
    ensures
        call_requires(finish, (frame, result, cancelled, normal, failed)),
        call_requires(finish_caught, (frame, Ok(result), cancelled, normal, failed, panicked)),
        forall|out: Ghost<bool>| #[trigger] call_ensures(finish,
            (frame, result, cancelled, normal, failed), out)
            ==> out@ && normal.ensures((frame,), ()),
        forall|out: Ghost<bool>| #[trigger] call_ensures(finish_caught,
            (frame, Ok(result), cancelled, normal, failed, panicked), out)
            ==> out@ && normal.ensures((frame,), ()),
{
}

proof fn an_error_retains_its_frame_and_payload<
    F, E, P, C: FnOnce(&E) -> bool, N: FnOnce(F), H: FnOnce(F, E), U: FnOnce(F, P),
>(frame: F, error: E, cancelled: C, normal: N, failed: H, panicked: U)
    requires
        normal.requires((frame,)), failed.requires((frame, error)),
        cancelled.requires((&error,)), !cancelled.ensures((&error,), true),
    ensures
        call_requires(finish, (frame, Err(error), cancelled, normal, failed)),
        call_requires(finish_caught, (frame, Ok(Err(error)), cancelled, normal, failed, panicked)),
        forall|out: Ghost<bool>| #[trigger] call_ensures(finish,
            (frame, Err(error), cancelled, normal, failed), out)
            ==> !out@ && failed.ensures((frame, error), ()),
        forall|out: Ghost<bool>| #[trigger] call_ensures(finish_caught,
            (frame, Ok(Err(error)), cancelled, normal, failed, panicked), out)
            ==> !out@ && failed.ensures((frame, error), ()),
{
}

proof fn a_body_panic_retains_its_frame_and_payload<
    F, E, P, C: FnOnce(&E) -> bool, N: FnOnce(F), H: FnOnce(F, E), U: FnOnce(F, P),
>(frame: F, panic: P, cancelled: C, normal: N, failed: H, panicked: U)
    requires normal.requires((frame,)), panicked.requires((frame, panic)),
    ensures
        call_requires(finish_caught, (frame, Err(panic), cancelled, normal, failed, panicked)),
        forall|out: Ghost<bool>| #[trigger] call_ensures(finish_caught,
            (frame, Err(panic), cancelled, normal, failed, panicked), out)
            ==> !out@ && panicked.ensures((frame, panic), ()),
{
}

proof fn completion_and_finalizer_panics_reach_their_reporter<P, L: FnOnce(P)>(panic: P, log: L)
    requires log.requires((panic,)),
    ensures
        call_requires(report_unwind, (Err(panic), log)),
        call_ensures(report_unwind, (Err(panic), log), ()) ==> log.ensures((panic,), ()),
{
}

proof fn batch_recovery_distinguishes_body_and_finalizer_panics<
    F, P, H: FnOnce(F, P), L: FnOnce(P),
>(panic: P, failed: H, report: L)
    requires
        report.requires((panic,)),
        forall|frame: F| #[trigger] failed.requires((frame, panic)),
    ensures
        forall|slot: &mut Option<F>| #[trigger] call_requires(recover, (slot, Err(panic), failed, report)),
        forall|slot: &mut Option<F>, resume: bool|
            #[trigger] call_ensures(recover, (slot, Err(panic), failed, report), resume)
            ==> resume && final(slot).is_none() && match *slot {
                Some(frame) => failed.ensures((frame, panic), ()),
                None => report.ensures((panic,), ()),
            },
{
}

proof fn finite_batch_receipts_follow_input_order<F, R, I: Iterator<Item = F>>(
    alive: impl Fn(&F) -> bool + Copy,
    work: impl Fn(&mut F) -> R + Copy,
    dead: impl Fn(F) + Copy,
    finish: impl Fn(F, R) + Copy,
)
    requires
        forall|f: &F| #[trigger] alive.requires((f,)),
        forall|arg: &mut F| #[trigger] work.requires((arg,)),
        forall|f: F| #[trigger] dead.requires((f,)),
        forall|f: F, r: R| #[trigger] finish.requires((f, r)),
    ensures
        forall|iter: &mut I, slot: &mut Option<F>|
            slot.is_none() && IteratorSpec::obeys_prophetic_iter_laws(iter)
            && IteratorSpec::decrease(iter).is_some() ==>
                #[trigger] call_requires(drain, (iter, slot, alive, work, dead, finish)),
        forall|iter: &mut I, slot: &mut Option<F>, seen: Ghost<Seq<Option<(F, R)>>>|
            #[trigger] call_ensures(drain, (iter, slot, alive, work, dead, finish), seen) ==> {
                let frames = IteratorSpec::remaining(iter);
                &&& final(slot).is_none()
                &&& seen@.len() == frames.len()
                &&& forall|i: int| 0 <= i < frames.len() ==> {
                    let receipt = #[trigger] seen@[i];
                    &&& dispatched(frames[i], alive, work, dead, finish, receipt)
                    &&& receipt.is_none() ==> dead.ensures((frames[i],), ())
                    &&& receipt matches Some((after, result)) ==> finish.ensures((after, result), ())
                }
            },
{
}

} // verus!
