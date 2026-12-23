// verus: proven
//! Per-item destruction for storage that owns the remaining items.

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) use native::caught_panic;
#[cfg(verus_keep_ghost)]
use native::remaining;
pub(crate) use native::{PanicPayload, catch_slot_drop, drop_value, resume, run_quietly};
use native::{VecDropRange, catch_drop, drop_vec_next, forget_secondary, take_vec_slots};

mod native;
#[allow(dead_code, reason = "the receipt's value is read only by proofs")]
mod receipt;

pub(crate) use receipt::Dropped;

verus! {

/// The result of disposing of one panic payload.
#[allow(dead_code, reason = "panic disposal receipts are used only by proofs")]
pub ghost struct PanicDisposal {
    input: PanicPayload,
    secondary: Option<PanicPayload>,
    dropped: Dropped<PanicPayload>,
}

impl PanicDisposal {
    pub closed spec fn input(self) -> PanicPayload { self.input }

    pub closed spec fn forgotten(self) -> Option<PanicPayload> { self.secondary }

    /// The payload was dropped, and `forgotten` is what that drop panicked with.
    pub closed spec fn dropped(self) -> bool { self.dropped.value() == self.input }
}

#[allow(dead_code, reason = "disposal receipts are used only by proofs")]
pub ghost struct QuietDrop<T> {
    pub value: T,
    pub caught: Option<PanicPayload>,
    pub disposal: Option<PanicDisposal>,
    pub dropped: Dropped<T>,
}

impl<T> QuietDrop<T> {
    pub open spec fn valid(self) -> bool {
        &&& self.caught.is_some() == self.disposal.is_some()
        &&& self.disposal matches Some(disposal) ==> self.caught == Some(disposal.input()) && disposal.dropped()
        &&& self.dropped.value() == self.value
    }
}

#[cold]
pub(crate) fn drop_and_record<T>(value: T) -> (receipt: Ghost<QuietDrop<T>>)
    ensures
        receipt@.value == value,
        receipt@.valid(),
    no_unwind
{
    let ghost original = value;
    let (result, Tracked(dropped)) = catch_drop(value);
    match result {
        Ok(()) => Ghost(QuietDrop { value: original, caught: None, disposal: None, dropped }),
        Err(payload) => {
            let ghost caught = payload;
            let Ghost(disposal) = discard_panic_and_record(payload);
            Ghost(QuietDrop { value: original, caught: Some(caught), disposal: Some(disposal), dropped })
        }
    }
}

#[cold]
pub(crate) fn discard_panic(payload: PanicPayload)
    no_unwind
{
    let _forgotten = discard_panic_and_record(payload);
}

#[cold]
pub(crate) fn discard_panic_and_record(payload: PanicPayload) -> (receipt: Ghost<PanicDisposal>)
    ensures
        receipt@.input() == payload,
        receipt@.dropped(),
    no_unwind
{
    let ghost input = payload;
    let (result, Tracked(dropped)) = catch_drop(payload);
    if let Err(secondary) = result {
        let ghost forgotten = secondary;
        forget_secondary(secondary);
        Ghost(PanicDisposal { input, secondary: Some(forgotten), dropped })
    } else {
        Ghost(PanicDisposal { input, secondary: None, dropped })
    }
}

#[cold]
pub(crate) fn discard_vec<T>(values: &mut Vec<T>)
    ensures final(values)@.len() == 0,
    no_unwind
{
    let mut drain = take_vec_slots(values);
    discard_remaining(&mut drain);
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>)
    ensures
        final(values)@.len() == 0,
        allocated_capacity(*final(values)) == allocated_capacity(*old(values)),
{
    let mut drain = take_vec_slots(values);
    clear_remaining(&mut drain);
}

fn clear_remaining<T>(drain: &mut VecDropRange<'_, T>)
    ensures remaining(*final(drain)).len() == 0,
{
    loop
        decreases remaining(*drain).len(),
    {
        let (dropped, result) = drop_vec_next(drain);
        if let Err(panic) = result {
            discard_remaining(drain);
            resume_cleared(drain, panic);
        }
        if !dropped {
            return;
        }
    }
}

/// Re-raises a destructor panic once every remaining item has been dropped.
#[inline(always)]
#[allow(unused_variables, reason = "the drained range appears only in the precondition")]
fn resume_cleared<T>(drain: &VecDropRange<'_, T>, panic: PanicPayload) -> !
    requires
        remaining(*drain).len() == 0,
        caught_panic(panic),
{
    resume(panic)
}

fn discard_remaining<T>(drain: &mut VecDropRange<'_, T>)
    ensures remaining(*final(drain)).len() == 0,
    no_unwind
{
    loop
        decreases remaining(*drain).len(),
    {
        let (dropped, result) = drop_vec_next(drain);
        if let Err(panic) = result {
            discard_panic(panic);
        }
        if !dropped {
            return;
        }
    }
}

} // verus!
