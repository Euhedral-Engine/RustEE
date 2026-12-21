// verus: proven
//! Ownership changes of the callback slot under its exclusive claim.

use core::mem::replace;
use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn register<T>(slot: &mut Option<T>, callback: T) -> (result: Result<(), T>)
    ensures
        match result {
            Ok(()) => old(slot).is_none() && *final(slot) == Some(callback),
            Err(refused) => old(slot).is_some() && *final(slot) == *old(slot) && refused == callback,
        },
    opens_invariants none
    no_unwind
{
    match slot {
        Some(_) => Err(callback),
        None => {
            *slot = Some(callback);
            Ok(())
        },
    }
}

#[inline]
#[allow(clippy::mem_replace_option_with_none, reason = "Verus specifies replacement without opening an invariant")]
pub(super) fn take<T>(slot: &mut Option<T>) -> (callback: Option<T>)
    ensures
        callback == *old(slot),
        final(slot).is_none(),
    opens_invariants none
    no_unwind
{
    replace(slot, None)
}

#[inline]
pub(super) fn invoke_once<F: FnOnce()>(callback: F) -> (called: Ghost<F>)
    requires call_requires(callback, ()),
    ensures
        called@ == callback,
        call_ensures(called@, (), ()),
{
    let ghost supplied = callback;
    callback();
    Ghost(supplied)
}

#[inline]
pub(super) fn deliver<R, F: FnOnce()>(result: R, pending: Option<F>)
    -> ((returned, called): (R, Ghost<Option<F>>))
    requires pending.is_some() ==> call_requires(pending.unwrap(), ()),
    ensures
        returned == result,
        called@ == pending,
        called@.is_some() ==> call_ensures(called@.unwrap(), (), ()),
{
    match pending {
        Some(callback) => {
            let _invoked = invoke_once(callback);
            (result, Ghost(Some(_invoked@)))
        }
        None => (result, Ghost(None)),
    }
}

} // verus!
