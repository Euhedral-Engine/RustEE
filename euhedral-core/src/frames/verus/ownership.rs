// verus: proven

use super::frame_ownership::{
    CANCELLED_ADDRESS, cast_pointer, decode_error, decode_result, downcast_owner, drop_failure,
};
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_ref};

verus! {

pub(super) fn exercise_downcasts<F, H>(
    pointer: *mut F,
    Tracked(custody): Tracked<PointsTo<F>>,
) -> (out: (*mut F, Tracked<PointsTo<F>>))
    requires custody.ptr() == pointer, custody.is_init(), pointer.addr() != 0,
    ensures
        out.0 == pointer,
        out.1@.ptr() == out.0,
        out.1@.is_init(),
        out.1@.value() == custody.value(),
{
    let erased = cast_pointer::<F, H>(pointer);
    let compact = cast_pointer::<H, u8>(erased);
    let recovered = cast_pointer::<u8, H>(compact);
    let refused = match downcast_owner(recovered, false) {
        Ok(_) => { proof { assert(false); } return (pointer, Tracked(custody)); }
        Err(owner) => owner,
    };
    let accepted = match downcast_owner(refused, true) {
        Ok(owner) => owner,
        Err(_) => { proof { assert(false); } return (pointer, Tracked(custody)); }
    };
    let typed = cast_pointer::<H, F>(accepted);
    proof {
        broadcast use vstd::raw_ptr::ptrs_mut_eq_sized;
        assert(typed == pointer);
    }
    let payload = ptr_ref(typed, Tracked(&custody));
    proof { assert(*payload == custody.value()); }
    (typed, Tracked(custody))
}

pub(super) fn consume_result<T>(pointer: *mut T) -> (effect: Result<(), Option<*mut T>>)
    ensures
        pointer.addr() == 0 ==> effect == Ok(()),
        pointer.addr() == CANCELLED_ADDRESS ==> effect == Err(None),
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS
            ==> effect == Err(Some(pointer)),
{
    decode_result(pointer, |error: *mut T| -> (out: Option<*mut T>)
        requires error.addr() != 0,
        ensures
            error.addr() == CANCELLED_ADDRESS ==> out == None,
            error.addr() != CANCELLED_ADDRESS ==> out == Some(error),
        {
            decode_error(error, None, |failure: *mut T| -> (out: Option<*mut T>)
                ensures out == Some(failure),
                { Some(failure) })
        })
}

pub(super) fn discard_result<T>(pointer: *mut T) -> (effect: Option<*mut T>)
    ensures
        (pointer.addr() == 0 || pointer.addr() == CANCELLED_ADDRESS) ==> effect == None,
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS ==> effect == Some(pointer),
{
    drop_failure(pointer, |failure: *mut T| -> (released: *mut T)
        ensures released == failure,
        { failure })
}

} // verus!
