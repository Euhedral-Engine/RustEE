// verus: proven

use vstd::prelude::*;

verus! {

pub(super) const CANCELLED_ADDRESS: usize = 1;

#[inline]
pub(super) fn downcast_owner<T>(owner: T, matches: bool) -> (out: Result<T, T>)
    ensures out == if matches { Ok(owner) } else { Err(owner) },
{
    if matches {
        Ok(owner)
    } else {
        Err(owner)
    }
}

#[inline]
pub(super) fn is_success<T>(pointer: *mut T) -> (success: bool)
    ensures success == (pointer.addr() == 0),
{
    pointer.addr() == 0
}

#[inline]
pub(super) fn is_cancelled<T>(pointer: *mut T) -> (cancelled: bool)
    ensures cancelled == (pointer.addr() == CANCELLED_ADDRESS),
{
    pointer.addr() == CANCELLED_ADDRESS
}

#[inline]
pub(super) fn has_failure<T>(pointer: *mut T) -> (failure: bool)
    ensures failure == (pointer.addr() != 0 && pointer.addr() != 1),
{
    let address = pointer.addr();
    address != 0 && address != CANCELLED_ADDRESS
}

#[inline(always)]
pub(super) fn cast_pointer<T, U>(pointer: *mut T) -> (cast: *mut U)
    ensures cast.addr() == pointer.addr(), cast@.provenance == pointer@.provenance,
{
    pointer as *mut U
}

#[inline(always)]
pub(super) fn dispatch_owner<T, R>(
    owner: T,
    dispatch: impl FnOnce(T) -> R,
) -> (out: R)
    requires dispatch.requires((owner,)),
    ensures dispatch.ensures((owner,), out),
{
    dispatch(owner)
}

#[inline]
pub(super) fn success<E>() -> (out: Result<(), E>)
    ensures out == Ok(()),
{
    Ok(())
}

#[inline(always)]
pub(super) fn decode_result<T, E>(
    pointer: *mut T,
    decode_error: impl FnOnce(*mut T) -> E,
) -> (out: Result<(), E>)
    requires pointer.addr() != 0 ==> decode_error.requires((pointer,)),
    ensures
        out.is_ok() == (pointer.addr() == 0),
        pointer.addr() == 0 ==> out == Ok(()),
        out.is_err() ==> decode_error.ensures((pointer,), out.unwrap_err()),
{
    if is_success(pointer) {
        success()
    } else {
        Err(decode_error(pointer))
    }
}

#[inline(always)]
pub(super) fn decode_error<T, E>(
    pointer: *mut T,
    cancelled: E,
    recover: impl FnOnce(*mut T) -> E,
) -> (out: E)
    requires
        pointer.addr() != 0,
        pointer.addr() != CANCELLED_ADDRESS ==> recover.requires((pointer,)),
    ensures
        pointer.addr() == CANCELLED_ADDRESS ==> out == cancelled,
        pointer.addr() != CANCELLED_ADDRESS ==> recover.ensures((pointer,), out),
{
    if is_cancelled(pointer) {
        cancelled
    } else {
        recover(pointer)
    }
}

#[inline(always)]
pub(super) fn drop_failure<T, R>(
    pointer: *mut T,
    release: impl FnOnce(*mut T) -> R,
) -> (out: Option<R>)
    requires
        pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS
            ==> release.requires((pointer,)),
    ensures
        out.is_some() == (pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS),
        out.is_some() ==> release.ensures((pointer,), out.unwrap()),
{
    if has_failure(pointer) {
        Some(release(pointer))
    } else {
        None
    }
}

} // verus!
