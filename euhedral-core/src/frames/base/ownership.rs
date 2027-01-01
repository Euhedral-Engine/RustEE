// verus: proven

#[cfg(verus_keep_ghost)]
use super::box_owner::BoxOwner;
use vstd::prelude::*;

verus! {

pub(super) enum Terminal {
    Finally,
    Recycle,
}

#[inline]
pub(super) fn select_owner<T>(owner: T, matches: bool) -> (out: Result<T, T>)
    ensures out == if matches { Ok(owner) } else { Err(owner) },
{
    if matches { Ok(owner) } else { Err(owner) }
}

pub(super) const CANCELLED_ADDRESS: usize = 1;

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
    ensures failure == (pointer.addr() != 0 && pointer.addr() != CANCELLED_ADDRESS),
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
pub(crate) fn dispatch_owner<T, R>(
    owner: T,
    dispatch: impl FnOnce(T) -> R,
) -> (out: R)
    requires dispatch.requires((owner,)),
    ensures dispatch.ensures((owner,), out),
{
    dispatch(owner)
}

#[inline]
pub(crate) fn on_error<E>(result: Result<(), E>, handle: impl FnOnce(E))
    requires result matches Err(error) ==> handle.requires((error,)),
    ensures result matches Err(error) ==> handle.ensures((error,), ()),
{
    if let Err(error) = result {
        handle(error);
    }
}

#[inline]
pub(super) fn dispatch_with_discarded_error<T, E, R>(
    frame: T,
    error: E,
    recycle: impl FnOnce(T) -> R,
) -> (out: R)
    requires recycle.requires((frame,)),
    ensures recycle.ensures((frame,), out),
{
    let _ = error;
    dispatch_owner(frame, recycle)
}

#[inline]
pub(super) fn success<E>() -> (out: Result<(), E>)
    ensures out == Ok(()),
{
    Ok(())
}

#[inline]
pub(crate) fn discard<T>(value: T) {
    let _ = value;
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

#[verus_verify]
#[inline(always)]
#[verus_spec(output =>
    with Tracked(custody): Tracked<BoxOwner<A>>
        -> transferred: Tracked<BoxOwner<A>>
    requires
        custody.is_init(),
        custody.ptr().addr() == pointer.addr(),
        custody.ptr()@.provenance == pointer@.provenance,
    ensures
        transferred@ == custody,
        output.addr() == custody.ptr().addr(),
        output@.provenance == custody.ptr()@.provenance,
)]
#[allow(
    clippy::extra_unused_type_parameters,
    reason = "the allocation type is carried by the erased proof permission"
)]
pub(super) fn transfer_pointer<A, T, U>(pointer: *mut T) -> *mut U {
    let output = cast_pointer(pointer);
    proof_with! { |= Tracked(custody) }
    output
}

#[verus_verify]
#[inline(always)]
#[verus_spec(owner =>
    with Tracked(custody): Tracked<BoxOwner<T>>
    requires
        custody.is_init(),
        custody.ptr() == pointer,
        pointer.addr() != 0,
        pointer.addr() != CANCELLED_ADDRESS,
    ensures *owner == custody.value(),
)]
pub(super) unsafe fn recover_failure<T>(pointer: *mut T) -> Box<T> {
    // SAFETY: Caller transfers the exact live failure allocation.
    unsafe {
        proof_with! { Tracked(custody) }
        super::box_owner::from_raw(pointer)
    }
}

#[verus_verify]
#[inline(always)]
#[verus_spec(out =>
    with Tracked(custody): Tracked<BoxOwner<A>>
        -> handoff: Tracked<BoxOwner<A>>
    requires
        custody.is_init(),
        pointer.addr() != 0,
        custody.ptr().addr() == pointer.addr(),
        custody.ptr()@.provenance == pointer@.provenance,
    ensures handoff@ == custody, out == (pointer, terminal),
)]
#[allow(
    clippy::extra_unused_type_parameters,
    reason = "the concrete allocation type is carried by the erased proof permission"
)]
pub(super) fn finish_frame<A, H>(pointer: *mut H, terminal: Terminal) -> (*mut H, Terminal) {
    proof_with! { |= Tracked(custody) }
    (pointer, terminal)
}

#[verus_verify]
#[inline(always)]
#[verus_spec(out =>
    with Tracked(custody): Tracked<BoxOwner<A>>
        -> handoff: Tracked<BoxOwner<A>>
    requires
        custody.is_init(),
        pointer.addr() != 0,
        custody.ptr().addr() == pointer.addr(),
        custody.ptr()@.provenance == pointer@.provenance,
    ensures handoff@ == custody, out == (pointer, error),
)]
#[allow(
    clippy::extra_unused_type_parameters,
    reason = "the concrete allocation type is carried by the erased proof permission"
)]
pub(super) fn finish_frame_with_error<A, H, E>(pointer: *mut H, error: E) -> (*mut H, E) {
    proof_with! { |= Tracked(custody) }
    (pointer, error)
}
