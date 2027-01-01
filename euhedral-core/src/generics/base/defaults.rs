// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn refuse<T>(input: T) -> (out: Result<(), T>)
    ensures out == Err(input),
{
    Err(input)
}

#[inline]
pub(super) fn absent<T>() -> (out: Option<T>)
    ensures out == None::<T>,
{
    None
}

#[inline]
pub(super) fn ready() -> (out: bool)
    ensures out,
{
    true
}

#[inline]
pub(super) fn reset<T>(deadline: T) -> (count: u64)
    ensures count == 0,
{
    ignore(deadline);
    0
}

#[inline]
pub(super) fn ignore<T>(input: T) {
    let _ = input;
}

#[inline]
pub(super) fn invoke(action: impl FnOnce())
    requires action.requires(()),
    ensures action.ensures((), ()),
{
    action();
}

#[inline]
pub(super) fn forward<T, R>(input: T, send: impl FnOnce(T) -> R) -> (out: R)
    requires send.requires((input,)),
    ensures send.ensures((input,), out),
{
    send(input)
}

#[inline]
pub(super) fn request_all(request: impl FnOnce(u64))
    requires request.requires((u64::MAX,)),
    ensures request.ensures((u64::MAX,), ()),
{
    request(u64::MAX);
}

#[inline]
pub(super) fn direct<T>(matches: bool, handle: impl FnOnce() -> T) -> (out: Option<T>)
    requires matches ==> handle.requires(()),
    ensures
        out.is_some() == matches,
        out matches Some(receiver) ==> handle.ensures((), receiver),
{
    if matches {
        Some(handle())
    } else {
        None
    }
}

} // verus!
