// verus: proven
//! Publication order for a fixed batch on a fresh single-partition source.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

#[inline]
pub(super) fn chunk(len: usize, maximum: usize) -> (size: usize)
    requires maximum > 0,
    ensures size == if len == 0 { 1 } else if len > maximum { maximum } else { len },
{
    if len == 0 { 1 } else if len > maximum { maximum } else { len }
}

#[inline]
pub(super) fn publish<T>(
    frames: Vec<T>,
    offer: impl Fn(usize, T) -> Result<(), T>,
    finish: impl FnOnce(),
) -> (out: (Result<(), T>, Ghost<Seq<T>>))
    requires
        forall|f: T| #[trigger] offer.requires((0usize, f)),
        finish.requires(()),
    ensures
        out.0.is_ok() ==> out.1@ == frames@ && finish.ensures((), ()),
        out.0.is_err() ==> out.1@.len() < frames@.len(),
        out.0.is_err() ==> offer.ensures((0usize, frames@[out.1@.len() as int]), out.0),
        forall|i: int| 0 <= i < out.1@.len() ==> #[trigger] out.1@[i] == frames@[i]
            && exists|r: Result<(), T>| r.is_ok() && #[trigger] offer.ensures((0usize, frames@[i]), r),
{
    let mut iter = frames.into_iter();
    let ghost mut sent = Seq::<T>::empty();
    loop
        invariant
            finish.requires(()),
            IteratorSpec::obeys_prophetic_iter_laws(&iter),
            sent + IteratorSpec::remaining(&iter) == frames@,
            forall|i: int| 0 <= i < sent.len() ==> #[trigger] sent[i] == frames@[i]
                && exists|r: Result<(), T>| r.is_ok() && #[trigger] offer.ensures((0usize, frames@[i]), r),
            forall|f: T| #[trigger] offer.requires((0usize, f)),
        decreases IteratorSpec::remaining(&iter).len(),
    {
        let ghost before = IteratorSpec::remaining(&iter);
        match iter.next() {
            None => {
                proof { assert(sent =~= frames@); }
                finish();
                return (Ok(()), Ghost(sent));
            },
            Some(frame) => {
                proof { assert(frame == frames@[sent.len() as int]); }
                let result = offer(0, frame);
                if result.is_err() {
                    return (result, Ghost(sent));
                }
                proof {
                    assert(sent.push(frame) + before.drop_first() =~= frames@);
                    sent = sent.push(frame);
                }
            }
        }
    }
}

} // verus!
