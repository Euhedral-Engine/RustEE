// verus: proven

use super::generic_execution::dispatch;
#[cfg(verus_keep_ghost)]
use super::generic_execution::dispatched;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

#[inline]
pub(super) fn drain<F, R, I: Iterator<Item = F>>(
    iter: &mut I,
    active: &mut Option<F>,
    alive: impl Fn(&F) -> bool + Copy,
    work: impl Fn(&mut F) -> R + Copy,
    dead: impl Fn(F) + Copy,
    finish: impl Fn(F, R) + Copy,
) -> (seen: Ghost<Seq<Option<(F, R)>>>)
    requires
        old(active).is_none(),
        IteratorSpec::obeys_prophetic_iter_laws(old(iter)),
        IteratorSpec::decrease(old(iter)).is_some(),
        forall|f: &F| #[trigger] alive.requires((f,)),
        forall|arg: &mut F| #[trigger] work.requires((arg,)),
        forall|f: F| #[trigger] dead.requires((f,)),
        forall|f: F, r: R| #[trigger] finish.requires((f, r)),
    ensures
        final(active).is_none(),
        IteratorSpec::remaining(final(iter)).len() == 0,
        seen@.len() == IteratorSpec::remaining(old(iter)).len(),
        forall|i: int| 0 <= i < seen@.len() ==> dispatched(
            IteratorSpec::remaining(old(iter))[i], alive, work, dead, finish, #[trigger] seen@[i]),
{
    let ghost frames = IteratorSpec::remaining(iter);
    let ghost mut seen = Seq::<Option<(F, R)>>::empty();
    loop
        invariant
            frames == IteratorSpec::remaining(old(iter)),
            active.is_none(),
            IteratorSpec::obeys_prophetic_iter_laws(iter),
            IteratorSpec::decrease(iter).is_some(),
            seen.len() + IteratorSpec::remaining(iter).len() == frames.len(),
            frames.skip(seen.len() as int) == IteratorSpec::remaining(iter),
            forall|f: &F| #[trigger] alive.requires((f,)),
            forall|arg: &mut F| #[trigger] work.requires((arg,)),
            forall|f: F| #[trigger] dead.requires((f,)),
            forall|f: F, r: R| #[trigger] finish.requires((f, r)),
            forall|i: int| 0 <= i < seen.len() ==>
                dispatched(frames[i], alive, work, dead, finish, #[trigger] seen[i]),
        decreases IteratorSpec::decrease(iter).unwrap(),
    {
        let ghost before = IteratorSpec::remaining(iter);
        let Some(frame) = iter.next() else {
            return Ghost(seen);
        };
        let _receipt = dispatch(active, frame, alive, work, dead, finish);
        proof {
            assert(frame == frames[seen.len() as int]);
            assert(frames.skip(seen.len() as int + 1) =~= before.drop_first());
            assert forall|i: int| 0 <= i < seen.len() + 1 implies dispatched(
                frames[i], alive, work, dead, finish, #[trigger] seen.push(_receipt@)[i]) by {
                if i < seen.len() {
                    assert(seen.push(_receipt@)[i] == seen[i]);
                }
            }
            seen = seen.push(_receipt@);
        }
    }
}

} // verus!
