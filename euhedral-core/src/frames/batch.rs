// verus: proven
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

type Outcome<F, E> = (Result<(), E>, Ghost<Seq<(F, Option<Result<(), E>>)>>);

#[inline]
pub(super) fn execute_live<F, E>(
    frame: F,
    alive: impl FnOnce(&F) -> bool,
    execute: impl FnOnce(F) -> Result<(), E>,
) -> (result: Option<Result<(), E>>)
    requires alive.requires((&frame,)), execute.requires((frame,)),
    ensures
        alive.ensures((&frame,), result.is_some()),
        result matches Some(executed) ==> execute.ensures((frame,), executed),
{
    if alive(&frame) {
        Some(execute(frame))
    } else {
        None
    }
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) fn execute<I: Iterator, E>(
    frames: I,
    step: impl Fn(I::Item) -> Option<Result<(), E>>,
) -> (out: Outcome<I::Item, E>)
    requires
        forall|f: I::Item| #[trigger] step.requires((f,)),
    ensures
        IteratorSpec::obeys_prophetic_iter_laws(&frames) ==> {
            &&& out.1@.len() <= IteratorSpec::remaining(&frames).len()
            &&& out.0.is_ok() ==> out.1@.len() == IteratorSpec::remaining(&frames).len()
        },
        out.0.is_err() ==> out.1@.len() > 0 && out.1@.last().1 == Some(out.0),
        forall|i: int| 0 <= i < out.1@.len() ==> {
            let (frame, result) = #[trigger] out.1@[i];
            &&& IteratorSpec::obeys_prophetic_iter_laws(&frames) ==> {
                &&& i < IteratorSpec::remaining(&frames).len()
                &&& frame == IteratorSpec::remaining(&frames)[i]
            }
            &&& step.ensures((frame,), result)
            &&& (i + 1 < out.1@.len() || out.0.is_ok()) ==> result.is_none() || (result matches Some(Ok(_)))
        },
{
    let ghost modeled = IteratorSpec::obeys_prophetic_iter_laws(&frames);
    let ghost input = IteratorSpec::remaining(&frames);
    let mut iter = frames;
    let ghost mut seen = Seq::<(I::Item, Option<Result<(), E>>)>::empty();
    loop
        invariant
            modeled == IteratorSpec::obeys_prophetic_iter_laws(&frames),
            input == IteratorSpec::remaining(&frames),
            IteratorSpec::obeys_prophetic_iter_laws(&iter) == modeled,
            modeled ==> seen.len() + IteratorSpec::remaining(&iter).len() == input.len(),
            modeled ==> input.skip(seen.len() as int) =~= IteratorSpec::remaining(&iter),
            forall|i: int| 0 <= i < seen.len() ==> {
                let (frame, result) = #[trigger] seen[i];
                &&& modeled ==> frame == input[i]
                &&& step.ensures((frame,), result)
                &&& (result.is_none() || (result matches Some(Ok(_))))
            },
            forall|f: I::Item| #[trigger] step.requires((f,)),
    {
        let ghost before = IteratorSpec::remaining(&iter);
        let next = iter.next();
        if next.is_none() {
            proof { assert(modeled ==> before.len() == 0); }
            return (Ok(()), Ghost(seen));
        }
        let frame = next.unwrap();
        let result = step(frame);
        let ghost previous = seen;
        proof {
            if modeled {
                assert(frame == before[0]);
                assert(frame == input[seen.len() as int]);
                assert(input.skip((seen.len() + 1) as int) =~= before.drop_first());
            }
            seen = seen.push((frame, result));
            assert forall|i: int| 0 <= i < seen.len() implies {
                let (visited, outcome) = #[trigger] seen[i];
                &&& modeled ==> i < input.len() && visited == input[i]
                &&& step.ensures((visited,), outcome)
                &&& i < previous.len() ==> outcome.is_none() || (outcome matches Some(Ok(_)))
            } by {
                if i < previous.len() {
                    assert(seen[i] == previous[i]);
                } else {
                    assert(seen[i] == (frame, result));
                }
            }
        }
        if let Some(Err(error)) = result {
            proof { assert(seen.last() == (frame, Some(Err(error)))); }
            return (Err(error), Ghost(seen));
        }
        proof { assert(result.is_none() || (result matches Some(Ok(_)))); }
    }
}

} // verus!
