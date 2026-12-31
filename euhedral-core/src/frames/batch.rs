// verus: proven
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

type Receipt<F, E> = Ghost<Seq<(F, Option<Result<(), E>>)>>;
type Outcome<F, E> = (Result<(), E>, Receipt<F, E>);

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

spec fn before_error<E>(result: Option<Result<(), E>>) -> bool {
    result.is_none() || (result matches Some(Ok(_)))
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) fn execute<I: Iterator, E>(
    frames: I,
    step: impl Fn(I::Item) -> Option<Result<(), E>>,
) -> (out: Outcome<I::Item, E>)
    requires forall|f: I::Item| #[trigger] step.requires((f,)),
    ensures valid(&frames, step, out.1@, Some(out.0)),
{
    let mut cursor = cursor::Cursor::new(frames, step);
    loop
        invariant cursor.matches(&frames, step), cursor.terminal().is_none(),
    {
        if let Some(result) = cursor.advance(Ghost(frames), Ghost(step)) {
            return (result, cursor.receipt(Ghost(frames), Ghost(step)));
        }
    }
}

#[verifier::prophetic]
pub(super) closed spec fn valid<I: Iterator, E>(
    initial: &I,
    step: impl Fn(I::Item) -> Option<Result<(), E>>,
    seen: Seq<(I::Item, Option<Result<(), E>>)>,
    terminal: Option<Result<(), E>>,
) -> bool {
    let modeled = IteratorSpec::obeys_prophetic_iter_laws(initial);
    let input = IteratorSpec::remaining(initial);
    &&& modeled ==> seen.len() <= input.len()
    &&& modeled && terminal == Some(Ok(())) ==> seen.len() == input.len()
    &&& terminal matches Some(Err(error)) ==> seen.len() > 0 && seen.last().1 == Some(Err(error))
    &&& forall|i: int| 0 <= i < seen.len() ==> {
        let (frame, result) = #[trigger] seen[i];
        &&& modeled ==> i < input.len() && frame == input[i]
        &&& step.ensures((frame,), result)
        &&& (i + 1 < seen.len() || !(terminal matches Some(Err(_)))) ==> before_error(result)
    }
}

mod cursor {
    use super::*;

    pub(super) struct Cursor<I: Iterator, E, S> {
        iter: I,
        step: S,
        seen: Receipt<I::Item, E>,
        end: Ghost<Option<Result<(), E>>>,
    }

    impl<I: Iterator, E, S: Fn(I::Item) -> Option<Result<(), E>>> Cursor<I, E, S> {
        pub(super) closed spec fn terminal(&self) -> Option<Result<(), E>> {
            self.end@
        }

        pub(super) closed spec fn recorded(&self) -> Seq<(I::Item, Option<Result<(), E>>)> {
            self.seen@
        }

        #[verifier::prophetic]
        pub(super) closed spec fn matches(&self, initial: &I, step: S) -> bool {
            let modeled = IteratorSpec::obeys_prophetic_iter_laws(initial);
            let input = IteratorSpec::remaining(initial);
            &&& self.step == step
            &&& forall|f: I::Item| #[trigger] step.requires((f,))
            &&& IteratorSpec::obeys_prophetic_iter_laws(&self.iter) == modeled
            &&& modeled ==> self.seen@.len() + IteratorSpec::remaining(&self.iter).len() == input.len()
            &&& modeled ==> input.skip(self.seen@.len() as int) =~= IteratorSpec::remaining(&self.iter)
            &&& valid(initial, step, self.seen@, self.end@)
        }

        #[inline]
        pub(super) fn new(iter: I, step: S) -> (cursor: Self)
            requires forall|f: I::Item| #[trigger] step.requires((f,)),
            ensures cursor.matches(&iter, step), cursor.terminal().is_none(),
        {
            Self {
                iter,
                step,
                seen: Ghost(Seq::empty()),
                end: Ghost(None),
            }
        }

        #[inline]
        pub(super) fn advance(
            &mut self,
            Ghost(initial): Ghost<I>,
            Ghost(step): Ghost<S>,
        ) -> (out: Option<Result<(), E>>)
            requires old(self).matches(&initial, step), old(self).terminal().is_none(),
            ensures
                final(self).matches(&initial, step),
                final(self).terminal() == out,
                (out matches Some(Ok(_))) ==> final(self).recorded() == old(self).recorded(),
                !(out matches Some(Ok(_))) ==> {
                    let seen = final(self).recorded();
                    &&& seen.len() == old(self).recorded().len() + 1
                    &&& seen == old(self).recorded().push(seen.last())
                },
        {
            let ghost modeled = IteratorSpec::obeys_prophetic_iter_laws(&initial);
            let ghost input = IteratorSpec::remaining(&initial);
            let ghost before = IteratorSpec::remaining(&self.iter);
            let ghost previous = self.seen@;
            let next = self.iter.next();
            let Some(frame) = next else {
                proof { assert(modeled ==> before.len() == 0); }
                self.end = Ghost(Some(Ok(())));
                return Some(Ok(()));
            };
            let result = (self.step)(frame);
            let ghost seen = previous.push((frame, result));
            proof {
                if modeled {
                    assert(frame == before[0]);
                    assert(frame == input[previous.len() as int]);
                    assert(input.skip(seen.len() as int) =~= before.drop_first());
                }
                assert forall|i: int| 0 <= i < seen.len() implies {
                    let (visited, outcome) = #[trigger] seen[i];
                    &&& modeled ==> i < input.len() && visited == input[i]
                    &&& step.ensures((visited,), outcome)
                    &&& i < previous.len() ==> before_error(outcome)
                } by {
                    if i < previous.len() {
                        assert(seen[i] == previous[i]);
                    } else {
                        assert(seen[i] == (frame, result));
                    }
                }
            }
            self.seen = Ghost(seen);
            if let Some(Err(error)) = result {
                proof { assert(seen.last() == (frame, Some(Err(error)))); }
                self.end = Ghost(Some(Err(error)));
                return Some(Err(error));
            }
            proof { assert(before_error(result)); }
            None
        }

        #[inline]
        pub(super) fn receipt(
            self, Ghost(initial): Ghost<I>, Ghost(step): Ghost<S>,
        ) -> (receipt: Receipt<I::Item, E>)
            requires self.matches(&initial, step), self.terminal().is_some(),
            ensures receipt@ == self.recorded(), valid(&initial, step, receipt@, self.terminal()),
        {
            self.seen
        }
    }
}

} // verus!
