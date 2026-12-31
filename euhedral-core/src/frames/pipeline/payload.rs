// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
pub(super) fn transform<I, O, E>(
    input: Option<I>,
    output: &mut Option<O>,
    apply: impl FnOnce(I) -> Result<O, E>,
    missing: impl FnOnce() -> E,
) -> (result: Result<bool, E>)
    requires
        input matches Some(value) ==> apply.requires((value,)),
        input.is_none() ==> missing.requires(()),
    ensures
        input.is_none() ==> (result matches Err(error) &&
            missing.ensures((), error) && *final(output) == *old(output)),
        input matches Some(value) ==> match result {
            Ok(passed) => passed && (*final(output) matches Some(value_out) &&
                apply.ensures((value,), Ok(value_out))),
            Err(error) => apply.ensures((value,), Err(error)) && *final(output) == *old(output),
        },
{
    let Some(input) = input else {
        return Err(missing());
    };
    *output = Some(apply(input)?);
    Ok(true)
}

#[inline]
pub(super) fn filter_input<I>(
    input: Option<&I>,
    passes: Option<impl FnOnce(&I) -> bool>,
) -> (result: bool)
    requires (input, passes) matches (Some(value), Some(predicate)) ==>
        predicate.requires((value,)),
    ensures
        input.is_none() || passes.is_none() ==> result,
        (input, passes) matches (Some(value), Some(predicate)) ==>
            predicate.ensures((value,), result),
{
    match (input, passes) {
        (Some(value), Some(predicate)) => predicate(value),
        _ => true,
    }
}

#[inline]
pub(super) fn passed_previous<E>(
    result: Result<bool, E>,
    stage: usize,
    index: usize,
    passes: impl FnOnce() -> bool,
) -> (passed: Result<bool, E>)
    requires
        stage < index,
        result == Ok(true) && stage + 1 == index ==> passes.requires(()),
    ensures
        result.is_err() ==> passed == result,
        result == Ok(false) ==> passed == Ok(false),
        result == Ok(true) && stage + 1 < index ==> passed == Ok(true),
        result == Ok(true) && stage + 1 == index ==>
            (passed matches Ok(accepted) && passes.ensures((), accepted)),
{
    Ok(result? && (stage + 1 < index || passes()))
}

} // verus!
