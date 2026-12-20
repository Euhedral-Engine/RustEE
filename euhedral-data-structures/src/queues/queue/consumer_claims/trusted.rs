// verus: trusted
//! Atomic claim transfer and draining under an exclusive consumer claim.

use super::super::{Consumer, Multi, SlotStorage};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(super) tracked struct Claim<T, S: SlotStorage<T>> {
    ghost _consumer: Consumer<T, Multi, S>,
}

impl<T, S: SlotStorage<T>> Claim<T, S> {
    pub(super) closed spec fn owner(&self) -> Consumer<T, Multi, S> {
        self._consumer
    }
}

#[verifier::external_body]
#[inline]
pub(super) fn retain_claim<T, S: SlotStorage<T>>(consumer: &Consumer<T, Multi, S>)
    -> ((acquired, token): (bool, Tracked<Option<Claim<T, S>>>))
    ensures
        acquired == token@.is_some(),
        acquired ==> token@.unwrap().owner() == *consumer,
    opens_invariants none
    no_unwind
{
    let Some(guard) = consumer.core.try_lock_consumers() else {
        return (false, Tracked(None));
    };
    std::mem::forget(guard);
    (true, Tracked(Some(Claim { _consumer: *consumer })))
}

#[verifier::external_body]
#[inline]
pub(super) fn release_claim<T, S: SlotStorage<T>>(consumer: &Consumer<T, Multi, S>, _claim: Tracked<Claim<T, S>>)
    requires _claim@.owner() == *consumer,
    opens_invariants none
    no_unwind
{
    // SAFETY: the claim was transferred out of this consumer's guard and cannot be released twice.
    unsafe { consumer.core.release_consumer() };
}

#[verifier::external_body]
#[inline]
pub(super) fn discard_claimed<T, S: SlotStorage<T>>(consumer: &Consumer<T, Multi, S>, _claim: Tracked<&Claim<T, S>>)
    requires _claim@.owner() == *consumer,
{
    // SAFETY: the borrowed claim keeps this caller the exclusive consumer throughout the drain.
    unsafe { consumer.core.sc_drain(&mut drop, &mut |_| false, u64::MAX) };
}

#[verifier::external_body]
#[inline]
pub(super) fn singleton<T>(value: &T) -> (slice: &[T])
    ensures slice@ == seq![*value],
    opens_invariants none
    no_unwind
{
    std::slice::from_ref(value)
}

} // verus!
