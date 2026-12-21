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

#[verifier::reject_recursive_types(P)]
pub(super) tracked struct Progress<P> {
    ghost _expected: Seq<P>,
    ghost _completed: Seq<P>,
    ghost _clearing: bool,
}

impl<P> Progress<P> {
    pub(super) closed spec fn completed(&self) -> Seq<P> {
        self._completed
    }

    pub(super) closed spec fn expected(&self) -> Seq<P> {
        self._expected
    }

    pub(super) closed spec fn is_clearing(&self) -> bool {
        self._clearing
    }

    pub(super) proof fn start_release(expected: Seq<P>) -> (tracked progress: Self)
        ensures progress.expected() == expected, progress.completed().len() == 0, !progress.is_clearing(),
    {
        Self { _expected: expected, _completed: Seq::empty(), _clearing: false }
    }

    pub(super) open spec fn next_is(&self, consumer: P) -> bool {
        self.completed().len() < self.expected().len()
            && self.expected()[self.completed().len() as int] == consumer
    }
}

pub(super) proof fn start_clear<T, S: SlotStorage<T>>(
    expected: Seq<Consumer<T, Multi, S>>,
    tracked claims: &Map<usize, Claim<T, S>>,
) -> (tracked progress: Progress<Consumer<T, Multi, S>>)
    requires
        forall|i: usize| i < expected.len() ==>
            claims.dom().contains(i) && (#[trigger] claims[i]).owner() == expected[i as int],
    ensures progress.expected() == expected, progress.completed().len() == 0, progress.is_clearing(),
{
    Progress { _expected: expected, _completed: Seq::empty(), _clearing: true }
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
pub(super) fn release_claim<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    _claim: Tracked<Claim<T, S>>,
    Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
)
    requires _claim@.owner() == *consumer, old(progress).next_is(*consumer), !old(progress).is_clearing(),
    ensures
        !final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants none
    no_unwind
{
    // SAFETY: the claim was transferred out of this consumer's guard and cannot be released twice.
    unsafe { consumer.core.release_consumer() };
    proof { progress._completed = progress._completed.push(*consumer); }
}

#[verifier::external_body]
#[inline]
pub(super) fn discard_claimed<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    _claim: Tracked<&Claim<T, S>>,
    Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
)
    requires _claim@.owner() == *consumer, old(progress).next_is(*consumer), old(progress).is_clearing(),
    ensures
        final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
{
    // SAFETY: the borrowed claim keeps this caller the exclusive consumer throughout the drain.
    unsafe { consumer.core.sc_drain(&mut drop, &mut |_| false, u64::MAX) };
    proof { progress._completed = progress._completed.push(*consumer); }
}

#[verifier::external_body]
#[inline]
pub(in crate::queues) fn singleton<T>(value: &T) -> (slice: &[T])
    ensures slice@ == seq![*value],
    opens_invariants none
    no_unwind
{
    std::slice::from_ref(value)
}

} // verus!
