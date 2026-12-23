// verus: trusted
//! Atomic claim transfer and draining under an exclusive consumer claim.

#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::belongs_to;
#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::claim_namespace;
use super::super::super::consumer_claim::{ConsumerRight, FlagRefused, FlagReleased};
use super::super::{Consumer, Multi, SlotStorage};
use super::ConsumerClaims;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(super) tracked struct Claim<T, S: SlotStorage<T>> {
    ghost _consumer: Consumer<T, Multi, S>,
    tracked _right: ConsumerRight,
}

impl<T, S: SlotStorage<T>> Claim<T, S> {
    pub(super) closed spec fn released_by(&self, receipt: FlagReleased) -> bool {
        &&& receipt.flag() == self._consumer.arc().claim_flag()
        &&& receipt.cell() == self._consumer.arc().claim_cell()
        &&& receipt.acquired() == self._right.0@.0
        &&& receipt.store().timestamp > self._right.0@.0
        &&& receipt.store().order == Ordering::Release
        &&& receipt.store().message_view.contains(self._right.1@)
    }

    #[verifier::type_invariant]
    closed spec fn bound(&self) -> bool {
        belongs_to(self._right, self._consumer.arc().claim_flag())
    }
}

pub(super) closed spec fn owner<T, S: SlotStorage<T>>(claim: Claim<T, S>) -> Consumer<T, Multi, S> {
    claim._consumer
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
            claims.dom().contains(i) && owner(#[trigger] claims[i]) == expected[i as int],
    ensures progress.expected() == expected, progress.completed().len() == 0, progress.is_clearing(),
{
    Progress { _expected: expected, _completed: Seq::empty(), _clearing: true }
}

pub(super) type Retained<T, S> = (bool, Tracked<Option<Claim<T, S>>>, Tracked<Option<FlagRefused>>);

#[inline]
pub(super) fn retain_claim<T, S: SlotStorage<T>>(consumer: &Consumer<T, Multi, S>)
    -> ((acquired, token, refused): Retained<T, S>)
    ensures
        acquired == token@.is_some(),
        acquired ==> owner(token@.unwrap()) == *consumer,
        !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == consumer.arc().claim_flag()
            && refusal.cell() == consumer.arc().claim_cell()),
    opens_invariants [claim_namespace()]
    no_unwind
{
    let (acquired, Tracked(right), Tracked(refused)) = consumer.try_take_claim();
    let tracked token = if acquired {
        Some(Claim { _consumer: *consumer, _right: right.tracked_unwrap() })
    } else {
        None
    };
    (acquired, Tracked(token), Tracked(refused))
}

#[inline]
pub(super) fn release_claim<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(claim): Tracked<Claim<T, S>>,
    Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
) -> (receipt: Tracked<FlagReleased>)
    requires owner(claim) == *consumer, old(progress).next_is(*consumer), !old(progress).is_clearing(),
    ensures
        claim.released_by(receipt@),
        receipt@.flag() == consumer.arc().claim_flag(), receipt@.cell() == consumer.arc().claim_cell(),
        !final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants [claim_namespace()]
    no_unwind
{
    proof { use_type_invariant(&claim); }
    let receipt = consumer.release_claim_right(Tracked(claim._right));
    proof { progress._completed = progress._completed.push(*consumer); }
    receipt
}

#[verifier::external_body]
#[inline]
pub(super) fn discard_claimed<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    _claim: Tracked<&Claim<T, S>>,
    Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
)
    requires owner(*_claim@) == *consumer, old(progress).next_is(*consumer), old(progress).is_clearing(),
    ensures
        final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants any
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

#[verifier::external_body]
#[inline]
pub(super) fn forget_empty_claims<T, S: SlotStorage<T>>(guard: ConsumerClaims<'_, T, S>)
    requires guard.count().is_none(),
    opens_invariants none
    no_unwind
{
    std::mem::forget(guard);
}

} // verus!

// Verus only checks empty-mask Drop impls. Unwinding an item destructor in clear_all
// can leave live claims here. The checked exits release and consume the guard.
impl<T, S: SlotStorage<T>> Drop for ConsumerClaims<'_, T, S> {
    #[inline]
    fn drop(&mut self) {
        self.release();
    }
}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::queue::consumer_claims::trusted::Claim<
        u64,
        crate::queues::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
};
