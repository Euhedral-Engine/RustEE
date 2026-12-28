// verus: trusted
//! Atomic claim transfer and draining under an exclusive consumer claim.

#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::belongs_to;
#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::claim_namespace;
use super::super::super::consumer_claim::{Checkout, ConsumerRight, FlagRefused, FlagReleased};
use super::super::{Consumer, Multi, SlotStorage};
use super::ConsumerClaims;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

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
        &&& self._consumer.arc().has_mc_consumer_protocol()
        &&& belongs_to(self._right, self._consumer.arc().claim_flag())
        &&& (forall |id: Loc| #[trigger] self._consumer.arc().mc_reader_enrolled(id) ==> {
            &&& self._right.2 matches Some(lease)
            &&& lease.physical().id() == id
            &&& lease.head() == self._consumer.arc().head_counter().loc()
        })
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
pub(super) fn retain_claim<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>, Tracked(extra): Tracked<Option<&Checkout>>,
)
    -> ((acquired, token, refused): Retained<T, S>)
    requires consumer.permits_shared(extra),
    ensures
        acquired == token@.is_some(),
        acquired ==> owner(token@.unwrap()) == *consumer,
        !acquired ==> (refused@ matches Some(refusal) && refusal.flag() == consumer.arc().claim_flag()
            && refusal.cell() == consumer.arc().claim_cell()),
    opens_invariants [claim_namespace()]
    no_unwind
{
    proof {
        Multi::permits_shared_ownership();
        consumer.expose_mc_protocol();
    }
    let (acquired, Tracked(right), Tracked(refused), _) = consumer.try_take_claim(
        Tracked(extra), Tracked(ViewSeen::new()), Tracked(None),
    );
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
    let tracked mut exclusive = None;
    let tracked mut view = claim._right.1;
    let receipt = consumer.release_claim_right(Tracked(claim._right), Tracked(&mut view), Tracked(&mut exclusive));
    proof { progress._completed = progress._completed.push(*consumer); }
    receipt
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

trait DiscardClaimed<T, S: SlotStorage<T>> {
    fn discard_step(
        consumer: &Consumer<T, Multi, S>,
        Tracked(claim): Tracked<Claim<T, S>>,
        Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
    ) -> (next: Tracked<Claim<T, S>>)
        requires
            owner(claim) == *consumer,
            old(progress).next_is(*consumer),
            old(progress).is_clearing(),
        ensures
            owner(next@) == *consumer,
            forall |receipt: FlagReleased| #[trigger] next@.released_by(receipt) ==> claim.released_by(receipt),
            final(progress).is_clearing(),
            final(progress).expected() == old(progress).expected(),
            final(progress).completed() == old(progress).completed().push(*consumer),
        opens_invariants any;
}

#[inline]
pub(super) fn discard_claimed<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(claim): Tracked<Claim<T, S>>,
    Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
) -> (next: Tracked<Claim<T, S>>)
    requires
        owner(claim) == *consumer,
        old(progress).next_is(*consumer),
        old(progress).is_clearing(),
    ensures
        owner(next@) == *consumer,
        forall |receipt: FlagReleased| #[trigger] next@.released_by(receipt) ==> claim.released_by(receipt),
        final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants any
{
    <Consumer<T, Multi, S> as DiscardClaimed<T, S>>::discard_step(
        consumer, Tracked(claim), Tracked(progress),
    )
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> DiscardClaimed<T, S> for Consumer<T, Multi, S> {
    #[inline(always)]
    fn discard_step(
        consumer: &Consumer<T, Multi, S>,
        _claim: Tracked<Claim<T, S>>,
        _progress: Tracked<&mut Progress<Consumer<T, Multi, S>>>,
    ) -> Tracked<Claim<T, S>> {
        proof_decl! {
            let tracked claim = _claim.get();
            let tracked progress = _progress.get();
            use_type_invariant(&claim);
            Multi::permits_shared_ownership();
            consumer.bind_arc();
            consumer.expose_mc_protocol();
            (&*consumer.core).expose_consumer_mode();
            let ghost orig_right = claim._right;
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (raw_claim, mut op_view, Ghost(head_id), mut active, mut reader) =
                (&*consumer.core).unpark_mc_active(claim._right, c1, c2, c3, c4);
            let ghost after_unpark = op_view@;
        }
        let mut discard = verus_exec_expr! { |_x: T| {} };
        let mut never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
        // SAFETY: the held claim keeps this caller the exclusive consumer throughout the drain.
        unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view), Tracked(None)
                => (_, _, _, _, _)
            }
            consumer
                .core
                .sc_drain(&mut discard, &mut never_stop, u64::MAX);
        }
        proof_decl! {
            let ghost after_drain = op_view@;
            ThreadView::contains_trans(after_drain, after_unpark, raw_claim@.2);
            if (&*consumer.core).consumer_mode() is LiveMp {
                ThreadView::contains_trans(after_drain, after_unpark, reader.unwrap()@.seen);
            }
            let tracked p1 = create_open_invariant_credit();
            let tracked p2 = create_open_invariant_credit();
            let tracked p3 = create_open_invariant_credit();
            let tracked returned = (&*consumer.core).park_mc_active(
                raw_claim, head_id, active, reader, &mut op_view, p1, p2, p3,
            );
            ThreadView::contains_trans(op_view@, after_drain, after_unpark);
            assert forall |receipt: FlagReleased|
                #[trigger] (Claim { _consumer: *consumer, _right: returned }).released_by(receipt)
                implies claim.released_by(receipt) by {
                ThreadView::contains_trans(receipt.store().message_view, returned.1@, orig_right.1@);
            };
            progress._completed = progress._completed.push(*consumer);
            let tracked next_claim = Claim { _consumer: *consumer, _right: returned };
        }
        verus_exec_expr! { Tracked(next_claim) }
    }
}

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
