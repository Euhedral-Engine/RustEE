// verus: trusted
//! Atomic claim transfer and draining under an exclusive consumer claim.

#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::belongs_to;
#[cfg(verus_keep_ghost)]
use super::super::super::consumer_claim::claim_namespace;
use super::super::super::consumer_claim::{Checkout, ConsumerRight, FlagRefused, FlagReleased};
use super::super::{Consumer, Multi, SlotStorage};
use super::ConsumerClaims;
use crate::queues::consumer_claim::McIdle;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard::Payment;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::MpPublications;
#[cfg(verus_keep_ghost)]
pub use crate::queues::verus::cleared::ClearedPrefix;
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

#[cfg(verus_keep_ghost)]
pub(in crate::queues) type Reservation = Option<(McIdle, ViewSeen)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type Reservation = ();
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type Known<'a, T> = Option<&'a MpPublications<T>>;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type ClearPublications<'a, T> = Map<int, &'a MpPublications<T>>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type ClearPublications<'a, T> = Map<int, &'a core::marker::PhantomData<T>>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type Known<'a, T> = Option<&'a core::marker::PhantomData<T>>;
#[cfg(not(verus_keep_ghost))]
pub type ClearedPrefix<T, S> = core::marker::PhantomData<fn() -> (T, S)>;

verus! {

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(super) tracked struct Claim<T, S: SlotStorage<T>> {
    ghost _consumer: Consumer<T, Multi, S>,
    ghost _initial: bool,
    tracked _right: ConsumerRight,
    tracked _exclusive: Option<Checkout>,
}

impl<T, S: SlotStorage<T>> Claim<T, S> {
    pub(super) closed spec fn reserved(&self) -> bool { self._exclusive.is_some() }

    /// Only the claim created by the successful atomic attempt has its original lease.
    pub(super) closed spec fn fresh(&self) -> bool {
        &&& self._initial
        &&& self._right.2.is_some()
    }

    pub(super) closed spec fn acquired_head(&self) -> int {
        self._right.2.unwrap().physical()@.published
    }

    pub(super) proof fn unchanged_on_release(&self, receipt: FlagReleased)
        requires self.fresh(), self.returned_by(receipt),
        ensures receipt.spsc_progress() matches Some(p) && p.0 == self.acquired_head(),
    {}

    pub(super) closed spec fn accepted(&self, input: Reservation) -> bool {
        &&& self.reserved() == input.is_some()
        &&& (input matches Some((idle, seen)) ==> {
            &&& self._right.1@.contains(seen@)
            &&& self._right.2 matches Some(lease) && lease.physical()@.published == idle.published()
        })
    }

    pub(super) proof fn reservation_matches(&self, input: Reservation)
        requires self.accepted(input),
        ensures self.reserved() == input.is_some(),
    {}

    pub(super) proof fn identify_start(&self, input: Reservation, start: int, before: ThreadView)
        requires self.accepted(input), self.started(start, before), input.is_some(),
        ensures start == input.unwrap().0.published(), before.contains(input.unwrap().1@),
    {}

    pub(super) open spec fn renewed(&self, receipt: FlagReleased, output: Option<McIdle>) -> bool {
        &&& self.reserved() == output.is_some()
        &&& (output matches Some(idle) ==> {
            &&& owner(*self).reserved_consumption(idle)
            &&& receipt.spsc_progress() matches Some(p) && p.0 == idle.published()
            &&& self.covers(idle.seen())
        })
    }

    pub(super) closed spec fn covers(&self, later: ThreadView) -> bool {
        later.contains(self._right.1@)
    }

    pub(super) closed spec fn released_by(&self, receipt: FlagReleased) -> bool {
        &&& receipt.flag() == self._consumer.arc().claim_flag()
        &&& receipt.cell() == self._consumer.arc().claim_cell()
        &&& receipt.acquired() == self._right.0@.0
        &&& receipt.store().timestamp > self._right.0@.0
        &&& receipt.store().order == Ordering::Release
        &&& receipt.store().message_view.contains(self._right.1@)
    }

    pub(super) proof fn release_stamp(&self, receipt: FlagReleased)
        requires self.released_by(receipt),
        ensures receipt.acquired() < receipt.stamp(),
    {
        receipt.bind_stamp();
    }

    pub(super) open spec fn started(&self, pos: int, before: ThreadView) -> bool {
        &&& self.fresh()
        &&& self.acquired_head() == pos
        &&& self.began_in(before)
    }

    pub(super) closed spec fn began_in(&self, before: ThreadView) -> bool {
        before == self._right.1@
    }

    pub(super) closed spec fn returned_by(&self, receipt: FlagReleased) -> bool {
        &&& self.released_by(receipt)
        &&& (self._right.2 matches Some(lease) ==> receipt.spsc_progress() matches Some(p)
            && p.0 == lease.physical()@.published)
    }

    #[verifier::type_invariant]
    closed spec fn bound(&self) -> bool {
        &&& self._consumer.arc().has_mc_consumer_protocol()
        &&& (self._exclusive matches Some(pass) ==> {
            &&& self._consumer.arc().mc_lock_spec().reader_role()
            &&& pass.id() == self._consumer.arc().mc_lock_spec().checkout_id()
            &&& pass@.is_none()
            &&& self._right.2.is_some()
        })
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
    Tracked(input): Tracked<Reservation>,
    Tracked(peer): Tracked<crate::queues::consumer_claim::HeldClaim<'_>>,
)
    -> ((acquired, token, refused): Retained<T, S>)
    requires
        peer matches Some(other) ==> other.id() == consumer.queue_id() && other@.1,
        input.is_none() ==> consumer.permits_shared(extra),
        input matches Some((idle, _)) ==> consumer.reserved_consumption(idle),
    ensures
        peer.is_some() ==> !acquired,
        acquired == token@.is_some(),
        input.is_some() ==> acquired,
        acquired ==> token@.unwrap().fresh(),
        acquired ==> token@.unwrap().accepted(input),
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
    let tracked (idle, start) = match input {
        Some((idle, view)) => (Some(idle), view),
        None => (None, ViewSeen::new()),
    };
    let (acquired, Tracked(right), Tracked(refused), Tracked(exclusive)) = consumer.try_take_claim(
        Tracked(extra), Tracked(start), Tracked(idle), Tracked(peer),
    );
    let tracked token = if acquired {
        Some(Claim { _consumer: *consumer, _initial: true, _right: right.tracked_unwrap(), _exclusive: exclusive })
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
) -> (receipt: Tracked<(FlagReleased, Option<McIdle>)>)
    requires owner(claim) == *consumer, old(progress).next_is(*consumer), !old(progress).is_clearing(),
    ensures
        claim.released_by(receipt@.0),
        claim.returned_by(receipt@.0),
        claim.renewed(receipt@.0, receipt@.1),
        receipt@.0.flag() == consumer.arc().claim_flag(), receipt@.0.cell() == consumer.arc().claim_cell(),
        !final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants [claim_namespace()]
    no_unwind
{
    proof { use_type_invariant(&claim); }
    let tracked mut exclusive = claim._exclusive;
    let tracked mut view = claim._right.1;
    let Tracked(receipt) = consumer.release_claim_right(Tracked(claim._right), Tracked(&mut view), Tracked(&mut exclusive));
    proof {
        consumer.expose_consumption(None);
        progress._completed = progress._completed.push(*consumer);
    }
    let tracked next = if let Some(pass) = exclusive {
        let tracked idle = McIdle::after_release(pass, view, receipt.copy_observation());
        Some(idle)
    } else { None };
    Tracked((receipt, next))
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

type Discarded<T, S> = Tracked<(Claim<T, S>, ClearedPrefix<T, S>)>;

trait DiscardClaimed<T, S: SlotStorage<T>> {
    fn discard_step(
        consumer: &Consumer<T, Multi, S>,
        Tracked(claim): Tracked<Claim<T, S>>,
        Tracked(progress): Tracked<&mut Progress<Consumer<T, Multi, S>>>,
        Tracked(known): Tracked<Known<'_, T>>,
    ) -> (next: Discarded<T, S>)
        requires
            claim.fresh(),
            owner(claim) == *consumer,
            old(progress).next_is(*consumer),
            old(progress).is_clearing(),
        ensures
            owner(next@.0) == *consumer,
            claim.started(next@.1.start, next@.1.before),
            next@.1.contiguous(consumer),
            next@.1.stopped_before_unseen(consumer, known, next@.1.before),
            next@.0.reserved() == claim.reserved(),
            forall |later: ThreadView| #[trigger] next@.0.covers(later) ==> later.contains(next@.1.after),
            forall |receipt: FlagReleased| #[trigger] next@.0.returned_by(receipt)
                ==> claim.released_by(receipt) && next@.1.released(receipt),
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
    Tracked(known): Tracked<Known<'_, T>>,
) -> (next: Discarded<T, S>)
    requires
        claim.fresh(),
        owner(claim) == *consumer,
        old(progress).next_is(*consumer),
        old(progress).is_clearing(),
    ensures
        owner(next@.0) == *consumer,
        claim.started(next@.1.start, next@.1.before),
        next@.1.contiguous(consumer),
        next@.1.stopped_before_unseen(consumer, known, next@.1.before),
        next@.0.reserved() == claim.reserved(),
        forall |later: ThreadView| #[trigger] next@.0.covers(later) ==> later.contains(next@.1.after),
        forall |receipt: FlagReleased| #[trigger] next@.0.returned_by(receipt)
            ==> claim.released_by(receipt) && next@.1.released(receipt),
        final(progress).is_clearing(),
        final(progress).expected() == old(progress).expected(),
        final(progress).completed() == old(progress).completed().push(*consumer),
    opens_invariants any
{
    <Consumer<T, Multi, S> as DiscardClaimed<T, S>>::discard_step(
        consumer, Tracked(claim), Tracked(progress), Tracked(known),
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
        _known: Tracked<Known<'_, T>>,
    ) -> Discarded<T, S> {
        proof_decl! {
            let tracked claim = _claim.get();
            let tracked progress = _progress.get();
            let tracked known = _known.get();
            let tracked visible = match known {
                Some(pubs) => Some(&pubs.entries),
                None => None,
            };
            use_type_invariant(&claim);
            Multi::permits_shared_ownership();
            consumer.bind_arc();
            consumer.expose_mc_protocol();
            consumer.expose_ready_flags();
            (&*consumer.core).expose_consumer_mode();
            let ghost orig_right = claim._right;
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (raw_claim, mut op_view, Ghost(head_id), mut active, mut reader) =
                (&*consumer.core).unpark_mc_active(claim._right, c1, c2, c3, c4);
            let ghost after_unpark = op_view@;
            let ghost start = crate::queues::core::assembly::unified_front_ticket(
                &*consumer.core, active, reader,
            );
            let tracked claims;
            let ghost trace;
            let tracked empty;
            let tracked pubs;
            let tracked head;
        }
        let mut discard = verus_exec_expr! { |_x: T| {} };
        let mut never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
        // SAFETY: the held claim keeps this caller the exclusive consumer throughout the drain.
        let _count = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view), Tracked(visible), Tracked(&mut Payment { value: None })
                => (Tracked(claims), Ghost(trace), Tracked(empty), Tracked(pubs), Tracked(head))
            }
            consumer
                .core
                .sc_drain(&(), &mut discard, &mut never_stop, u64::MAX)
        };
        proof_decl! {
            let ghost after_drain = op_view@;
            if trace.checked.len() > _count as int {
                let ghost c = trace.checked[_count as int];
                let ghost v = choose |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2);
                assert(c.0 == never_stop && c.2);
                assert(call_ensures(never_stop, (v,), true));
                assert(false);
            }
            if consumer.mp_ready() && _count < u64::MAX {
                if let Some(pubs) = known {
                    pubs.expose_visibility(consumer, start + _count as int, after_unpark);
                }
            }
            let tracked vacancy = if consumer.mp_ready() && _count < u64::MAX {
                Some(active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take())
            } else { None };
            let tracked batch = ClearedPrefix::from_drain(
                consumer, start, _count, after_unpark, after_drain, trace,
                claims, empty, pubs, vacancy, head,
            );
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
                #[trigger] (Claim { _consumer: *consumer, _initial: false, _right: returned, _exclusive: claim._exclusive }).returned_by(receipt)
                implies claim.released_by(receipt) && batch.released(receipt) by {
                ThreadView::contains_trans(receipt.store().message_view, returned.1@, after_drain);
                ThreadView::contains_trans(receipt.store().message_view, returned.1@, orig_right.1@);
            };
            assert forall |later: ThreadView| #[trigger] later.contains(returned.1@)
                implies later.contains(after_drain) by {
                ThreadView::contains_trans(later, returned.1@, after_drain);
            };
            progress._completed = progress._completed.push(*consumer);
            let tracked next_claim = Claim { _consumer: *consumer, _initial: false, _right: returned, _exclusive: claim._exclusive };
        }
        verus_exec_expr! { Tracked((next_claim, batch)) }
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
