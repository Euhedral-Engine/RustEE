// verus: proven
use vstd::prelude::*;

use super::PoolRecycler;
#[cfg(verus_keep_ghost)]
use super::object::CheckoutReceipt;
use super::queue_boundary::{Occurrence, OwnsOccurrence, QueueShared, Reservation};
#[cfg(verus_keep_ghost)]
use super::recycler::OfferObservation;
use super::recycler::RecycleAttempt;
use super::return_drop::{
    Reset, ResetCall, ReturnDisposition, catch_reset, finish_return, unwinding,
};
use crate::cleanup::{
    PanicDisposal, PanicPayload, QuietDrop, discard_panic_and_record, drop_and_record, resume,
};
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

verus! {

/// Owned `Box<T>` smart pointer that resets and returns its allocation to a pool on drop.
///
/// `Pooled<T>` is `Send` when `T: Send` and `Sync` when `T: Send + Sync`, while remaining `!Sync`
/// when `T` is `!Sync`:
///
/// ```compile_fail
/// use std::cell::Cell;
/// use euhedral_data_structures::pool::Pooled;
///
/// fn require_sync<U: Sync>() {}
/// require_sync::<Pooled<Cell<u64>>>();
/// ```
///
/// If `reset` panics during [`recycle`](Self::recycle) or [`Drop`], the `Box<T>` is dropped without
/// returning a partially reset object to the pool.
/// When automatic return is refused, `Drop` contains a panic from destroying the rejected box.
#[verifier::reject_recursive_types(T)]
pub struct Pooled<T> {
    value: Option<CheckedBox<T>>,
    recycler: PoolRecycler<Box<T>>,
    reset: Reset<T>,
    #[allow(dead_code, reason = "return credential is used only by proofs")]
    shared: Tracked<QueueShared>,
}

#[verifier::reject_recursive_types(T)]
struct CheckedBox<T> {
    boxed: Box<T>,
    #[allow(dead_code, reason = "box ownership is used only by proofs")]
    owned: Tracked<OwnsOccurrence<Box<T>>>,
}

/// The completed return path after consuming the guard's box.
#[allow(dead_code, reason = "used only in proof receipts")]
#[verifier::reject_recursive_types(T)]
pub ghost enum BoxResolution<T> {
    Offered {
        attempt: RecycleAttempt<Box<T>>,
        disposal: ReturnDisposition<Box<T>>,
        disposed_occurrence: Option<Occurrence<Box<T>>>,
    },
    ResetPanicSuppressed {
        primary: PanicPayload,
        dirty_box: QuietDrop<Box<T>>,
        primary_disposal: PanicDisposal,
        forgotten: Option<PanicPayload>,
    },
}

#[allow(dead_code, reason = "boxed return receipts are used only by proofs")]
#[verifier::reject_recursive_types(T)]
pub tracked struct BoxReturn<T> {
    pub ghost occurrence: Loc,
    pub ghost reset: ResetCall<T>,
    pub ghost reset_box: Box<T>,
    pub ghost resolution: BoxResolution<T>,
    pub tracked accepted: Option<Reservation<Box<T>>>,
}

impl<T> BoxReturn<T> {
    pub open spec fn offer_observation(self) -> Option<OfferObservation<Box<T>>> {
        match self.resolution {
            BoxResolution::Offered { attempt: RecycleAttempt::Offered { observed, .. }, .. } => Some(observed),
            _ => None,
        }
    }

    pub open spec fn matches(self, input: Box<T>, occurrence: Loc, origin: &Pooled<T>, returned: bool, automatic: bool) -> bool {
        &&& self.occurrence == occurrence
        &&& self.accepted.is_some() == returned
        &&& self.accepted == match self.offer_observation() {
            Some(observed) => observed.transfer,
            None => None,
        }
        &&& self.reset.callback == origin.reset_callback()
        &&& self.reset.input == *input
        &&& self.reset.output == *self.reset_box
        &&& match self.resolution {
            BoxResolution::Offered { attempt, disposal, disposed_occurrence } => {
                &&& if returned {
                    disposed_occurrence.is_none()
                } else {
                    disposed_occurrence == Some(Occurrence { id: occurrence, value: self.reset_box })
                }
                &&& self.reset.failure.is_none()
                &&& match attempt {
                    RecycleAttempt::NoProducer => !returned && disposal.matches(Err(self.reset_box), automatic),
                    RecycleAttempt::OwnerClosed { closed_gate, gate_history, read } => {
                        &&& closed_gate == origin.return_recycler().gate_location()
                        &&& gate_history.loc() == closed_gate
                        &&& gate_history.hist().contains_timestamp(read)
                        &&& gate_history.hist().value(read)
                        &&& !returned
                        &&& disposal.matches(Err(self.reset_box), automatic)
                    }
                    RecycleAttempt::Offered { open_gate, observed } => {
                        &&& open_gate == origin.return_recycler().gate_location()
                        &&& observed.producer == origin.return_recycler().return_producer()
                        &&& observed.ledger == origin.return_recycler().ledger_id()
                        &&& observed.accounts_for(
                            origin.return_recycler().return_queue(),
                            origin.return_recycler().return_capacity(),
                            Occurrence { id: occurrence, value: self.reset_box },
                            observed.result,
                        )
                        &&& observed.result.is_ok() == returned
                        &&& (observed.result matches Err(rejected) ==> rejected == self.reset_box)
                        &&& disposal.matches(observed.result, automatic)
                    }
                }
            }
            BoxResolution::ResetPanicSuppressed { primary, dirty_box, primary_disposal, forgotten } => {
                &&& self.reset.failure == Some(primary)
                &&& dirty_box.value == self.reset_box && dirty_box.valid()
                &&& primary_disposal.input() == primary
                &&& forgotten == primary_disposal.forgotten()
                &&& !returned
            }
        }
    }
}

impl<T> Pooled<T> {
    #[verifier::type_invariant]
    spec fn custody(&self) -> bool {
        self.shared@.id() == self.recycler.queue_credential()
    }

    pub closed spec fn boxed(&self) -> Option<Box<T>> {
        match self.value {
            Some(checked) => Some(checked.boxed),
            None => None,
        }
    }

    pub closed spec fn custody_token(&self) -> Option<OwnsOccurrence<Box<T>>> {
        match self.value {
            Some(checked) => Some(checked.owned@),
            None => None,
        }
    }

    pub closed spec fn occurrence_id(&self) -> Option<Loc> {
        match self.value {
            Some(checked) => Some(checked.owned@.occurrence().id),
            None => None,
        }
    }

    pub open spec fn originates_at(&self, queue: Loc, capacity: usize, gate: Loc, reset: Reset<T>) -> bool {
        &&& self.return_recycler().return_queue() == queue
        &&& self.return_recycler().return_capacity() == capacity
        &&& self.return_recycler().gate_id() == gate
        &&& self.reset_callback() == reset
    }

    pub open spec fn from_checkout(&self, checkout: CheckoutReceipt<Box<T>>, reset: Reset<T>) -> bool {
        &&& self.originates_at(checkout.queue, checkout.capacity, checkout.gate, reset)
        &&& checkout.item.is_some()
        &&& self.custody_token() == checkout.item
        &&& self.boxed() == Some(checkout.item.unwrap().occurrence().value)
        &&& self.occurrence_id() == Some(checkout.item.unwrap().occurrence().id)
    }

    pub open spec fn return_namespace(&self) -> int {
        self.return_recycler().namespace()
    }

    pub closed spec fn return_recycler(&self) -> PoolRecycler<Box<T>> {
        self.recycler
    }

    pub closed spec fn reset_callback(&self) -> Reset<T> {
        self.reset
    }
}

} // verus!

#[verus_verify]
impl<T> Pooled<T> {
    /// Wraps `value` so dropping the returned handle runs `reset(&mut *value)` and recycles the box.
    #[verus_spec(guard =>
        with Tracked(shared): Tracked<&QueueShared>
        requires shared.id() == recycler.queue_credential(),
        ensures guard.boxed() == Some(value), guard.return_recycler() == recycler, guard.reset_callback() == reset,
            guard.occurrence_id().is_some(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn with_reset(
        value: Box<T>,
        recycler: PoolRecycler<Box<T>>,
        reset: Reset<T>,
    ) -> Self {
        proof_decl! { let tracked owned = OwnsOccurrence::new(value); }
        proof_with! { Tracked(shared), Tracked(owned) }
        Self::with_occurrence(value, recycler, reset)
    }

    #[verus_spec(guard =>
        with Tracked(shared): Tracked<&QueueShared>, Tracked(owned): Tracked<OwnsOccurrence<Box<T>>>
        requires shared.id() == recycler.queue_credential(), owned.occurrence().value == value,
        ensures
            guard.boxed() == Some(value),
            guard.occurrence_id() == Some(owned.occurrence().id),
            guard.custody_token() == Some(owned),
            guard.return_recycler() == recycler, guard.reset_callback() == reset,
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn with_occurrence(
        value: Box<T>,
        recycler: PoolRecycler<Box<T>>,
        reset: Reset<T>,
    ) -> Self {
        proof_decl! { let tracked credential = shared.duplicate(); }
        verus_exec_expr!(Self {
            value: Some(CheckedBox {
                boxed: value,
                owned: Tracked(owned),
            }),
            recycler,
            reset,
            shared: Tracked(credential),
        })
    }

    /// Detaches the original box without running the reset callback or offering it to the pool.
    #[verus_spec(result =>
        with -> detached: Tracked<OwnsOccurrence<Box<T>>>
        requires self.boxed() is Some,
        ensures
            Some(result) == self.boxed(),
            detached@.occurrence().value == result,
            Some(detached@.occurrence().id) == self.occurrence_id(),
            forall|ledger: Loc| #[trigger] detached@.previous(ledger) == self.custody_token().unwrap().previous(ledger),
            forall|ledger: Loc, pos: nat, item: Occurrence<Box<T>>|
                #[trigger] self.custody_token().unwrap().received(ledger, pos, item)
                    ==> detached@.received(ledger, pos, item),
    )]
    #[inline]
    pub fn into_box(mut self) -> Box<T> {
        let checked = self.take_box();
        proof_decl! {
            let tracked mut owned = checked.owned.get();
            owned.update(checked.boxed);
        }
        proof_with! { |= Tracked(owned) }
        checked.boxed
    }

    /// Resets and returns the box, reporting whether the pool accepted it.
    ///
    /// # Panics
    ///
    /// Propagates a reset panic after dropping the box. During an existing unwind,
    /// quiets the reset panic and returns false.
    #[verus_spec(returned =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Tracked<BoxReturn<T>>
        requires self.boxed() is Some,
        ensures
            receipt@.matches(self.boxed().unwrap(), self.occurrence_id().unwrap(), &self, returned, false),
            receipt@.accepted matches Some(sent) ==>
                self.custody_token().unwrap().precedes(self.return_recycler().ledger_id(), sent.before.tail() as int),
    )]
    #[inline]
    pub fn recycle(mut self) -> bool {
        let boxed = self.take_box();
        proof_decl! { let tracked outcome; }
        let returned = {
            proof_with! { Tracked(view) => Tracked(outcome) }
            self.return_box(boxed, false)
        };
        proof_with! { |= Tracked(outcome) }
        returned
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> outcome: Ghost<Option<(bool, BoxReturn<T>)>>
        ensures
            final(self).boxed().is_none(),
            final(self).return_recycler() == old(self).return_recycler(),
            final(self).reset_callback() == old(self).reset_callback(),
            match old(self).boxed() {
                None => outcome@.is_none(),
                Some(input) => outcome@ matches Some((returned, receipt))
                    && receipt.matches(input, old(self).occurrence_id().unwrap(), &*old(self), returned, true)
                    && (receipt.accepted matches Some(sent) ==> old(self).custody_token().unwrap().precedes(
                        old(self).return_recycler().ledger_id(), sent.before.tail() as int)),
            },
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the destructor receipt alongside unit"
    )]
    pub(super) fn return_on_drop(&mut self) {
        proof_decl! { use_type_invariant(&*self); }
        if let Some(boxed) = self.value.take() {
            proof_decl! { let tracked receipt; }
            let _returned = {
                proof_with! { Tracked(view) => Tracked(receipt) }
                self.return_box(boxed, true)
            };
            proof_with! { |= Ghost(Some((_returned, receipt))) }
            ()
        } else {
            proof_with! { |= Ghost(None) }
            ()
        }
    }

    #[verus_spec(returned =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Tracked<BoxReturn<T>>
        ensures
            receipt@.matches(checked.boxed, checked.owned@.occurrence().id, self, returned, automatic),
            receipt@.accepted matches Some(sent) ==>
                checked.owned@.precedes(self.return_recycler().ledger_id(), sent.before.tail() as int),
    )]
    #[inline]
    fn return_box(&self, checked: CheckedBox<T>, automatic: bool) -> bool {
        let mut boxed = checked.boxed;
        proof_decl! {
            let tracked mut owned = checked.owned.get();
            let ghost occurrence = owned.occurrence().id;
        }
        let (result, _reset) = catch_reset(&mut *boxed, &self.reset);
        proof_decl! {
            let ghost reset_box = boxed;
            owned.update(boxed);
        }
        match result {
            Ok(()) => {
                proof_decl! {
                    use_type_invariant(self);
                    let tracked shared = self.shared.borrow();
                    let tracked _offer;
                }
                let offer = {
                    proof_with! { Tracked(&mut *view), Tracked(None), Tracked(Some(shared)), Tracked(owned) => Tracked(_offer) }
                    self.recycler.try_recycle(boxed)
                };
                proof_decl! { let ghost result = offer; }
                let (returned, _disposal) = finish_return(offer, automatic);
                proof_decl! {
                    assert(result.is_ok() == returned);
                    assert(result matches Err(rejected) ==> rejected == reset_box);
                    assert(_offer.attempt matches RecycleAttempt::Offered { observed, .. }
                        ==> observed.accounts_for(
                            self.recycler.return_queue(), self.recycler.return_capacity(),
                            Occurrence { id: occurrence, value: reset_box }, result,
                        ));
                    let tracked rejected = _offer.rejected;
                    let ghost disposed_occurrence;
                    if rejected.is_some() {
                        let tracked token = rejected.tracked_unwrap();
                        disposed_occurrence = Some(token.occurrence());
                    } else {
                        disposed_occurrence = None;
                    }
                    let tracked receipt = BoxReturn {
                        occurrence, reset: _reset@, reset_box,
                        accepted: _offer.accepted,
                        resolution: BoxResolution::Offered {
                            attempt: _offer.attempt, disposal: _disposal@, disposed_occurrence,
                        },
                    };
                }
                proof_with! { |= Tracked(receipt) }
                returned
            }
            Err(panic) => {
                let _dirty_box = drop_and_record(boxed);
                if unwinding() {
                    proof_decl! { let ghost primary = panic; }
                    let _disposal = discard_panic_and_record(panic);
                    proof_decl! { let tracked receipt = BoxReturn {
                        occurrence, reset: _reset@, reset_box,
                        accepted: None,
                        resolution: BoxResolution::ResetPanicSuppressed {
                            primary, dirty_box: _dirty_box@,
                            primary_disposal: _disposal@, forgotten: _disposal@.forgotten(),
                        },
                    }; }
                    proof_with! { |= Tracked(receipt) }
                    false
                } else {
                    resume(panic)
                }
            }
        }
    }

    #[verus_spec(boxed =>
        requires old(self).boxed() is Some,
        ensures
            old(self).boxed() == Some(boxed.boxed),
            old(self).occurrence_id() == Some(boxed.owned@.occurrence().id),
            old(self).custody_token() == Some(boxed.owned@),
            final(self).boxed().is_none(),
            final(self).return_recycler() == old(self).return_recycler(),
            final(self).reset_callback() == old(self).reset_callback(),
    )]
    fn take_box(&mut self) -> CheckedBox<T> {
        proof_decl! { use_type_invariant(&*self); }
        self.value
            .take()
            .expect("Pooled holds a value until consumed or dropped")
    }

    #[verus_spec(value =>
        requires self.boxed() is Some,
        ensures *value == *self.boxed().unwrap(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub(super) fn value_ref(&self) -> &T {
        match &self.value {
            Some(value) => &value.boxed,
            None => panic!("Pooled holds a value until consumed or dropped"),
        }
    }

    #[verus_spec(value =>
        requires old(self).boxed() is Some,
        ensures final(self).boxed() is Some,
            *value == *old(self).boxed().unwrap(),
            *final(value) == *final(self).boxed().unwrap(),
            final(self).occurrence_id() == old(self).occurrence_id(),
            final(self).custody_token() == old(self).custody_token(),
            final(self).return_recycler() == old(self).return_recycler(),
            final(self).reset_callback() == old(self).reset_callback(),
    )]
    #[inline]
    pub(super) fn value_mut(&mut self) -> &mut T {
        proof_decl! { use_type_invariant(&*self); }
        &mut self
            .value
            .as_mut()
            .expect("Pooled holds a value until consumed or dropped")
            .boxed
    }
}
