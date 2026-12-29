// verus: proven
//! Proof that the helper released the correct occupation.

use crate::pool::banked_lifo::BankedLifo;
use crate::pool::banked_lifo::references::DebtCountRelease;
use crate::pool::banked_lifo::trusted::SlotActor;
use crate::pool::banked_lifo::trusted::backings::{
    BackingInvariant, BackingPred, BackingState, CountDebit, DebitToken, FirstPosition,
    FirstPositionKind, RetiringRoot,
};
use crate::pool::banked_lifo::trusted::debt_calls::{DebtKey, DebtPayment};
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::refs_model::{RecordDecrement, ReferenceUnits};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

/// A structural charge lives from removal or clear through the physical
/// decrement. The last release must also return that birth to the bitmap.
pub(in crate::pool::banked_lifo) tracked struct RootRetirement {
    ghost sponsor: SlotActor,
    ghost principal: nat,
    ghost released: u64,
    ghost decrement: RecordDecrement,
    tracked returned: Option<bitmap_inventory::samples>,
    tracked structural: Option<DebitToken>,
}

impl RootRetirement {
    pub closed spec fn publication(self) -> (InstanceId, nat) { self.decrement.subject.0 }
    pub closed spec fn occupation(self) -> crate::pool::banked_lifo::trusted::id_model::OccupationId {
        self.decrement.subject.1.binding.occupation
    }
    pub closed spec fn returned_at(self) -> Option<bitmap_inventory::samples> { self.returned }
    pub closed spec fn principal(self) -> CountDebit { CountDebit::structural(self.publication(), self.amount()) }
    pub closed spec fn amount(self) -> nat { self.principal }

    pub(in crate::pool::banked_lifo) proof fn returned(tracked &self)
        -> (tracked result: &bitmap_inventory::samples)
        requires self.returned_at().is_some(),
        ensures *result == self.returned_at().unwrap(),
    { self.returned.tracked_borrow() }

    /// A joint release can also pay the operation's member unit. Only
    /// its ordinary structural component covers this root's principal.
    pub closed spec fn structural(self) -> Option<DebitToken> { self.structural }

    pub open spec fn debited(self) -> bool {
        &&& self.structural().is_some() == self.returned_at().is_none()
        &&& self.structural().is_some() ==> {
            let debit = self.structural().unwrap().element();
            &&& debit.publication == self.publication()
            &&& debit.principal >= self.amount()
        }
    }

    pub closed spec fn matches_position(self, position: FirstPosition) -> bool {
        &&& self.debited()
        &&& position.actor == self.sponsor
        &&& position.kind == FirstPositionKind::Retiring(self.principal, self.publication())
        &&& position.occupation == self.decrement.subject.1.binding.occupation
        &&& 0 < self.principal <= self.released <= self.decrement.before
        &&& self.returned.is_some() == (self.decrement.before == self.released)
        &&& self.returned.is_some() ==> position.occupation.returned_by(self.returned.unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn project_position(&self, position: FirstPosition)
        requires self.matches_position(position),
        ensures
            self.debited(),
            position.occupation == self.occupation(),
            position.kind == FirstPositionKind::Retiring(self.amount(), self.publication()),
            self.principal() == CountDebit::structural(self.publication(), self.amount()),
            self.returned_at().is_some() ==> self.occupation().returned_by(self.returned_at().unwrap()),
    {}

    pub(in crate::pool::banked_lifo::custody::retirement) proof fn finish(
        lifo: &BankedLifo, tracked backing: &BackingInvariant, tracked credit: OpenInvariantCredit, tracked retiring: Option<(RetiringRoot, Ghost<nat>)>,
        tracked returned: Option<bitmap_inventory::samples>, tracked debit: Option<DebitToken>, units: ReferenceUnits,
        decrement: RecordDecrement, refs: u64, entered: ThreadView, id: usize,
    ) -> (tracked actor: Option<SlotActor>)
        requires
            lifo.record_at(id), *backing == lifo.backing@,
            retiring.is_some() ==> {
                let (hold, amount) = retiring.unwrap();
                &&& hold.protects(lifo.backing_id(), Some(units), amount@)
                &&& 0 < amount@ <= refs
                &&& returned.is_none() ==> {
                    &&& debit.is_some() && debit.unwrap().instance_id() == lifo.backing_id()
                    &&& debit.unwrap().element().publication == decrement.subject.0
                    &&& debit.unwrap().element().principal >= amount@
                }
            },
            decrement.subject == ((units.publication.instance_id(), units.birth), units.publication.value()),
            decrement.witnessed(lifo.records@[id as int].ref_count(), refs, entered),
            returned.is_some() == (decrement.before == refs),
            returned.is_some() ==> debit.is_none(),
            returned.is_some() ==> units.publication.value().binding.occupation.returned_by(returned.unwrap()),
        ensures actor.is_some() == retiring.is_some(),
            retiring.is_some() ==> actor.unwrap() == retiring.unwrap().0.actor(),
        opens_invariants [lifo.backing@.namespace()]
    {
        if retiring.is_some() {
            let tracked (hold, amount) = retiring.tracked_unwrap();
            let tracked receipt = Self {
                sponsor: hold.actor(), principal: amount@, released: refs, decrement, returned, structural: debit,
            };
            let tracked restored;
            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                if receipt.returned_at().is_none() {
                    let tracked paid = receipt.structural.tracked_borrow();
                    registered.0.recorded_debit(paid.element(), &registered.1.1.1.1.0, paid);
                    assert(registered.1.1.1.1.0.value().covered(receipt.principal()));
                }
                assert(receipt.debited());
                restored = hold.settle(&mut registered, receipt, units, amount@);
            });
            Some(restored)
        } else { None }
    }
}


/// The actual predecessor release completed, including the bitmap return when it was the last reference.
pub(in crate::pool::banked_lifo) ghost struct DebtPaymentDone {
    key: DebtKey,
    units: ReferenceUnits,
    actor: Option<SlotActor>,
    entered: ThreadView,
    decrement: RecordDecrement,
    bitmap: Option<(IdRelease, ThreadView, bitmap_inventory::samples)>,
}

/// Affine evidence issued only after releasing the checkout's original units.
pub(in crate::pool::banked_lifo) tracked struct DebtReleaseSeal {
    ghost instance: InstanceId,
    ghost done: DebtPaymentDone,
    tracked charge: Option<DebitToken>,
    tracked sample: Option<bitmap_inventory::samples>,
}

impl DebtReleaseSeal {
    /// A surviving predecessor paid all its original units. A final
    /// payment also ended the exact bitmap occupation.
    pub closed spec fn charged(self, backing: InstanceId) -> bool {
        &&& self.charge.is_some() != self.sample.is_some()
        &&& self.charge.is_some() ==> {
            &&& self.charge.unwrap().instance_id() == backing
            &&& self.charge.unwrap().element() == CountDebit::predecessor(self.done.units())
        }
        &&& self.sample.is_some() ==> self.done.units().occupation().returned_by(self.sample.unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn account_at(tracked &self, tracked backing: &BackingState)
        requires BackingPred::well_formed(*backing, backing.0.id()), self.charged(backing.0.id()),
        ensures
            self.bitmap_sample().is_some() ==> self.done().units().occupation().returned_by(self.bitmap_sample().unwrap()),
            self.bitmap_sample().is_none() ==> backing.1.1.1.1.0.value().covered(CountDebit::predecessor(self.done().units())),
    {
        if self.charge.is_some() {
            let tracked debit = self.charge.tracked_borrow();
            backing.0.recorded_debit(debit.element(), &backing.1.1.1.1.0, debit);
        }
    }

    pub closed spec fn instance_id(self) -> InstanceId { self.instance }

    pub closed spec fn done(self) -> DebtPaymentDone { self.done }

    pub closed spec fn bitmap_sample(self) -> Option<bitmap_inventory::samples> { self.sample }

    pub(in crate::pool::banked_lifo) proof fn clone_bitmap_sample(tracked &self)
        -> (tracked sample: Option<bitmap_inventory::samples>)
        ensures sample == self.bitmap_sample(),
    {
        if self.sample.is_some() {
            Some(self.sample.tracked_borrow().clone())
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo::custody::retirement) proof fn from_release(
        lifo: &BankedLifo, tracked count: DebtCountRelease, returned: Option<(IdRelease, ThreadView)>,
        tracked sample: Option<bitmap_inventory::samples>, finished: ThreadView, tracked charge: Option<DebitToken>,
    ) -> (tracked completion: (DebtPayment, Self))
        requires
            sample.is_some() == count.decrement().zero.is_some(),
            charge.is_some() != sample.is_some(),
            charge.is_some() ==> {
                &&& charge.unwrap().instance_id() == lifo.backing_id()
                &&& charge.unwrap().element() == CountDebit::predecessor(count.units())
            },
            returned.is_some() == sample.is_some(),
            returned.is_some() ==> {
                let (physical, observed) = returned.unwrap();
                &&& physical.occupation == count.units().publication.value().binding.occupation
                &&& observed.contains(count.decrement().view)
                &&& lifo.free_records.released_at_revision(count.units().publication.value().binding.key.index, physical,
                    sample.unwrap(), observed, finished)
            },
        ensures
            completion.0.instance_id() == count.instance_id() && completion.0.key() == count.key(),
            completion.0.value().units == count.units() && completion.1.instance_id() == count.instance_id(),
            completion.0.value().actor == count.actor(),
            completion.1.done().key() == count.key(), completion.1.done().units() == count.units(),
            completion.1.done().actor() == count.actor(),
            completion.1.bitmap_sample() == sample,
            completion.1.charged(lifo.backing_id()),
            completion.1.bitmap_sample() == completion.1.done().bitmap_receipt(),
            completion.1.done().witnessed(lifo, count.key(), count.units(), count.entered(), count.decrement(), returned, finished),
    {
        let ghost bitmap = if let Some((physical, observed)) = returned {
            Some((physical, observed, sample.unwrap()))
        } else { None };
        let ghost done = DebtPaymentDone {
            key: count.key(), units: count.units(), actor: count.actor(), entered: count.entered(), decrement: count.decrement(), bitmap,
        };
        let ghost instance = count.instance_id();
        count.units().project_occupation();
        (count.into_payment(), Self { instance, done, sample, charge })
    }

}

impl DebtPaymentDone {
    pub closed spec fn key(self) -> DebtKey { self.key }

    pub closed spec fn units(self) -> ReferenceUnits { self.units }

    pub closed spec fn actor(self) -> Option<SlotActor> { self.actor }

    pub closed spec fn bitmap_receipt(self) -> Option<bitmap_inventory::samples> {
        if self.bitmap.is_some() { Some(self.bitmap.unwrap().2) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_bitmap(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits, entered: ThreadView, decrement: RecordDecrement,
        returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    )
        requires self.witnessed(lifo, key, units, entered, decrement, returned, finished),
        ensures
            self.bitmap_receipt().is_some() == returned.is_some(),
            returned.is_some() == decrement.zero.is_some(),
            returned.is_some() ==> {
                let (physical, observed) = returned.unwrap();
                &&& physical.occupation == units.publication.value().binding.occupation
                &&& lifo.free_records.released_at_revision(physical.occupation.index as usize, physical,
                    self.bitmap_receipt().unwrap(), observed, finished)
            },
    {
        if returned.is_some() {
            let (physical, observed) = returned.unwrap();
            assert(lifo.free_records.released_at_revision(units.publication.value().binding.key.index, physical,
                self.bitmap_receipt().unwrap(), observed, finished));
            assert(physical.occupation.index == units.publication.value().binding.key.index);
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn witnessed(
        self, lifo: &BankedLifo, key: DebtKey, units: ReferenceUnits,
        entered: ThreadView, decrement: RecordDecrement, returned: Option<(IdRelease, ThreadView)>, finished: ThreadView,
    ) -> bool {
        let index = units.publication.value().binding.key.index;
        &&& self.key == key && self.units == units && self.entered == entered && self.decrement == decrement
        &&& returned.is_some() == decrement.zero.is_some()
        &&& returned.is_some() == self.bitmap.is_some()
        &&& self.bitmap.is_some() ==> {
            let (physical, observed, sample) = self.bitmap.unwrap();
            &&& returned == Some((physical, observed))
            &&& physical.occupation == units.publication.value().binding.occupation
            &&& observed.contains(decrement.view)
            &&& lifo.free_records.released_at_revision(index, physical, sample, observed, finished)
        }
    }
}

} // verus!
