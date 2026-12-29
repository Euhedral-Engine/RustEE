// verus: proven
//! Outstanding obligations and checked-out predecessor payments at a cohort RMW.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::backings::{
    AccountBook, BackingPred, BackingState, CountDebit, FirstPosition, FirstPositionKind,
};
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtDischarged, DebtInvariant, DebtKey, DebtLedger, DebtPayment,
    DebtState,
};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::refs_model::{DebtAcknowledgment, RecordPublication};
use crate::pool::banked_lifo::trusted::root_records::{CohortMessage, PublicationKey, exact_debt};
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};

verus! {

pub(in crate::pool::banked_lifo) tracked struct PredecessorCensus {
    ghost root: CohortRoots::messages,
    ghost records: Option<bitmap_inventory::samples>,
    ghost ledger: DebtLedger,
    ghost registry: (InstanceId, InstanceId, InstanceId),
    ghost catalog: InstanceId,
    ghost capacity: u32,
    ghost parked: Map<nat, nat>,
    ghost positions: Map<nat, FirstPosition>,
}

impl PredecessorCensus {
    pub(in crate::pool::banked_lifo) closed spec fn ledger(self) -> DebtLedger { self.ledger }

    pub(in crate::pool::banked_lifo) closed spec fn root(self) -> CohortRoots::messages { self.root }

    pub(in crate::pool::banked_lifo) closed spec fn revision(self) -> Revision { Revision::of(self.records.unwrap()) }

    pub(in crate::pool::banked_lifo) open spec fn occupation(self, key: DebtKey) -> Option<OccupationId> {
        let ledger = self.ledger();
        if ledger.origins.dom().contains(key) && ledger.origins[key].units.is_some() {
            Some(ledger.origins[key].units.unwrap().publication.value().binding.occupation)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn live_outstanding(self, key: DebtKey) -> bool {
        let occupation = self.occupation(key);
        &&& !self.ledger().paid.dom().contains(key)
        &&& occupation.is_some()
        &&& self.revision().has_occupation(occupation.unwrap())
    }

    pub(in crate::pool::banked_lifo) open spec fn root_outstanding(self, root: CohortMessage) -> Option<(DebtKey, OccupationId)> {
        if root == self.root().value() && root.debt.is_some() && root.identity.is_some()
            && self.live_outstanding(root.identity.unwrap())
        {
            let key = root.identity.unwrap();
            Some((key, self.occupation(key).unwrap()))
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn live_remainder(self, key: DebtKey) -> Option<(PublicationKey, RecordPublication)> {
        let ledger = self.ledger();
        if ledger.discharged.dom().contains(key) && ledger.discharged[key].bitmap_receipt().is_none()
            && self.revision().has_occupation(ledger.discharged[key].units().publication.value().binding.occupation)
        {
            let paid = ledger.discharged[key].units();
            Some(((paid.publication.instance_id(), paid.birth), paid.publication.value()))
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn live_payment(self, key: DebtKey) -> bool {
        let occupation = self.occupation(key);
        &&& self.ledger().paying.dom().contains(key)
        &&& occupation.is_some()
        &&& self.revision().has_occupation(occupation.unwrap())
    }

    /// A held payment is in the ledger as paid and paying, unchanged.
    pub(in crate::pool::banked_lifo) closed spec fn holds_payment(self, payment: DebtPayment) -> bool {
        &&& self.ledger.paying.get(payment.key()) == Some(payment.value())
        &&& self.ledger.paid.dom().contains(payment.key())
    }

    pub(in crate::pool::banked_lifo) closed spec fn first_positions(self) -> Map<nat, FirstPosition> { self.positions }

    pub(in crate::pool::banked_lifo) closed spec fn payers_at(
        self, catalog: InstanceId, capacity: u32, parked: Map<nat, nat>,
    ) -> bool {
        &&& (self.catalog, self.capacity, self.parked) == (catalog, capacity, parked)
        &&& forall|key: DebtKey| #[trigger] self.ledger().paying.dom().contains(key) ==> {
            let actor = self.ledger().paying[key].actor;
            &&& actor.is_some() && actor.unwrap().instance_id() == catalog
            &&& {
                let id = actor.unwrap().key();
                &&& id < capacity && !parked.dom().contains(id)
                &&& self.first_positions().get(id) == Some(FirstPosition {
                    occupation: self.ledger().paying[key].units.publication.value().binding.occupation,
                    kind: FirstPositionKind::Payment(key), actor: actor.unwrap(),
                })
            }
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn payment_position(
        self, key: DebtKey,
    ) -> Option<((nat, nat), OccupationId)> {
        if self.live_payment(key) {
            let actor = self.ledger().paying[key].actor;
            if actor.is_some() && actor.unwrap().instance_id() == self.catalog {
                Some(((actor.unwrap().key(), 0nat), self.occupation(key).unwrap()))
            } else { None }
        } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_payment_position(
        self, key: DebtKey, catalog: InstanceId, capacity: u32, parked: Map<nat, nat>,
    )
        requires self.payers_at(catalog, capacity, parked),
        ensures
            self.ledger().paying.dom().contains(key) ==> self.ledger().paying[key].actor.is_some()
                && self.ledger().paying[key].actor.unwrap().instance_id() == catalog,
            self.payment_position(key).is_some() == self.live_payment(key),
            self.payment_position(key).is_some() == (self.live_payment(key)
                && self.ledger().paying[key].actor.is_some()
                && self.ledger().paying[key].actor.unwrap().instance_id() == catalog),
            self.payment_position(key).is_some() ==> {
                &&& self.payment_position(key).unwrap().0 == (self.ledger().paying[key].actor.unwrap().key(), 0nat)
                &&& self.payment_position(key).unwrap().0.0 < capacity
                &&& !parked.dom().contains(self.payment_position(key).unwrap().0.0)
                &&& Some(self.payment_position(key).unwrap().1) == self.occupation(key)
                &&& self.first_positions().get(self.payment_position(key).unwrap().0.0) == Some(FirstPosition {
                    occupation: self.ledger().paying[key].units.publication.value().binding.occupation,
                    kind: FirstPositionKind::Payment(key), actor: self.ledger().paying[key].actor.unwrap(),
                })
            },
    {}

    pub(in crate::pool::banked_lifo) proof fn distinct_payment_positions(
        self, first: DebtKey, second: DebtKey, registry: InstanceId,
    )
        requires
            self.ledger().registered(registry), first != second,
            self.payment_position(first).is_some(), self.payment_position(second).is_some(),
        ensures self.payment_position(first).unwrap().0 != self.payment_position(second).unwrap().0,
    {}

    pub(in crate::pool::banked_lifo) closed spec fn at(
        self, root: CohortRoots::messages, records: bitmap_inventory::samples,
        registry: (InstanceId, InstanceId, InstanceId),
    ) -> bool {
        &&& self.selected(root, registry) && self.records == Some(records)
    }

    pub(super) closed spec fn selected(
        self, root: CohortRoots::messages, registry: (InstanceId, InstanceId, InstanceId),
    ) -> bool {
        &&& self.root == root && self.registry == registry
        &&& self.ledger().registered(registry.0)
        &&& root.value().debt.is_some() ==> {
            &&& root.value().identity.is_some()
            &&& self.ledger().origins.get(root.value().identity.unwrap()) == root.value().debt
        }
    }

    pub(in crate::pool::banked_lifo) proof fn project(
        self, root: CohortRoots::messages, records: bitmap_inventory::samples,
        registry: (InstanceId, InstanceId, InstanceId),
    )
        requires self.at(root, records, registry),
        ensures
            self.root() == root, self.revision() == Revision::of(records),
            self.ledger().registered(registry.0),
            root.value().debt.is_some() ==> {
                &&& root.value().identity.is_some()
                &&& self.ledger().origins.get(root.value().identity.unwrap()) == root.value().debt
            },
    {}

    /// Only a winner for this exact committed publication excludes its
    /// unpaid predecessor. The payer may still hold the checked-out units.
    pub(in crate::pool::banked_lifo) open spec fn confirms(
        self, winner: Option<&DebtAcknowledgment>, sampled: CohortRoots::messages,
    ) -> bool {
        let current = sampled.value();
        winner.is_some() && current.debt.is_some() && current.identity.is_some()
            && winner.unwrap().matches(current.identity.unwrap()) ==> {
                &&& self.ledger().paid.dom().contains(current.identity.unwrap())
                &&& self.root_outstanding(current).is_none()
            }
    }

    /// Capture every actual retirement before observing the bitmap.
    /// A survivor has a debit in the same count registry. A final
    /// release has a receipt for the old occupation, even after reuse.
    proof fn capture(
        tracked state: &DebtState, tracked backing: &BackingState, keys: Set<DebtKey>,
    ) -> (tracked receipts: Map<DebtKey, bitmap_inventory::samples>)
        requires
            state.0.id() == state.1.0.instance_id(), BackingPred::well_formed(*backing, state.0.backing()),
            keys.subset_of(state.1.0.value().discharged.dom()),
        ensures
            forall|key: DebtKey| #[trigger] keys.contains(key) ==> {
                let done = state.1.0.value().discharged[key];
                if done.bitmap_receipt().is_some() {
                    &&& receipts.get(key) == done.bitmap_receipt()
                    &&& done.units().occupation().returned_by(receipts[key])
                } else {
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
                }
            },
        decreases keys.len(),
    {
        if keys.is_empty() {
            Map::tracked_empty()
        } else {
            let key = keys.choose();
            let rest = keys.remove(key);
            let tracked mut receipts = Self::capture(state, backing, rest);
            let tracked seal = state.0.recorded_seal(key, &state.1.0);
            seal.account_at(backing);
            let tracked result = seal.clone_bitmap_sample();
            if result.is_some() {
                receipts.tracked_insert(key, result.tracked_unwrap());
            }
            assert forall|id: DebtKey| #[trigger] keys.contains(id) implies {
                let done = state.1.0.value().discharged[id];
                if done.bitmap_receipt().is_some() {
                    &&& receipts.get(id) == done.bitmap_receipt()
                    &&& done.units().occupation().returned_by(receipts[id])
                } else {
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
                }
            } by {
                if id != key { assert(rest.contains(id)); }
            }
            receipts
        }
    }

    /// Both samples are under the backing guard. Reading the seals first
    /// lets the bitmap history rule out reuse of the very same birth.
    pub(super) proof fn attach(
        tracked self, records: bitmap_inventory::samples, winner: Option<&DebtAcknowledgment>,
    ) -> (tracked bound: Self)
        requires self.pending(), self.confirms(winner, self.root()),
        ensures
            bound.ledger() == self.ledger(), bound.root() == self.root(),
            bound.first_positions() == self.first_positions(),
            bound.confirms(winner, self.root()),
            forall|registry| #[trigger] self.selected(self.root(), registry) ==> bound.at(self.root(), records, registry),
            forall|catalog, capacity, parked| #[trigger] self.payers_at(catalog, capacity, parked)
                ==> bound.payers_at(catalog, capacity, parked),
            forall|held| #[trigger] self.holds_payment(held) ==> bound.holds_payment(held),
    {
        Self { records: Some(records), ..self }
    }

    pub(super) closed spec fn pending(self) -> bool { self.records.is_none() }

    pub(super) open spec fn witnessed_replacements(
        ledger: DebtLedger, book: AccountBook,
    ) -> bool {
        forall|serial: nat| #[trigger] book.replacements.dom().contains(serial) ==> {
            let swap = book.replacements[serial];
            let key = swap.commit.key();
            &&& ledger.origins.get(key) == Some(swap.commit.value())
            &&& book.winners.dom().contains(key) ==> ledger.paid.dom().contains(key)
        }
    }

    proof fn replacements(tracked state: &DebtState, tracked backing: &BackingState)
        requires
            state.0.id() == state.1.0.instance_id(), state.1.1.value() == state.0.id(),
            state.1.1.instance_id() == backing.0.id(), backing.1.1.1.1.0.instance_id() == backing.0.id(),
        ensures Self::witnessed_replacements(state.1.0.value(), backing.1.1.1.1.0.value()),
    {
        let tracked census = &backing.1.1.1.1.0;
        let book = census.value();
        let ledger = state.1.0.value();
        if !Self::witnessed_replacements(ledger, book) {
            let serial = choose|serial: nat| #[trigger] book.replacements.dom().contains(serial) && {
                let swap = book.replacements[serial];
                let key = swap.commit.key();
                ||| ledger.origins.get(key) != Some(swap.commit.value())
                ||| book.winners.dom().contains(key) && !ledger.paid.dom().contains(key)
            };
            let tracked commit = backing.0.replacement_at(serial, state.0.id(), census, &state.1.1);
            DebtCustody::confirm(state, commit);
            let key = commit.key();
            if book.winners.dom().contains(key) {
                let tracked receipt = backing.0.winner_at(key, census);
                DebtCustody::acknowledged(state, key, receipt);
            }
            assert(false);
        }
    }

    pub(super) proof fn read(
        tracked anchor: &CensusAnchor,
        tracked debts: &DebtInvariant, tracked current: Option<&DebtCommitted>,
        tracked history: Option<(&DebtCommitted, Option<&DebtDischarged>)>,
        tracked payment: Option<&DebtPayment>, tracked winner: Option<&DebtAcknowledgment>,
        tracked backing: &BackingState,
        tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, tracked credit: OpenInvariantCredit,
    ) -> (tracked observed: (Self, Map<DebtKey, bitmap_inventory::samples>))
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            exact_debt(if current.is_some() { Some(*current.unwrap()) } else { None },
                anchor.root().value(), debts.constant().1),
            parked.instance_id() == catalog.id(), backing.0.catalog() == catalog.id(),
            payment.is_some() ==> payment.unwrap().instance_id() == debts.constant().1,
            backing.0.id() == debts.constant().2 && backing.1.0.instance_id() == backing.0.id(),
            history.is_some() ==> {
                let (origin, paid) = history.unwrap();
                &&& origin.instance_id() == debts.constant().1
                &&& paid.is_some() ==> paid.unwrap().instance_id() == debts.constant().1
            },
        ensures
            Self::witnessed_replacements(observed.0.ledger(), backing.1.1.1.1.0.value()),
            observed.0.selected(anchor.root(), debts.constant()),
            observed.0.pending(), observed.0.root() == anchor.root(),
            forall|key: DebtKey| #[trigger] observed.0.ledger().discharged.dom().contains(key) ==> {
                let done = observed.0.ledger().discharged[key];
                if done.bitmap_receipt().is_some() {
                    &&& observed.1.get(key) == done.bitmap_receipt()
                    &&& done.units().occupation().returned_by(observed.1[key])
                } else {
                    backing.1.1.1.1.0.value().covered(CountDebit::predecessor(done.units()))
                }
            },
            observed.0.payers_at(catalog.id(), catalog.capacity(), parked.value()),
            observed.0.first_positions() == backing.1.0.value().first_positions,
            payment.is_some() ==> observed.0.holds_payment(*payment.unwrap()),
            observed.0.confirms(winner, anchor.root()),
            history.is_some() ==> {
                let (origin, paid) = history.unwrap();
                &&& observed.0.ledger().origins.get(origin.key()) == Some(origin.value())
                &&& paid.is_some() ==>
                    observed.0.ledger().discharged.get(paid.unwrap().key()) == Some(paid.unwrap().value())
            },
        opens_invariants [debts.namespace()]
    {
        let root = anchor.root();
        let ghost ledger;
        let tracked receipts;
        open_atomic_invariant_in_proof!(credit => debts.inner() => state => {
            DebtCustody::project_ledger(&state);
            Self::replacements(&state, backing);
            DebtCustody::unparked_payers(&state, backing, catalog, parked, state.1.0.value().paying.dom());
            if current.is_some() {
                let tracked commit = current.tracked_unwrap();
                DebtCustody::confirm(&state, commit);
                if winner.is_some() && winner.unwrap().matches(commit.key()) {
                    DebtCustody::acknowledged(&state, commit.key(), winner.tracked_unwrap());
                }
            }
            if payment.is_some() {
                DebtCustody::confirm_payment(&state, payment.tracked_unwrap());
            }
            if history.is_some() {
                let tracked (origin, paid) = history.tracked_unwrap();
                DebtCustody::confirm(&state, origin);
                if paid.is_some() {
                    DebtCustody::confirm_discharge(&state, paid.tracked_unwrap());
                }
            }
            ledger = state.1.0.value();
            receipts = Self::capture(&state, backing, ledger.discharged.dom());
        });
        (Self { root, records: None, ledger, registry: debts.constant(),
            catalog: catalog.id(), capacity: catalog.capacity(), parked: parked.value(),
            positions: backing.1.0.value().first_positions }, receipts)
    }
}

} // verus!
