// verus: proven
//! Parked-roster exclusions from the affine actors held by checked-out payments.

use super::{DebtCustody, DebtKey, DebtState};
use crate::pool::banked_lifo::trusted::backings::{BackingState, FirstPosition, FirstPositionKind};
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};
use crate::pool::banked_lifo::trusted::{SlotActor, UniqueKeyValueToken};
use vstd::prelude::*;

verus! {

impl DebtCustody {
    proof fn payer<'a>(
        tracked state: &DebtState, tracked backing: &'a BackingState, key: DebtKey,
    ) -> (tracked actor: &'a SlotActor)
        requires
            state.0.id() == state.1.0.instance_id(), backing.0.id() == state.0.backing(),
            backing.1.0.instance_id() == backing.0.id(),
            state.1.0.value().paying.dom().contains(key), state.1.0.value().paying[key].actor.is_some(),
        ensures
            Some(*actor) == state.1.0.value().paying[key].actor,
            actor.instance_id() == backing.0.catalog(), actor.value().can_pay_debt(),
            backing.1.0.value().first_positions.get(actor.key()) == Some(FirstPosition {
                occupation: state.1.0.value().paying[key].units.publication.value().binding.occupation,
                kind: FirstPositionKind::Payment(key), actor: *actor,
            }),
    {
        state.1.0.value().paying[key].units.project_occupation();
        let tracked ticket = state.0.payment_ticket(key, &state.1.0);
        backing.0.check_first_ticket(ticket.key(), ticket.value(), &backing.1.0, ticket);
        backing.0.borrow_first_actor(ticket.key(), &backing.1.0)
    }

    pub(in crate::pool::banked_lifo) proof fn exclude_owned_actor(
        tracked state: &DebtState, tracked backing: &BackingState, tracked actor: &mut SlotActor, keys: Set<DebtKey>,
    )
        requires
            backing.0.id() == state.0.backing(), backing.1.0.instance_id() == backing.0.id(),
            state.0.id() == state.1.0.instance_id(),
            keys.subset_of(state.1.0.value().paying.dom()), actor.instance_id() == backing.0.catalog(),
        ensures
            *final(actor) == *old(actor),
            forall|key: DebtKey| #[trigger] keys.contains(key) ==> {
                let payer = state.1.0.value().paying[key].actor;
                payer.is_some() ==>
                    payer.unwrap().key() != old(actor).key()
            },
        decreases keys.len(),
    {
        if !keys.is_empty() {
            let key = keys.choose();
            let payer = state.1.0.value().paying[key].actor;
            if payer.is_some() {
                let tracked paying = Self::payer(state, backing, key);
                actor.unique(paying);
            }
            let remaining = keys.remove(key);
            Self::exclude_owned_actor(state, backing, actor, remaining);
            assert forall|other: DebtKey| #[trigger] keys.contains(other) && other != key
                implies remaining.contains(other) by {};
        }
    }

    pub(in crate::pool::banked_lifo) proof fn unparked_payers(
        tracked state: &DebtState, tracked backing: &BackingState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        keys: Set<DebtKey>,
    )
        requires
            backing.0.id() == state.0.backing(), backing.1.0.instance_id() == backing.0.id(),
            state.0.id() == state.1.0.instance_id(), parked.instance_id() == catalog.id(),
            backing.0.catalog() == catalog.id(),
            keys.subset_of(state.1.0.value().paying.dom()),
        ensures forall|key: DebtKey| #[trigger] keys.contains(key) ==> {
            let actor = state.1.0.value().paying[key].actor;
            &&& actor.is_some() && actor.unwrap().instance_id() == catalog.id()
            &&& {
                    let id = actor.unwrap().key();
                    &&& id < catalog.capacity() && !parked.value().dom().contains(id)
                    &&& backing.1.0.value().first_positions.get(id) == Some(FirstPosition {
                        occupation: state.1.0.value().paying[key].units.publication.value().binding.occupation,
                        kind: FirstPositionKind::Payment(key), actor: actor.unwrap(),
                    })
                }
        },
        decreases keys.len(),
    {
        if !keys.is_empty() {
            let key = keys.choose();
            let actor = state.1.0.value().paying[key].actor;
            Self::project_ledger(state);
            assert(actor.is_some());
            {
                let tracked payer = Self::payer(state, backing, key);
                catalog.payer_unparked(payer.key(), payer.value(), payer, parked);
            }
            let remaining = keys.remove(key);
            Self::unparked_payers(state, backing, catalog, parked, remaining);
            assert forall|other: DebtKey| #[trigger] keys.contains(other) && other != key
                implies remaining.contains(other) by {};
        }
    }
}

} // verus!
