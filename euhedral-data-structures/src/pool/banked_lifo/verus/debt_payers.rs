// verus: proven
//! Parked-roster exclusions from the affine actors held by checked-out payments.

use super::{DebtCustody, DebtKey, DebtState};
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};
use crate::pool::banked_lifo::trusted::{SlotActor, UniqueKeyValueToken};
use vstd::prelude::*;

verus! {

impl DebtCustody {
    pub(in crate::pool::banked_lifo) proof fn exclude_owned_actor(
        tracked state: &DebtState, tracked actor: &mut SlotActor, keys: Set<DebtKey>,
    )
        requires
            state.0.id() == state.1.instance_id(),
            keys.subset_of(state.1.value().paying.dom()),
        ensures
            *final(actor) == *old(actor),
            forall|key: DebtKey| #[trigger] keys.contains(key) ==> {
                let payer = state.1.value().paying[key].actor;
                payer.is_some() ==>
                    (payer.unwrap().instance_id(), payer.unwrap().key()) != (old(actor).instance_id(), old(actor).key())
            },
        decreases keys.len(),
    {
        if !keys.is_empty() {
            let key = keys.choose();
            let payer = state.1.value().paying[key].actor;
            if payer.is_some() {
                let tracked paying = state.0.payment_actor(key, payer.unwrap(), &state.1);
                actor.unique(paying);
            }
            let remaining = keys.remove(key);
            Self::exclude_owned_actor(state, actor, remaining);
            assert forall|other: DebtKey| #[trigger] keys.contains(other) && other != key
                implies remaining.contains(other) by {};
        }
    }

    pub(in crate::pool::banked_lifo) proof fn unparked_payers(
        tracked state: &DebtState, tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors,
        keys: Set<DebtKey>,
    )
        requires
            state.0.id() == state.1.instance_id(), parked.instance_id() == catalog.id(),
            keys.subset_of(state.1.value().paying.dom()),
        ensures forall|key: DebtKey| #[trigger] keys.contains(key) ==> {
            let actor = state.1.value().paying[key].actor;
            actor.is_some() && actor.unwrap().instance_id() == catalog.id()
                ==> actor.unwrap().key() < catalog.capacity() && !parked.value().dom().contains(actor.unwrap().key())
        },
        decreases keys.len(),
    {
        if !keys.is_empty() {
            let key = keys.choose();
            let actor = state.1.value().paying[key].actor;
            if actor.is_some() && actor.unwrap().instance_id() == catalog.id() {
                let tracked payer = state.0.payment_actor(key, actor.unwrap(), &state.1);
                catalog.payer_unparked(payer.key(), payer.value(), payer, parked);
            }
            let remaining = keys.remove(key);
            Self::unparked_payers(state, catalog, parked, remaining);
            assert forall|other: DebtKey| #[trigger] keys.contains(other) && other != key
                implies remaining.contains(other) by {};
        }
    }
}

} // verus!
