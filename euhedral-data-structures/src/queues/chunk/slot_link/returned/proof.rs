// verus: proven
//! A reservation retains its exact allocation through publication. The shared protocol
//! permits changes to slot publication without changing the reserved interval.

use super::Allocation;
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::sp_access::verus::TailReservation;
use crate::queues::sp_access::verus::multi_producer::custody::SlotGrant;
use crate::queues::verus::growing_physical::life::{Life, LifeKey};
use crate::queues::verus::growing_physical::parts::{LifeContext, LifeParts, SharedLife};
use crate::queues::verus::growing_physical::shares::Guarded;
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

type Record<S, C> = Guarded<<S as FrontWord>::Record, <C as Allocation<S>>::Lease>;
type Vacancy<S, C> = Guarded<<S as FrontWord>::Vacancy, <C as Allocation<S>>::Lease>;
pub(in crate::queues) type Key<S> = LifeKey<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
pub(in crate::queues) type Slots<S, C> = Life<Record<S, C>, Vacancy<S, C>, Marker<S>>;
type Context<S, C> = LifeContext<Record<S, C>, Vacancy<S, C>, Marker<S>, <C as Allocation<S>>::Protocol>;
type State<S, C> = (LifeParts<Record<S, C>, Vacancy<S, C>, Marker<S>>, <C as Allocation<S>>::Protocol);
pub(in crate::queues) type ClaimWindow<S, C> = ObjectiveInvariant<Context<S, C>, State<S, C>, SharedLife>;

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
pub(in crate::queues) tracked struct Pending<S: FrontWord, C: Allocation<S>> {
    pub tracked instance: TicketInstance,
    pub ghost key: Key<S>,
    pub ghost id: Loc,
    pub ghost generation: nat,
    pub ghost winner: TailReservation,
    pub tracked grant: (SlotGrant<C::Lease>, S::Vacancy),
    pub ghost offset: int,
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
pub(in crate::queues) tracked struct Published<S: FrontWord, C: Allocation<S>> {
    pub(super) ghost winner: TailReservation,
    pub(super) ghost offset: int,
    pub(super) ghost generation: nat,
    pub(super) ghost life: Slots<S, C>,
    pub(super) ghost before: AtomicPointsTo<Marker<S>>,
    pub(super) ghost start: ThreadView,
    pub(super) ghost release: StoreData,
    pub(super) ghost word: Marker<S>,
}

} // verus!
