// verus: proven
//! A reservation retains its exact allocation through publication. The shared protocol
//! permits changes to slot publication without changing the reserved interval.

use super::Allocation;
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::sp_access::verus::TailReservation;
use crate::queues::sp_access::verus::multi_producer::custody::SlotGrant;
use crate::queues::sp_access::verus::multi_producer::shared::{
    Batch, Grant, Sample, Shared, Window,
};
use crate::queues::verus::growing_physical::life::{Life, LifeKey};
use crate::queues::verus::growing_physical::parts::{LifeContext, LifeParts, SharedLife};
use crate::queues::verus::growing_physical::shares::Guarded;
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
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

#[allow(dead_code, reason = "receipts are retained only in the proof")]
pub(in crate::queues) type Receipts<T, S> = Map<int, Published<S, Chunk<T, S>>>;

#[allow(dead_code, reason = "the vector and reservation are frozen only for the proof")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct Prefix<T, S: SlotStorage<T>> {
    pub window: Window<T, S>,
    pub shared: Shared<T, S>,
    pub sample: Sample,
    pub batch: Batch<T, S>,
    pub granted: ThreadView,
    pub input: Seq<T>,
    pub cursor: int,
    pub count: usize,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct BatchState<'a, T, S: SlotStorage<T>> {
    pub ghost plan: Prefix<T, S>,
    pub tracked shared: &'a Shared<T, S>,
    pub tracked instance: TicketInstance,
    pub tracked grants: Map<int, Grant<T, S>>,
    pub tracked events: Receipts<T, S>,
}

pub(in crate::queues) type BatchProgress<'a, T, S> = (BatchState<'a, T, S>, ViewSeen);

impl<T, S: SlotStorage<T>> Prefix<T, S> {
    pub(in crate::queues) open spec fn first(self) -> int { self.sample.0.1@.1 / 2 }

    pub(in crate::queues) open spec fn published(self, index: int, event: Published<S, Chunk<T, S>>) -> bool {
        let offset = index - self.cursor;
        let p = self.first() + offset;
        super::occurrence(event, self.batch.0, self.window.generation, offset, p,
            self.batch.1[p].0.right().mark.id(), self.input[index])
    }

    pub(in crate::queues) open spec fn valid(
        self, core: &Core<T, S>, chunk: *mut Chunk<T, S>, tail: i64, done: int,
        progress: BatchProgress<'_, T, S>,
    ) -> bool {
        let (state, seen) = progress;
        let w = self.window;
        let first = self.first();
        &&& state.plan == self && *state.shared == self.shared
        &&& core.publication_window(w, state.shared, state.instance)
        &&& w.tail_read(self.sample.0)
        &&& chunk == w.pointer && tail == self.sample.0.1@.0.observation().ticket
        &&& w.issued(self.sample, self.batch, (2 * self.count) as i64, self.granted)
        &&& self.granted.contains(w.key.initial)
        &&& seen@.contains(self.granted)
        &&& 0 <= done <= self.count && 2 * self.count <= i64::MAX
        &&& 0 <= self.cursor && self.cursor + self.count <= self.input.len()
        &&& forall |p: int| #[trigger] state.grants.contains_key(p)
            <==> first + done <= p < first + self.count
        &&& forall |p: int| #[trigger] state.grants.contains_key(p) ==> state.grants[p] == self.batch.1[p]
        &&& forall |i: int| #[trigger] state.events.contains_key(i) <==> self.cursor <= i < self.cursor + done
        &&& forall |i: int| #[trigger] state.events.contains_key(i) ==> self.published(i, state.events[i])
    }
}

} // verus!
