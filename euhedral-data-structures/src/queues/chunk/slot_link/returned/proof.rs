// verus: proven
//! A reservation retains its exact allocation through publication across active or frozen generations.

use super::Allocation;
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::sp_access::verus::TailReservation;
use crate::queues::sp_access::verus::multi_producer::custody::SlotGrant;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::CyclePermits;
use crate::queues::sp_access::verus::multi_producer::live::{
    GenFixed, LiveBatch, LiveGrant, LiveShared,
};
use crate::queues::verus::growing_physical::life::{Life, LifeKey};
use crate::queues::verus::growing_physical::shares::Guarded;
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use crate::queues::verus::sp_credit::represents;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;

verus! {

pub(in crate::queues) type Record<S, C> = Guarded<<S as FrontWord>::Record, <C as Allocation<S>>::Lease>;
pub(in crate::queues) type Vacancy<S, C> = Guarded<<S as FrontWord>::Vacancy, <C as Allocation<S>>::Lease>;
pub(in crate::queues) type Key<S> = LifeKey<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
pub(in crate::queues) type Slots<S, C> = Life<Record<S, C>, Vacancy<S, C>, Marker<S>>;
pub(in crate::queues) type ClaimWindow<S, C> = ObjectiveInvariant<
    <C as Allocation<S>>::WindowKey,
    <C as Allocation<S>>::WindowState,
    <C as Allocation<S>>::WindowPred,
>;

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
pub(in crate::queues) tracked struct Pending<S: FrontWord, C: Allocation<S>> {
    pub tracked instance: TicketInstance,
    pub ghost key: Key<S>,
    pub ghost id: Loc,
    pub ghost generation: nat,
    pub ghost winner: TailReservation,
    pub tracked grant: (SlotGrant<C::Lease>, S::Vacancy),
    pub tracked receipt: C::GenReceipt,
    pub tracked payment: CyclePermits,
    pub ghost offset: int,
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
pub(in crate::queues) tracked struct MpLinkRequest<S: FrontWord, C: Allocation<S>> {
    pub tracked share: Frac<C::Lease>,
    pub tracked payload: C::LinkPayload,
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(C)]
pub(in crate::queues) tracked struct Published<S: FrontWord, C: Allocation<S>> {
    pub(in crate::queues) ghost winner: TailReservation,
    pub(in crate::queues) ghost offset: int,
    pub(in crate::queues) ghost generation: nat,
    pub(in crate::queues) ghost life: Slots<S, C>,
    pub(in crate::queues) ghost before: AtomicPointsTo<Marker<S>>,
    pub(in crate::queues) ghost start: ThreadView,
    pub(in crate::queues) ghost release: StoreData,
    pub(in crate::queues) ghost word: Marker<S>,
    pub(in crate::queues) tracked auth: C::PubAuth,
}

#[allow(dead_code, reason = "receipts are retained only in the proof")]
pub(in crate::queues) type Receipts<T, S> = Map<int, Published<S, Chunk<T, S>>>;

#[allow(dead_code, reason = "the vector and reservation are frozen only for the proof")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct Prefix<T, S: SlotStorage<T>> {
    pub shared: LiveShared<T, S>,
    pub meta: GenFixed<T, S>,
    pub generation: nat,
    pub batch: LiveBatch<T, S>,
    pub start_pos: int,
    pub granted: ThreadView,
    pub input: Seq<T>,
    pub cursor: int,
    pub count: usize,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct BatchState<'a, T, S: SlotStorage<T>> {
    pub ghost plan: Prefix<T, S>,
    pub tracked shared: &'a LiveShared<T, S>,
    pub tracked instance: TicketInstance,
    pub tracked grants: Map<int, LiveGrant<T, S>>,
    pub tracked events: Receipts<T, S>,
    pub tracked permits: CyclePermits,
}

pub(in crate::queues) type BatchProgress<'a, T, S> = (BatchState<'a, T, S>, ViewSeen);

impl<T, S: SlotStorage<T>> Prefix<T, S> {
    pub(in crate::queues) open spec fn first(self) -> int { self.start_pos / 2 }

    pub(in crate::queues) open spec fn published(self, index: int, event: Published<S, Chunk<T, S>>, seen: ThreadView) -> bool {
        let offset = index - self.cursor;
        let p = self.first() + offset;
        &&& super::occurrence(event, self.batch.0, self.generation, offset, p,
            self.batch.4[p].0.right().mark.id(), self.input[index])
        &&& super::authenticated::<T, S, Chunk<T, S>>(Some(self.shared.constant()), event, self.generation, p,
            self.batch.4[p].0.right().mark.id(), self.input[index], event.auth.0.1@.4)
        &&& seen.contains(event.auth.0.1@.4)
        &&& event.auth.0.1@.4.contains(self.granted)
    }

    pub(in crate::queues) open spec fn valid(
        self, core: &Core<T, S>, chunk: *mut Chunk<T, S>, tail: i64, done: int,
        progress: BatchProgress<'_, T, S>,
    ) -> bool {
        let (state, seen) = progress;
        let first = self.first();
        &&& state.plan == self && *state.shared == self.shared
        &&& core.live_publication_ready(state.shared)
        &&& state.instance == self.meta.instance
        &&& state.permits.instance_id() == self.shared.constant().cycle.id()
        &&& state.permits.count() == 2 * (self.count - done)
        &&& self.generation == self.batch.1@ && self.meta == self.batch.2@
        &&& chunk == self.meta.pointer
        &&& represents(tail, self.start_pos)
        &&& self.shared.constant().batch_ok(self.batch, chunk, self.start_pos, (2 * self.count) as int, self.granted)
        &&& (self.shared.constant().words.bounded() ==> core.has_bounded_chunk() && core.bounded_lease() == self.meta.owner.1@)
        &&& seen@.contains(self.granted)
        &&& 0 <= done <= self.count && 2 * self.count <= i64::MAX
        &&& 0 <= self.cursor && self.cursor + self.count <= self.input.len()
        &&& forall |p: int| #[trigger] state.grants.contains_key(p)
            <==> first + done <= p < first + self.count
        &&& forall |p: int| #[trigger] state.grants.contains_key(p) ==> state.grants[p] == self.batch.4[p]
        &&& forall |i: int| #[trigger] state.events.contains_key(i) <==> self.cursor <= i < self.cursor + done
        &&& forall |i: int| #[trigger] state.events.contains_key(i) ==> self.published(i, state.events[i], seen@)
    }
}

} // verus!
