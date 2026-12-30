// verus: proven
//! The same reservation covers each input position until its own slot is published.

use crate::queues::chunk::returned::BatchProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::proof::{BatchState, Prefix, Receipts};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::queue_utils::SHIFT;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::CyclePermits;
use crate::queues::vec_prefix::VecPrefixDrain;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::{authenticated, occurrence, publication};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{LiveBatch, LiveShared};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{exact_wrapping_credit, represents};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline(always)]
    #[verus_spec(next =>
        requires
            _state@.0.plan.valid(self, chunk, tail, index as int, _state@), index < _state@.0.plan.count,
            item == _state@.0.plan.input[_state@.0.plan.cursor + index],
        ensures _state@.0.plan.valid(self, chunk, tail, index as int + 1, next@),
    )]
    unsafe fn publish_next<'a>(
        &self,
        chunk: *mut Chunk<T, S>,
        tail: i64,
        index: usize,
        item: T,
        _state: Tracked<BatchProgress<'a, T, S>>,
    ) -> Tracked<BatchProgress<'a, T, S>> {
        let distance = (index as i64) << SHIFT;
        let position = tail.wrapping_add(distance);
        proof_decl! {
            let tracked (BatchState { plan, shared, instance, mut grants, mut events, mut permits }, mut seen) = _state.get();
            let ghost before = seen@;
            let ghost p = plan.first() + index;
            let ghost i = plan.cursor + index;
            assert(distance == 2 * (index as i64)) by (bit_vector)
                requires index as i64 <= i64::MAX / 2, 0 <= index as i64,
                    distance == (index as i64) << SHIFT;
            let ghost start = plan.start_pos;
            if distance != 0 {
                exact_wrapping_credit(tail, tail, distance, start, start);
            }
            assert(represents(position, 2 * p));
            assert(grants.contains_key(p) && plan.batch.4.contains_key(p));
            let tracked grant = grants.tracked_remove(p);
            ThreadView::contains_trans(before, plan.granted, plan.meta.owner.1@.initialized_at());
            let tracked request = self.prepare_publication(
                shared, plan.generation, plan.meta, instance.clone(), plan.batch.0,
                grant, position, index as int, plan.granted, before, permits.split(2),
            );
            let tracked event;
        }
        // SAFETY: The winning interval owns this position in its original allocation.
        unsafe {
            proof_with! { Tracked(shared), Tracked(request), Tracked(&mut seen) => Tracked(event) }
            self.mp_publish(chunk, position, item);
        }
        proof_decl! {
            publication(event, request, item, before, seen@);
            ThreadView::contains_refl(seen@);
            ThreadView::contains_trans(seen@, before, plan.granted);
            assert(plan.published(i, event, seen@));
            assert forall |k: int| #[trigger] events.contains_key(k) implies plan.published(k, events[k], seen@) by {
                ThreadView::contains_trans(seen@, before, events[k].auth.0.1@.4);
            };
            events.tracked_insert(i, event);
        }
        verus_exec_expr! { Tracked((BatchState { plan, shared, instance, grants, permits, events }, seen)) }
    }

    /// # Safety
    /// The producer holds the entire interval and the vector has at least that many items left.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the returned map is erased")]
    #[verus_spec(
        with Tracked(shared): Tracked<&'a LiveShared<T, S>>,
            Tracked(batch): Tracked<LiveBatch<T, S>>, Tracked(permits): Tracked<CyclePermits>, Tracked(seen): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Receipts<T, S>>
        requires
            self.live_publication_ready(shared),
            permits.instance_id() == shared.constant().cycle.id(), permits.count() == 2 * count,
            shared.constant().batch_ok(batch, chunk, batch.0.interval().2, (2 * count) as int, old(seen)@),
            shared.constant().words.bounded() ==> self.has_bounded_chunk() && self.bounded_lease() == batch.2@.owner.1@,
            represents(tail, batch.0.interval().2),
            0 < 2 * count <= i64::MAX,
            old(drain).valid(), count <= old(drain).pending().len(),
        ensures
            final(drain).valid(), final(drain).incoming() == old(drain).incoming(),
            final(drain).pending() == old(drain).pending().skip(count as int),
            final(drain).cursor() == old(drain).cursor() + count,
            final(drain).capacity() == old(drain).capacity(),
            final(drain).restored() == old(drain).restored(),
            final(seen)@.contains(old(seen)@),
            forall |i: int| #[trigger] receipts@.contains_key(i)
                <==> old(drain).cursor() <= i < old(drain).cursor() + count,
            forall |i: int| #[trigger] receipts@.contains_key(i) ==> {
                let offset = i - old(drain).cursor() as int;
                let p = batch.0.interval().2 / 2 + offset;
                &&& occurrence(receipts@[i], batch.0, batch.1@, offset, p,
                    batch.4[p].0.right().mark.id(), old(drain).incoming()[i])
                &&& authenticated::<T, S, Chunk<T, S>>(Some(shared.constant()), receipts@[i], batch.1@, p,
                    batch.4[p].0.right().mark.id(), old(drain).incoming()[i], receipts@[i].auth.0.1@.4)
                &&& final(seen)@.contains(receipts@[i].auth.0.1@.4)
                &&& receipts@[i].auth.0.1@.4.contains(old(seen)@)
            },
    )]
    pub(in crate::queues) unsafe fn mp_publish_batch<'a>(
        &self,
        chunk: *mut Chunk<T, S>,
        tail: i64,
        drain: &mut VecPrefixDrain<'_, T>,
        count: usize,
    ) where
        T: 'a,
        S: 'a,
        S::Record: 'a,
        S::Vacancy: 'a,
        S::MarkerWord: 'a,
    {
        proof_decl! {
            drain.locate_prefix();
            let ghost start_pos = batch.0.interval().2;
            let ghost plan = Prefix {
                shared: *shared, meta: batch.2@, generation: batch.1@, batch, start_pos,
                granted: seen@, input: drain.incoming(),
                cursor: drain.cursor() as int, count,
            };
            let tracked (_winner, _gen, _meta, instance, grants) = batch;
            let tracked initial = (BatchState {
                plan, shared, instance, grants, permits, events: Map::tracked_empty(),
            }, *seen);
            ThreadView::contains_refl(seen@);
            assert forall |p: int| #[trigger] initial.0.grants.contains_key(p)
                <==> plan.first() <= p < plan.first() + count by {
                assert(initial.0.grants.contains_key(p)
                    <==> start_pos <= 2 * p < start_pos + 2 * count);
            }
            assert(plan.valid(self, chunk, tail, 0, initial));
        }
        let publish = verus_exec_expr! {
            |index: usize, item: T, state: Tracked<BatchProgress<'a, T, S>>|
                -> (next: Tracked<BatchProgress<'a, T, S>>)
                requires
                    index < count, plan.valid(self, chunk, tail, index as int, state@),
                    item == plan.input[plan.cursor + index],
                ensures plan.valid(self, chunk, tail, index as int + 1, next@),
            {
                // SAFETY: Each iteration consumes the next unused grant of this interval.
                unsafe {
                    self.publish_next(chunk, tail, index, item, state)
                }
            }
        };
        let start = verus_exec_expr! { Tracked(initial) };
        // SAFETY: The winning interval is no larger than the remaining input.
        let _done = unsafe {
            proof_with! { Ghost(|i: int, state: Tracked<BatchProgress<'a, T, S>>|
            plan.valid(self, chunk, tail, i, state@)) }
            drain.take_batch(count, start, publish)
        };
        proof_decl! {
            let tracked (done, done_seen) = _done.get();
            assert(done.grants.dom().is_empty());
            *seen = done_seen;
            let tracked events = done.events;
        }
        proof_with! { |= Tracked(events) }
        ()
    }
}
