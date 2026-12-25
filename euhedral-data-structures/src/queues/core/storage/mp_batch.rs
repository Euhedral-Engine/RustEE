// verus: proven
//! The same reservation covers each input position until its own slot is published.

use crate::queues::chunk::returned::BatchProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::proof::{BatchState, Prefix, Receipts};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
use crate::queues::queue_utils::SHIFT;
use crate::queues::vec_prefix::VecPrefixDrain;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::{occurrence, publication};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::shared::{Batch, Sample, Shared, Window};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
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
            let tracked (BatchState { plan, shared, instance, mut grants, mut events }, mut seen) = _state.get();
            let ghost before = seen@;
            let ghost p = plan.first() + index;
            let ghost i = plan.cursor + index;
            assert(distance == 2 * (index as i64)) by (bit_vector)
                requires index as i64 <= i64::MAX / 2, 0 <= index as i64,
                    distance == (index as i64) << SHIFT;
            let ghost start = plan.sample.0.1@.1;
            if distance != 0 {
                exact_wrapping_credit(tail, tail, distance, start, start);
            }
            assert(represents(position, 2 * p));
            assert(grants.contains_key(p) && plan.batch.1.contains_key(p));
            let tracked grant = grants.tracked_remove(p);
            let ghost w = plan.window;
            ThreadView::contains_trans(before, plan.granted, w.key.initial);
            ThreadView::contains_trans(before, plan.granted, w.owner@.initialized_at());
            let tracked request = self.prepare_publication(w, shared, instance.clone(), plan.batch.0,
                grant, position, index as int, plan.granted, before);
            let tracked event;
        }
        // SAFETY: The winning interval owns this position in its original allocation.
        unsafe {
            proof_with! { Tracked(shared), Tracked(request), Tracked(&mut seen) => Tracked(event) }
            self.mp_publish(chunk, position, item);
        }
        proof_decl! {
            publication(event, request, item, before, seen@);
            assert(plan.published(i, event));
            ThreadView::contains_trans(seen@, before, plan.granted);
            events.tracked_insert(i, event);
        }
        verus_exec_expr! { Tracked((BatchState { plan, shared, instance, grants, events }, seen)) }
    }

    /// # Safety
    /// The producer holds the entire interval and the vector has at least that many items left.
    #[inline(always)]
    #[allow(clippy::unused_unit, reason = "the returned map is erased")]
    #[verus_spec(
        with Tracked(shared): Tracked<&'a Shared<T, S>>, Tracked(instance): Tracked<&TicketInstance>,
            Tracked(batch): Tracked<Batch<T, S>>, Tracked(seen): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>>, Ghost(sample): Ghost<Sample>
            -> receipts: Tracked<Receipts<T, S>>
        requires
            self.publication_window(window, shared, *instance),
            window.tail_read(sample.0), window.issued(sample, batch, (2 * count) as i64, old(seen)@),
            chunk == window.pointer, tail == sample.0.1@.0.observation().ticket,
            old(seen)@.contains(window.key.initial), 0 < 2 * count <= i64::MAX,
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
                let p = sample.0.1@.1 / 2 + offset;
                occurrence(receipts@[i], batch.0, window.generation, offset, p,
                    batch.1[p].0.right().mark.id(), old(drain).incoming()[i])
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
            let ghost plan = Prefix {
                window, shared: *shared, sample, batch, granted: seen@, input: drain.incoming(),
                cursor: drain.cursor() as int, count,
            };
            let tracked initial = (BatchState {
                plan, shared, instance: instance.clone(), grants: batch.1, events: Map::tracked_empty(),
            }, *seen);
            ThreadView::contains_refl(seen@);
            assert forall |p: int| #[trigger] initial.0.grants.contains_key(p)
                <==> plan.first() <= p < plan.first() + count by {
                assert(initial.0.grants.contains_key(p)
                    <==> sample.0.1@.1 <= 2 * p < sample.0.1@.1 + 2 * count);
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
