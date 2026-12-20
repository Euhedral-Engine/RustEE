// verus: proven
use super::super::partition_traversal::PartitionEvent;
use super::drains::{PartitionedConsumer, no_stop};
#[cfg(verus_keep_ghost)]
use super::drains::{callbacks_ready, current};
#[cfg(verus_keep_ghost)]
use super::trusted::request_poll;
use super::trusted::{drain_multi, drain_single, poll_multi, poll_single};
use super::{Consumer, Multi, Single, SlotStorage};
use vstd::prelude::*;

verus! {

pub type PollEvent<T, P> = (usize, P, Option<T>);
pub type CheckedDrainWithCallbacks<P, C, F> = Option<(usize, PartitionEvent<P>, C, F)>;

pub open spec fn selected_poll<T, P>(
    consumers: Seq<P>,
    index: usize,
    result: Option<T>,
    observation: Option<PollEvent<T, P>>,
) -> bool {
    if index < consumers.len() {
        observation == Some((index, consumers[index as int], result))
    } else {
        observation.is_none() && result.is_none()
    }
}

pub open spec fn first_poll<T, P>(
    consumers: Seq<P>,
    result: Option<T>,
    visits: Seq<PollEvent<T, P>>,
) -> bool {
    &&& visits.len() <= consumers.len()
    &&& forall|i: int| 0 <= i < visits.len() ==> {
        let visit = #[trigger] visits[i];
        &&& visit.0 == i
        &&& visit.1 == consumers[i]
        &&& visit.2 == if i + 1 == visits.len() { result } else { None }
    }
    &&& if result.is_some() { visits.len() > 0 } else { visits.len() == consumers.len() }
}

pub open spec fn selected_drain<P>(
    consumers: Seq<P>,
    index: usize,
    limit: u64,
    result: Option<u64>,
    observation: Option<(usize, PartitionEvent<P>)>,
) -> bool {
    if index < consumers.len() {
        &&& result is Some
        &&& result.unwrap() <= limit
        &&& observation == Some((index, (consumers[index as int], limit, result.unwrap())))
    } else {
        observation.is_none() && result.is_none()
    }
}

pub open spec fn selected_call<P, C, F>(observation: CheckedDrainWithCallbacks<P, C, F>)
    -> Option<(usize, PartitionEvent<P>)>
{
    match observation {
        Some((index, event, _, _)) => Some((index, event)),
        None => None,
    }
}

pub open spec fn passed_callbacks<P, C, F>(
    observation: CheckedDrainWithCallbacks<P, C, F>, consume: C, stop: F,
) -> bool {
    match observation {
        Some((_, _, received, predicate)) => received == consume && predicate == stop,
        None => true,
    }
}

} // verus!

macro_rules! partition_access {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $poll:ident, $drain:ident $(, $borrow:tt)?) => {
        verus! {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            #[inline]
            fn poll_selected(self: $recv, index: usize)
                -> ((result, observation): (Option<T>, Ghost<Option<PollEvent<T, Consumer<T, $role, S>>>>))
                ensures
                    selected_poll($initial(self).consumer_partitions(), index, result, observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                if index >= self.consumers.len() {
                    return (None, Ghost(None));
                }
                let tracked request = request_poll(self.consumer_partitions(), index);
                let (result, Ghost(polled)) = $poll(&$($borrow)? self.consumers[index], Tracked(request));
                proof { self.consumer_view(); }
                (result, Ghost(Some((index, polled.0, polled.1))))
            }

            #[inline]
            fn poll_in_order(self: $recv)
                -> ((result, visits): (Option<T>, Ghost<Seq<PollEvent<T, Consumer<T, $role, S>>>>))
                ensures
                    first_poll($initial(self).consumer_partitions(), result, visits@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                let ghost configured = self.consumer_partitions();
                let ghost mut visits = Seq::<PollEvent<T, Consumer<T, $role, S>>>::empty();
                let len = self.consumers.len();
                let mut index = 0;
                while index < len
                    invariant
                        index == visits.len() <= len,
                        len == configured.len(),
                        self.consumer_partitions() == configured,
                        configured == $initial(self).consumer_partitions(),
                        forall|i: int| 0 <= i < visits.len() ==> {
                            let visit = #[trigger] visits[i];
                            visit == (i as usize, configured[i], None)
                        },
                    decreases len - index,
                {
                    let (result, Ghost(observation)) = self.poll_selected(index);
                    proof { visits = visits.push(observation.unwrap()); }
                    if result.is_some() {
                        return (result, Ghost(visits));
                    }
                    index += 1;
                }
                (None, Ghost(visits))
            }

            #[inline]
            fn drain_target<C, F>(self: $recv, index: usize, mut consume: C, mut stop: Option<F>, limit: u64)
                -> ((result, observation): (Option<u64>, Ghost<CheckedDrainWithCallbacks<Consumer<T, $role, S>, C, Option<F>>>))
                where C: FnMut(T), F: FnMut(&T) -> bool,
                requires index < $initial(self).consumer_partitions().len() ==> callbacks_ready::<T, C, F>(stop),
                ensures
                    selected_drain($initial(self).consumer_partitions(), index, limit, result, selected_call(observation@)),
                    passed_callbacks(observation@, consume, stop),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                if index >= self.consumers.len() {
                    return (None, Ghost(None));
                }
                let (count, Ghost(event), Ghost(callbacks)) =
                    $drain(&$($borrow)? self.consumers[index], &mut consume, &mut stop, limit);
                proof { self.consumer_view(); }
                (Some(count), Ghost(Some((index, event, callbacks.0.0, callbacks.0.1))))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Removes the oldest published element, or returns `None` for an absent or empty partition.
            #[verus_spec(result =>
                with -> observation: Ghost<Option<PollEvent<T, Consumer<T, $role, S>>>>
                ensures
                    selected_poll($initial(self).consumer_partitions(), partition, result, observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn poll_partition(self: $recv, partition: usize) -> Option<T> {
                let (result, _observation) = self.poll_selected(partition);
                proof_with! { |= _observation }
                result
            }

            /// Removes the oldest published element of the first partition that has one.
            #[verus_spec(result =>
                with -> visits: Ghost<Seq<PollEvent<T, Consumer<T, $role, S>>>>
                ensures
                    first_poll($initial(self).consumer_partitions(), result, visits@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn poll(self: $recv) -> Option<T> {
                let (result, _visits) = self.poll_in_order();
                proof_with! { |= _visits }
                result
            }

            /// Hands up to `limit` elements to `consume`, or returns `None` for an invalid partition.
            #[verus_spec(result =>
                with -> observation: Ghost<Option<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires
                    partition >= $initial(self).consumer_partitions().len() ||
                        (forall|c: C, value: T| #[trigger] call_requires(c, (value,))),
                ensures
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn drain_partition<C: FnMut(T)>(self: $recv, partition: usize, consume: C, limit: u64)
                -> Option<u64>
            {
                let (result, _observation) = self.drain_target(partition, consume, no_stop(|_: &T| false), limit);
                proof! { assert(passed_callbacks(_observation@, consume, None)); }
                proof_decl! { let ghost call = selected_call(_observation@); }
                proof_with! { |= Ghost(call) }
                result
            }

            /// [`drain_partition`](Self::drain_partition) with a stop condition.
            #[verus_spec(result =>
                with -> observation: Ghost<CheckedDrainWithCallbacks<Consumer<T, $role, S>, C, Option<F>>>
                requires
                    partition >= $initial(self).consumer_partitions().len() || callbacks_ready::<T, C, F>(Some(stop)),
                ensures
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, selected_call(observation@)),
                    passed_callbacks(observation@, consume, Some(stop)),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn drain_partition_while<C, F>(self: $recv, partition: usize, consume: C, stop: F, limit: u64)
                -> Option<u64>
                where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (result, _observation) = self.drain_target(partition, consume, Some(stop), limit);
                proof_with! { |= _observation }
                result
            }
        }
    };
}

partition_access!(
    Single,
    &mut Self,
    old,
    final,
    poll_single,
    drain_single,
    mut
);
partition_access!(Multi, &Self, current, current, poll_multi, drain_multi);
