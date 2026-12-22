// verus: proven
use super::super::partition_traversal::PartitionEvent;
use super::drains::{PartitionedConsumer, no_stop};
#[cfg(verus_keep_ghost)]
use super::drains::{callbacks_ready, current};
use super::trusted::DispatchHistory;
#[cfg(verus_keep_ghost)]
use super::trusted::{CallbackHistory, Dispatch};
use super::trusted::{CallbackReceipt, drain_multi, drain_single, poll_multi, poll_single};
use super::{Consumer, Multi, Single, SlotStorage};
use vstd::prelude::*;

verus! {

pub type PollEvent<T, P> = (usize, P, Option<T>);
pub type CheckedDrain<P, C> = CallbackReceipt<C, Option<(usize, PartitionEvent<P>)>>;

pub open spec fn poll_effect<T, P>(observation: Option<PollEvent<T, P>>) -> Seq<Dispatch<P, T>> {
    match observation {
        Some((_, handle, item)) => seq![Dispatch::Poll(handle, item)],
        None => Seq::empty(),
    }
}

pub open spec fn poll_effects<T, P>(visits: Seq<PollEvent<T, P>>) -> Seq<Dispatch<P, T>> {
    visits.map_values(|visit: PollEvent<T, P>| Dispatch::Poll(visit.1, visit.2))
}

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

pub open spec fn drain_effect<P, T>(visit: Option<(usize, PartitionEvent<P>)>) -> Seq<Dispatch<P, T>> {
    match visit {
        Some((_, (handle, limit, count))) => seq![Dispatch::Drain(handle, limit, count)],
        None => Seq::empty(),
    }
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

pub open spec fn targeted_callback<C, V>(receipt: &CallbackReceipt<C, Option<V>>, supplied: C) -> bool {
    &&& receipt.initial() == supplied
    &&& receipt.handoffs().len() == if receipt.visits().is_some() { 1nat } else { 0nat }
    &&& receipt.visits().is_some() ==> receipt.handoffs()[0].0 == supplied
}

pub open spec fn same_predicate_mode<P, C, F>(receipt: &CheckedDrain<P, (C, Option<F>)>) -> bool {
    receipt.visits().is_some() ==> receipt.handoffs()[0].0.1.is_some()
        == receipt.handoffs()[0].1.1.is_some()
}

} // verus!

macro_rules! partition_access {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $poll:ident, $drain:ident $(, $borrow:tt)?) => {
        verus! {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            #[inline]
            fn poll_selected(self: $recv, index: usize,
                Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
            )
                -> ((result, observation): (Option<T>, Ghost<Option<PollEvent<T, Consumer<T, $role, S>>>>))
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effect(observation@),
                    selected_poll($initial(self).consumer_partitions(), index, result, observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                if index >= self.consumers.len() {
                    return (None, Ghost(None));
                }
                proof { assert(self.consumer_partitions().contains(self.consumers@[index as int])); }
                let (result, Ghost(polled)) = $poll(&$($borrow)? self.consumers[index], Tracked(&mut *history));
                proof { self.consumer_view(); }
                (result, Ghost(Some((index, polled.0, polled.1))))
            }

            #[inline]
            fn poll_in_order(self: $recv,
                Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
            )
                -> ((result, visits): (Option<T>, Ghost<Seq<PollEvent<T, Consumer<T, $role, S>>>>))
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effects(visits@),
                    first_poll($initial(self).consumer_partitions(), result, visits@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                let ghost prior = history.events();
                let ghost identity = self.dispatch_identity();
                let ghost configured = self.consumer_partitions();
                let ghost mut visits = Seq::<PollEvent<T, Consumer<T, $role, S>>>::empty();
                let len = self.consumers.len();
                let mut index = 0;
                while index < len
                    invariant
                        index == visits.len() <= len,
                        len == configured.len(),
                        self.dispatch_identity() == identity,
                        identity == $initial(self).dispatch_identity(),
                        history.matches(identity, configured),
                        history.matches(old(history).identity(), old(history).handles()),
                        prior == old(history).events(),
                        history.events() == prior + poll_effects(visits),
                        self.consumer_partitions() == configured,
                        configured == $initial(self).consumer_partitions(),
                        forall|i: int| 0 <= i < visits.len() ==> {
                            let visit = #[trigger] visits[i];
                            visit == (i as usize, configured[i], None)
                        },
                    decreases len - index,
                {
                    let (result, Ghost(observation)) = self.poll_selected(index, Tracked(&mut *history));
                    proof {
                        let prior_visits = visits;
                        visits = visits.push(observation.unwrap());
                        assert(poll_effects(visits) =~= poll_effects(prior_visits) + poll_effect(observation));
                        assert(history.events() =~= prior + poll_effects(visits));
                    }
                    if result.is_some() {
                        proof { assert(history.matches(old(history).identity(), old(history).handles())); }
                        return (result, Ghost(visits));
                    }
                    index += 1;
                }
                (None, Ghost(visits))
            }

            #[inline]
            fn drain_target<C, F>(self: $recv, index: usize, mut consume: C, mut stop: Option<F>, limit: u64,
                Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
            )
                -> ((result, observation): (Option<u64>, Tracked<CheckedDrain<Consumer<T, $role, S>, (C, Option<F>)>>))
                where C: FnMut(T), F: FnMut(&T) -> bool,
                requires
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit > 0 && index < $initial(self).consumer_partitions().len() ==> callbacks_ready::<T, C, F>(consume, stop),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effect(observation@.visits()),
                    selected_drain($initial(self).consumer_partitions(), index, limit, result, observation@.visits()),
                    targeted_callback(&observation@, (consume, stop)),
                    same_predicate_mode(&observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                let tracked mut callbacks = CallbackHistory::start((consume, stop));
                if index >= self.consumers.len() {
                    let tracked receipt = callbacks.finish(None);
                    return (None, Tracked(receipt));
                }
                proof { assert(self.consumer_partitions().contains(self.consumers@[index as int])); }
                let (count, Ghost(event)) = $drain(
                    &$($borrow)? self.consumers[index], &mut consume, &mut stop, limit,
                    Tracked(&mut *history), Tracked(&mut callbacks),
                );
                let tracked receipt = callbacks.finish(Some((index, event)));
                proof { self.consumer_view(); }
                (Some(count), Tracked(receipt))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Removes the partition's first item if it is available. Returns `None` if the
            /// partition is absent, its front item is unavailable, or its consumer claim is refused.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> observation: Ghost<Option<PollEvent<T, Consumer<T, $role, S>>>>
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effect(observation@),
                    selected_poll($initial(self).consumer_partitions(), partition, result, observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn poll_partition(self: $recv, partition: usize) -> Option<T> {
                let (result, _observation) = verus_exec_expr!(self.poll_selected(partition, Tracked(history)));
                proof_with! { |= _observation }
                result
            }

            /// Polls partitions in order and returns the first item taken.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> visits: Ghost<Seq<PollEvent<T, Consumer<T, $role, S>>>>
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effects(visits@),
                    first_poll($initial(self).consumer_partitions(), result, visits@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn poll(self: $recv) -> Option<T> {
                let (result, _visits) = verus_exec_expr!(self.poll_in_order(Tracked(history)));
                proof_with! { |= _visits }
                result
            }

            /// Hands up to `limit` items from the partition's available FIFO prefix to `consume`.
            /// Returns `None` for an absent partition. A present partition can return a short count
            /// if its front item is unavailable or its consumer claim is refused.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> observation: Tracked<CheckedDrain<Consumer<T, $role, S>, C>>
                requires
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || partition >= $initial(self).consumer_partitions().len() ||
                        (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effect(observation@.visits()),
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, observation@.visits()),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    targeted_callback(&observation@, consume),
            )]
            #[inline]
            pub fn drain_partition<C: FnMut(T)>(self: $recv, partition: usize, consume: C, limit: u64)
                -> Option<u64>
            {
                let (result, _observation) = verus_exec_expr!(self.drain_target(partition, consume, no_stop(|_: &T| false), limit, Tracked(history)));
                proof_decl! { let tracked receipt = _observation.get().into_consumer(); }
                proof_with! { |= Tracked(receipt) }
                result
            }

            /// [`drain_partition`](Self::drain_partition) with a stop condition.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> observation: Tracked<CheckedDrain<Consumer<T, $role, S>, (C, Option<F>)>>
                requires
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || partition >= $initial(self).consumer_partitions().len() || callbacks_ready::<T, C, F>(consume, Some(stop)),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effect(observation@.visits()),
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, observation@.visits()),
                    targeted_callback(&observation@, (consume, Some(stop))),
                    same_predicate_mode(&observation@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn drain_partition_while<C, F>(self: $recv, partition: usize, consume: C, stop: F, limit: u64)
                -> Option<u64>
                where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (result, _observation) = verus_exec_expr!(self.drain_target(partition, consume, Some(stop), limit, Tracked(history)));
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
