// verus: proven
use super::super::partition_traversal::{
    DrainTrace, PartitionDrain, PartitionResult, drain_partitions,
};
#[cfg(verus_keep_ghost)]
use super::super::partition_traversal::{
    PartitionEvent, drain_visits, initial_callbacks, visits_select,
};
use super::trusted::{drain_multi, drain_single};
use super::{Consumer, Multi, Role, Single, SlotStorage, TaggedSlot};
use vstd::prelude::*;

verus! {

/// The consuming side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) consumers: Vec<Consumer<T, C, S>>,
}

pub(super) struct DrainContext<R, C, F> {
    pub(super) consumers: R,
    pub(super) consume: C,
    pub(super) stop: Option<F>,
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&mut Vec<Consumer<T, Single, S>>, C, F>
{
    type Partition = Consumer<T, Single, S>;
    type Callbacks = (C, Option<F>);

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        callbacks_ready::<T, C, F>(self.stop)
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition, Self::Callbacks>
    {
         drain_single(
            &mut self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        )
    }
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&Vec<Consumer<T, Multi, S>>, C, F>
{
    type Partition = Consumer<T, Multi, S>;
    type Callbacks = (C, Option<F>);

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        callbacks_ready::<T, C, F>(self.stop)
    }

    #[inline]
    fn take_partition(&mut self, partition: usize, limit: u64)
        -> PartitionResult<Self::Partition, Self::Callbacks>
    {
         drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
        )
    }
}

#[verifier::prophetic]
pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(stop: Option<F>) -> bool {
    &&& forall|c: C, value: T| #[trigger] call_requires(c, (value,))
    &&& stop.is_some() ==> forall|f: F, value: &T| #[trigger] call_requires(f, (value,))
}

#[inline]
pub(super) fn no_stop<T, F: FnMut(&T) -> bool>(_: F) -> (stop: Option<F>)
    ensures stop.is_none(),
{
    None
}

pub open spec fn current<T>(value: T) -> T {
    value
}

} // verus!

macro_rules! partition_drains {
    ($role:ty, $recv:ty, $initial:ident $(, $borrow:tt)?) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Like [`Self::drain`], stopping before the first matching element of each partition.
            #[verus_spec(count =>
                with -> trace: Ghost<DrainTrace<Consumer<T, $role, S>, (C, Option<F>)>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    callbacks_ready::<T, C, F>(Some(stop)),
                ensures
                    drain_visits(trace@.0, $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(trace@.0, $initial(self).consumer_partitions()),
                    trace@.0.len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.1.len() == trace@.0.len(),
                    initial_callbacks(trace@.1, (consume, Some(stop))),
            )]
            #[inline]
            pub fn drain_while<C, F>(self: $recv, consume: C, stop: F, limit: u64) -> u64
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (count, _trace) = self.drain_selected(consume, Some(stop), limit, 0);
                proof_with! { |= _trace }
                count
            }

            /// Hands up to `limit` elements to `consume`, partition by partition, and returns how many.
            #[verus_spec(count =>
                with -> visits: Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    forall|c: C, value: T| #[trigger] call_requires(c, (value,)),
                ensures
                    drain_visits(visits@, $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(visits@, $initial(self).consumer_partitions()),
                    visits@.len() == $initial(self).consumer_partitions().len() || count == limit,
            )]
            #[inline]
            pub fn drain<C: FnMut(T)>(self: $recv, consume: C, limit: u64) -> u64 {
                let (count, _trace) = self.drain_selected(consume, no_stop(|_: &T| false), limit, 0);
                proof! {
                    assert(_trace@.1.len() > 0 ==> _trace@.1[0].0.1.is_none());
                }
                proof_decl! { let ghost visits = _trace@.0; }
                proof_with! { |= Ghost(visits) }
                count
            }

            /// [`drain`](Self::drain) without a limit.
            #[verus_spec(count =>
                with -> visits: Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    forall|c: C, value: T| #[trigger] call_requires(c, (value,)),
                ensures
                    drain_visits(visits@, $initial(self).consumer_partitions().len() as usize, 0, u64::MAX, count),
                    visits_select(visits@, $initial(self).consumer_partitions()),
                    visits@.len() == $initial(self).consumer_partitions().len() || count == u64::MAX,
            )]
            #[inline]
            pub fn drain_all<C: FnMut(T)>(self: $recv, consume: C) -> u64 {
                let (count, _trace) = self.drain_selected(consume, no_stop(|_: &T| false), u64::MAX, 0);
                proof! {
                    assert(_trace@.1.len() > 0 ==> _trace@.1[0].0.1.is_none());
                }
                proof_decl! { let ghost visits = _trace@.0; }
                proof_with! { |= Ghost(visits) }
                count
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[verus_spec(count =>
                with -> visits: Ghost<Seq<(usize, PartitionEvent<Consumer<T, $role, S>>)>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    forall|c: C, value: T| #[trigger] call_requires(c, (value,)),
                ensures
                    drain_visits(visits@, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, count),
                    visits_select(visits@, $initial(self).consumer_partitions()),
                    visits@.len() == $initial(self).consumer_partitions().len() || count == limit,
            )]
            #[inline]
            pub fn drain_from<C>(self: $recv, consume: C, limit: u64, start_partition: usize) -> u64
            where C: FnMut(T),
            {
                let (count, _trace) = self.drain_selected(consume, no_stop(|_: &T| false), limit, start_partition);
                proof! {
                    assert(_trace@.1.len() > 0 ==> _trace@.1[0].0.1.is_none());
                }
                proof_decl! { let ghost visits = _trace@.0; }
                proof_with! { |= Ghost(visits) }
                count
            }

            #[verus_spec(result =>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    callbacks_ready::<T, C, F>(stop),
                ensures
                    drain_visits(result.1@.0, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, result.0),
                    visits_select(result.1@.0, $initial(self).consumer_partitions()),
                    result.1@.0.len() == $initial(self).consumer_partitions().len() || result.0 == limit,
                    result.1@.1.len() == result.1@.0.len(),
                    initial_callbacks(result.1@.1, (consume, stop)),
            )]
            #[inline]
            fn drain_selected<C, F>(self: $recv, consume: C, stop: Option<F>, limit: u64, start_partition: usize)
                -> (u64, Ghost<DrainTrace<Consumer<T, $role, S>, (C, Option<F>)>>)
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                proof! { self.consumer_view(); }
                let partitions = self.consumers.len();
                let mut drain = DrainContext {
                    consumers: &$($borrow)? self.consumers,
                    consume,
                    stop,
                };
                drain_partitions(&mut drain, partitions, start_partition, limit)
            }
        }
    };
}

partition_drains!(Single, &mut Self, old, mut);
partition_drains!(Multi, &Self, current);
