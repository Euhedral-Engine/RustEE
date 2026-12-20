// verus: proven
use super::super::partition_traversal::{
    DrainTrace, PartitionDrain, PartitionResult, drain_partitions,
};
#[cfg(verus_keep_ghost)]
use super::super::partition_traversal::{
    PartitionEvent, callbacks_follow, drain_effects, drain_visits, visits_select,
};
use super::trusted::{DispatchHistory, drain_multi, drain_single};
use super::{Consumer, Multi, Role, Single, SlotStorage, TaggedSlot};
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;

verus! {

/// The consuming side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) consumers: Vec<Consumer<T, C, S>>,
    pub(super) _identity: Ghost<FracGhost<()>>,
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
    type Item = T;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        final(self.consumers)@
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        callbacks_ready::<T, C, F>(self.consume, self.stop)
    }

    #[inline]
    fn take_partition(
        &mut self, partition: usize, limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
    )
        -> PartitionResult<Self::Partition, Self::Callbacks>
    {
         proof { assert(self.partitions().contains(self.consumers@[partition as int])); }
         drain_single(
            &mut self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
            Tracked(history),
        )
    }
}

impl<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for DrainContext<&Vec<Consumer<T, Multi, S>>, C, F>
{
    type Partition = Consumer<T, Multi, S>;
    type Callbacks = (C, Option<F>);
    type Item = T;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        callbacks_ready::<T, C, F>(self.consume, self.stop)
    }

    #[inline]
    fn take_partition(
        &mut self, partition: usize, limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
    )
        -> PartitionResult<Self::Partition, Self::Callbacks>
    {
         drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
            Tracked(history),
        )
    }
}

pub open spec fn predicate_mode<C, F>(
    states: Seq<((C, Option<F>), (C, Option<F>))>, present: bool,
) -> bool {
    forall|i: int| 0 <= i < states.len() ==> {
        let transition = #[trigger] states[i];
        transition.0.1.is_some() == present && transition.1.1.is_some() == present
    }
}

/// Projects the consumer states from the combined consumer and predicate trace.
pub open spec fn consume_handoffs<C, F>(states: Seq<((C, Option<F>), (C, Option<F>))>) -> Seq<(C, C)> {
    states.map_values(|state: ((C, Option<F>), (C, Option<F>))| (state.0.0, state.1.0))
}

pub proof fn project_consumer<C, F>(states: Seq<((C, Option<F>), (C, Option<F>))>, consume: C, stop: Option<F>)
    requires callbacks_follow(states, (consume, stop)),
    ensures consume_handoffs(states).len() == states.len(),
        callbacks_follow(consume_handoffs(states), consume),
{
    let projected = consume_handoffs(states);
    if states.len() > 0 {
        assert(projected[0].0 == consume);
    }
    assert forall|i: int| 1 <= i < projected.len() implies
        (#[trigger] projected[i]).0 == projected[i - 1].1 by {
        assert(states[i].0 == states[i - 1].1);
    }
}

#[verifier::prophetic]
pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(consume: C, stop: Option<F>) -> bool {
    &&& forall|value: T| #[trigger] call_requires(consume, (value,))
    &&& stop.is_some() ==> forall|value: &T| #[trigger] call_requires(stop.unwrap(), (value,))
}

#[inline]
pub(super) fn no_stop<T, F: FnMut(&T) -> bool>(_: F) -> (stop: Option<F>)
    ensures stop.is_none(),
{
    None
}

#[inline]
fn finish_borrow<T>(_value: &mut T)
    ensures *final(_value) == *old(_value),
{}

pub open spec fn current<T>(value: T) -> T {
    value
}

} // verus!

macro_rules! finish_consumer_borrow {
    ($value:expr, mut) => {
        finish_borrow($value)
    };
    ($value:expr) => {};
}

macro_rules! partition_drains {
    ($role:ty, $recv:ty, $initial:ident, $after:ident $(, $borrow:tt)?) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Like [`Self::drain`], stopping before the first matching element of each partition.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Ghost<DrainTrace<Consumer<T, $role, S>, (C, Option<F>)>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || callbacks_ready::<T, C, F>(consume, Some(stop)),
                ensures
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.0),
                    drain_visits(trace@.0, $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(trace@.0, $initial(self).consumer_partitions()),
                    trace@.0.len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.1.len() == trace@.0.len(),
                    callbacks_follow(trace@.1, (consume, Some(stop))),
                    predicate_mode(trace@.1, true),
            )]
            #[inline]
            pub fn drain_while<C, F>(self: $recv, consume: C, stop: F, limit: u64) -> u64
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (count, _trace) = verus_exec_expr!(self.drain_selected(consume, Some(stop), limit, 0, Tracked(history)));
                proof_with! { |= _trace }
                count
            }

            /// Hands up to `limit` elements to `consume`, partition by partition, and returns how many.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Ghost<DrainTrace<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.0),
                    drain_visits(trace@.0, $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(trace@.0, $initial(self).consumer_partitions()),
                    trace@.0.len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.1.len() == trace@.0.len(),
                    callbacks_follow(trace@.1, consume),
            )]
            #[inline]
            pub fn drain<C: FnMut(T)>(self: $recv, consume: C, limit: u64) -> u64 {
                let (count, _trace) = verus_exec_expr!(self.drain_selected(consume, no_stop(|_: &T| false), limit, 0, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.1, false));
                    project_consumer(_trace@.1, consume, None);
                }
                proof_decl! { let ghost reported = (_trace@.0, consume_handoffs(_trace@.1)); }
                proof_with! { |= Ghost(reported) }
                count
            }

            /// [`drain`](Self::drain) without a limit.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Ghost<DrainTrace<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    forall|value: T| #[trigger] call_requires(consume, (value,)),
                ensures
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.0),
                    drain_visits(trace@.0, $initial(self).consumer_partitions().len() as usize, 0, u64::MAX, count),
                    visits_select(trace@.0, $initial(self).consumer_partitions()),
                    trace@.0.len() == $initial(self).consumer_partitions().len() || count == u64::MAX,
                    trace@.1.len() == trace@.0.len(),
                    callbacks_follow(trace@.1, consume),
            )]
            #[inline]
            pub fn drain_all<C: FnMut(T)>(self: $recv, consume: C) -> u64 {
                let (count, _trace) = verus_exec_expr!(self.drain_selected(consume, no_stop(|_: &T| false), u64::MAX, 0, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.1, false));
                    project_consumer(_trace@.1, consume, None);
                }
                proof_decl! { let ghost reported = (_trace@.0, consume_handoffs(_trace@.1)); }
                proof_with! { |= Ghost(reported) }
                count
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Ghost<DrainTrace<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.0),
                    drain_visits(trace@.0, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, count),
                    visits_select(trace@.0, $initial(self).consumer_partitions()),
                    trace@.0.len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.1.len() == trace@.0.len(),
                    callbacks_follow(trace@.1, consume),
            )]
            #[inline]
            pub fn drain_from<C>(self: $recv, consume: C, limit: u64, start_partition: usize) -> u64
            where C: FnMut(T),
            {
                let (count, _trace) = verus_exec_expr!(self.drain_selected(consume, no_stop(|_: &T| false), limit, start_partition, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.1, false));
                    project_consumer(_trace@.1, consume, None);
                }
                proof_decl! { let ghost reported = (_trace@.0, consume_handoffs(_trace@.1)); }
                proof_with! { |= Ghost(reported) }
                count
            }

        }
        verus! {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            #[inline]
            fn drain_selected<C, F>(self: $recv, consume: C, stop: Option<F>, limit: u64, start_partition: usize,
                Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
            ) -> (result: (u64, Ghost<DrainTrace<Consumer<T, $role, S>, (C, Option<F>)>>))
                where C: FnMut(T), F: FnMut(&T) -> bool,
                requires
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
                ensures
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(result.1@.0),
                    drain_visits(result.1@.0, $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, result.0),
                    visits_select(result.1@.0, $initial(self).consumer_partitions()),
                    result.1@.0.len() == $initial(self).consumer_partitions().len() || result.0 == limit,
                    result.1@.1.len() == result.1@.0.len(),
                    callbacks_follow(result.1@.1, (consume, stop)),
                    predicate_mode(result.1@.1, stop.is_some()),

            {
                proof { self.consumer_view(); }
                let partitions = self.consumers.len();
                let mut drain = DrainContext {
                    consumers: &$($borrow)? self.consumers,
                    consume,
                    stop,
                };
                let ghost forecast = drain.future_partitions();
                let result = drain_partitions(&mut drain, partitions, start_partition, limit, Tracked(history));
                proof { assert(drain.future_partitions() == forecast); }
                let DrainContext { consumers: _consumers, .. } = drain;
                proof {
                    assert(_consumers@ == $initial(self).consumer_partitions());
                }
                finish_consumer_borrow!(_consumers $(, $borrow)?);
                proof {
                    self.consumer_view();
                }
                result
            }
        }
        }
    };
}

partition_drains!(Single, &mut Self, old, final, mut);
partition_drains!(Multi, &Self, current, current);
