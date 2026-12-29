// verus: proven
use super::super::partition_traversal::PartitionEvent;
use super::super::partition_traversal::{
    PartitionDrain, PartitionResult, drain_partitions, drain_partitions_from_zero,
};
#[cfg(verus_keep_ghost)]
use super::super::partition_traversal::{
    callbacks_follow, drain_effects, drain_visits, visits_select,
};
#[cfg(verus_keep_ghost)]
use super::trusted::consume_handoffs;
use super::trusted::{
    CallbackHistory, CallbackReceipt, DispatchHistory, drain_multi, drain_single,
};
use super::{Consumer, Multi, Role, Single, SlotStorage, TaggedSlot};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;

verus! {

broadcast use group_thread_view_axioms;

/// The consuming side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) consumers: Vec<Consumer<T, C, S>>,
    pub(super) _identity: Ghost<FracGhost<()>>,
    pub(super) _views: (Ghost<Map<int, ViewSeen>>, Tracked<ViewSeen>),
    pub(super) _initial: Ghost<Seq<Consumer<T, C, S>>>,
}

pub type PartitionReceipt<P, C> = CallbackReceipt<C, Seq<(usize, PartitionEvent<P>)>>;
type DrainOutcome<P, C, F> = (u64, Tracked<PartitionReceipt<P, (C, Option<F>)>>);

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct SingleDrainContext<'a, T, S: SlotStorage<T>, C, F> {
    consumers: &'a mut Vec<Consumer<T, Single, S>>,
    view: Tracked<ViewSeen>,
    #[allow(dead_code, reason = "only used in proofs")]
    initial: Ghost<Seq<Consumer<T, Single, S>>>,
    #[allow(dead_code, reason = "only used in proofs")]
    orig_view: Ghost<ThreadView>,
    consume: C,
    stop: Option<F>,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
struct MultiDrainContext<'a, T, S: SlotStorage<T>, C, F> {
    consumers: &'a [Consumer<T, Multi, S>],
    consume: C,
    stop: Option<F>,
}

impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for SingleDrainContext<'a, T, S, C, F>
{
    type Partition = Consumer<T, Single, S>;
    type Callbacks = (C, Option<F>);
    type Item = T;
    type Anchor = ThreadView;

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.initial@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        final(self.consumers)@
    }

    closed spec fn anchor(&self) -> ThreadView {
        self.orig_view@
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& callbacks_ready::<T, C, F>(self.consume, self.stop)
        &&& self.consumers@.len() == self.initial@.len()
        &&& self.view@@.contains(self.orig_view@)
        &&& forall|i: int| 0 <= i < self.consumers@.len() ==> {
            &&& (#[trigger] self.consumers@[i]).same_handle_as(&self.initial@[i])
            &&& self.consumers@[i].requested_bounded_capacity().is_none()
            &&& self.initial@[i].requested_bounded_capacity().is_none()
            &&& (self.consumers@[i].spsc_attached_at(self.view@@)
                || self.consumers@[i].mp_attached_at(self.view@@))
        }
    }

    #[inline]
    fn take_partition(
        &mut self,
        partition: usize,
        limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<Self::Callbacks>>,
    ) -> PartitionResult<Self::Partition> {
        let ghost prior_consumers = self.consumers@;
        let ghost before_view = self.view@@;
        let ghost canonical = self.initial@[partition as int];
        proof {
            assert(self.partitions().contains(canonical));
        }
        let (count, event, _) = drain_single(
            &mut self.consumers[partition],
            Ghost(canonical),
            &mut self.consume,
            &mut self.stop,
            limit,
            Tracked(self.view.borrow_mut()),
            Tracked(None),
            Tracked(history),
            Tracked(callbacks),
        );
        proof {
            let after_view = self.view@@;
            ThreadView::contains_trans(after_view, before_view, self.orig_view@);
            assert forall|i: int| 0 <= i < self.consumers@.len() implies {
                &&& (#[trigger] self.consumers@[i]).same_handle_as(&self.initial@[i])
                &&& self.consumers@[i].requested_bounded_capacity().is_none()
                &&& self.initial@[i].requested_bounded_capacity().is_none()
                &&& (self.consumers@[i].spsc_attached_at(after_view)
                    || self.consumers@[i].mp_attached_at(after_view))
            } by {
                if i != partition as int {
                    assert(self.consumers@[i] == prior_consumers[i]);
                    if self.consumers@[i].spsc_attached_at(before_view) {
                        self.consumers@[i].spsc_attached_later(before_view, after_view);
                    } else {
                        self.consumers@[i].mp_attached_later(before_view, after_view);
                    }
                }
            };
        }
        (count, event)
    }
}

impl<'a, T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool> PartitionDrain
    for MultiDrainContext<'a, T, S, C, F>
{
    type Partition = Consumer<T, Multi, S>;
    type Callbacks = (C, Option<F>);
    type Item = T;
    type Anchor = ();

    closed spec fn partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    #[verifier::prophetic]
    closed spec fn future_partitions(&self) -> Seq<Self::Partition> {
        self.consumers@
    }

    closed spec fn anchor(&self) -> () {
        ()
    }

    closed spec fn callbacks(&self) -> Self::Callbacks {
        (self.consume, self.stop)
    }

    open spec fn uses_predicate(callbacks: Self::Callbacks) -> bool {
        callbacks.1.is_some()
    }

    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& forall |i: int| 0 <= i < self.consumers@.len() ==>
            (#[trigger] self.consumers@[i]).permits_shared(None)
                && (self.consumers@[i].spsc_ready() || self.consumers@[i].mp_ready())
        &&& callbacks_ready::<T, C, F>(self.consume, self.stop)
    }

    #[inline]
    fn take_partition(
        &mut self,
        partition: usize,
        limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<Self::Callbacks>>,
    ) -> PartitionResult<Self::Partition> {
        let tracked mut view = ViewSeen::new();
        let (count, event, _, _) = drain_multi(
            &self.consumers[partition],
            &mut self.consume,
            &mut self.stop,
            limit,
            Tracked(&mut view), Tracked(None), Tracked(None), Tracked(None),
            Tracked(history),
            Tracked(callbacks),
        );
        (count, event)
    }
}

pub open spec fn predicate_mode<C, F>(
    states: Seq<((C, Option<F>), (C, Option<F>))>,
    present: bool,
) -> bool {
    forall|i: int| 0 <= i < states.len() ==> {
        let transition = #[trigger] states[i];
        transition.0.1.is_some() == present && transition.1.1.is_some() == present
    }
}

pub proof fn project_consumer<C, F>(
    states: Seq<((C, Option<F>), (C, Option<F>))>,
    consume: C,
    stop: Option<F>,
)
    requires callbacks_follow(states, (consume, stop)),
    ensures
        consume_handoffs(states).len() == states.len(),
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
pub open spec fn callbacks_ready<T, C: FnMut(T), F: FnMut(&T) -> bool>(
    consume: C,
    stop: Option<F>,
) -> bool {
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

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    #[inline]
    fn drain_selected<C, F>(
        &mut self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        start_partition: usize,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> (result: DrainOutcome<Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            old(self).checked_out(),
            old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            final(self).checked_out(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                old(self).consumer_partitions().len() as usize,
                start_partition % old(self).consumer_partitions().len() as usize,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), old(self).consumer_partitions()),
            result.1@.visits().len() == old(self).consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        let ghost orig_view = self._views.1@@;
        let ghost initial = self._initial@;
        proof { ThreadView::contains_refl(orig_view); }
        let partitions = self.consumers.len();
        let tracked init_view = *self._views.1.borrow();
        let mut drain = SingleDrainContext {
            consumers: &mut self.consumers,
            view: Tracked(init_view),
            initial: Ghost(initial),
            orig_view: Ghost(orig_view),
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions(
            &mut drain, partitions, start_partition, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        let SingleDrainContext { consumers: _consumers, view: returned_view, .. } = drain;
        finish_borrow(_consumers);
        self._views.1 = returned_view;
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            assert(after_view.contains(orig_view));
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, orig_view, self.acquired_views()[i]@);
            };
        }
        (total, Tracked(receipt))
    }

    #[inline]
    fn drain_selected_from_zero<C, F>(
        &mut self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> (result: DrainOutcome<Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            old(self).checked_out(),
            old(self).consumer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            final(self).checked_out(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                old(self).consumer_partitions().len() as usize,
                0,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), old(self).consumer_partitions()),
            result.1@.visits().len() == old(self).consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        let ghost orig_view = self._views.1@@;
        let ghost initial = self._initial@;
        proof { ThreadView::contains_refl(orig_view); }
        let partitions = self.consumers.len();
        let tracked init_view = *self._views.1.borrow();
        let mut drain = SingleDrainContext {
            consumers: &mut self.consumers,
            view: Tracked(init_view),
            initial: Ghost(initial),
            orig_view: Ghost(orig_view),
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions_from_zero(
            &mut drain, partitions, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        let SingleDrainContext { consumers: _consumers, view: returned_view, .. } = drain;
        finish_borrow(_consumers);
        self._views.1 = returned_view;
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            assert(after_view.contains(orig_view));
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, orig_view, self.acquired_views()[i]@);
            };
        }
        (total, Tracked(receipt))
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    #[inline]
    fn drain_selected<C, F>(
        &self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        start_partition: usize,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> (result: DrainOutcome<Consumer<T, Multi, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            self.checked_out(),
            self.consumer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                self.consumer_partitions().len() as usize,
                start_partition % self.consumer_partitions().len() as usize,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), self.consumer_partitions()),
            result.1@.visits().len() == self.consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        let consumers = self.consumers.as_slice();
        let partitions = consumers.len();
        let mut drain = MultiDrainContext {
            consumers,
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions(
            &mut drain, partitions, start_partition, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        (total, Tracked(receipt))
    }

    #[inline]
    fn drain_selected_from_zero<C, F>(
        &self,
        consume: C,
        stop: Option<F>,
        limit: u64,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> (result: DrainOutcome<Consumer<T, Multi, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            self.checked_out(),
            self.consumer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            limit == 0 || callbacks_ready::<T, C, F>(consume, stop),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effects(result.1@.visits()),
            drain_visits(
                result.1@.visits(),
                self.consumer_partitions().len() as usize,
                0,
                limit,
                result.0,
            ),
            visits_select(result.1@.visits(), self.consumer_partitions()),
            result.1@.visits().len() == self.consumer_partitions().len() || result.0 == limit,
            result.1@.handoffs().len() == result.1@.visits().len(),
            result.1@.initial() == (consume, stop),
            callbacks_follow(result.1@.handoffs(), (consume, stop)),
            predicate_mode(result.1@.handoffs(), stop.is_some()),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        let consumers = self.consumers.as_slice();
        let partitions = consumers.len();
        let mut drain = MultiDrainContext {
            consumers,
            consume,
            stop,
        };
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        let (total, Ghost(visits)) = drain_partitions_from_zero(
            &mut drain, partitions, limit, Tracked(history), Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(visits);
        (total, Tracked(receipt))
    }
}

} // verus!

macro_rules! partition_drains {
    ($role:ty, $recv:ty, $initial:ident, $after:ident) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Like [`Self::drain`], also stopping each partition's visit before its first matching item.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Tracked<PartitionReceipt<Consumer<T, $role, S>, (C, Option<F>)>>
                requires
                    $initial(self).checked_out(),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || callbacks_ready::<T, C, F>(consume, Some(stop)),
                ensures
                    $after(self).checked_out(),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.visits()),
                    drain_visits(trace@.visits(), $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(trace@.visits(), $initial(self).consumer_partitions()),
                    trace@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.handoffs().len() == trace@.visits().len(),
                    trace@.initial() == (consume, Some(stop)),
                    callbacks_follow(trace@.handoffs(), (consume, Some(stop))),
                    predicate_mode(trace@.handoffs(), true),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_while<C, F>(self: $recv, consume: C, stop: F, limit: u64) -> u64
            where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (count, _trace) = verus_exec_expr!(self.drain_selected_from_zero(consume, Some(stop), limit, Tracked(history)));
                proof_with! { |= _trace }
                count
            }

            /// Hands up to `limit` elements to `consume`, partition by partition, and returns how many.
            /// Each visit drains only the available FIFO prefix. A short visit leaves budget for
            /// later partitions.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).checked_out(),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    $after(self).checked_out(),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.visits()),
                    drain_visits(trace@.visits(), $initial(self).consumer_partitions().len() as usize, 0, limit, count),
                    visits_select(trace@.visits(), $initial(self).consumer_partitions()),
                    trace@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.handoffs().len() == trace@.visits().len(),
                    trace@.initial() == consume,
                    callbacks_follow(trace@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain<C: FnMut(T)>(self: $recv, consume: C, limit: u64) -> u64 {
                let (count, _trace) = verus_exec_expr!(self.drain_selected_from_zero(consume, no_stop(|_: &T| false), limit, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= Tracked(reported) }
                count
            }

            /// [`drain`](Self::drain) without a limit.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).checked_out(),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    forall|value: T| #[trigger] call_requires(consume, (value,)),
                ensures
                    $after(self).checked_out(),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.visits()),
                    drain_visits(trace@.visits(), $initial(self).consumer_partitions().len() as usize, 0, u64::MAX, count),
                    visits_select(trace@.visits(), $initial(self).consumer_partitions()),
                    trace@.visits().len() == $initial(self).consumer_partitions().len() || count == u64::MAX,
                    trace@.handoffs().len() == trace@.visits().len(),
                    trace@.initial() == consume,
                    callbacks_follow(trace@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_all<C: FnMut(T)>(self: $recv, consume: C) -> u64 {
                let (count, _trace) = verus_exec_expr!(self.drain_selected_from_zero(consume, no_stop(|_: &T| false), u64::MAX, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= Tracked(reported) }
                count
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[verus_spec(count =>
                with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>
                -> trace: Tracked<PartitionReceipt<Consumer<T, $role, S>, C>>
                requires
                    $initial(self).checked_out(),
                    $initial(self).consumer_partitions().len() > 0,
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    $after(self).checked_out(),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effects(trace@.visits()),
                    drain_visits(trace@.visits(), $initial(self).consumer_partitions().len() as usize,
                        start_partition % $initial(self).consumer_partitions().len() as usize, limit, count),
                    visits_select(trace@.visits(), $initial(self).consumer_partitions()),
                    trace@.visits().len() == $initial(self).consumer_partitions().len() || count == limit,
                    trace@.handoffs().len() == trace@.visits().len(),
                    trace@.initial() == consume,
                    callbacks_follow(trace@.handoffs(), consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_from<C>(self: $recv, consume: C, limit: u64, start_partition: usize) -> u64
            where C: FnMut(T),
            {
                let (count, _trace) = verus_exec_expr!(self.drain_selected(consume, no_stop(|_: &T| false), limit, start_partition, Tracked(history)));
                proof! {
                    assert(predicate_mode(_trace@.handoffs(), false));
                    project_consumer(_trace@.handoffs(), consume, None);
                }
                proof_decl! { let tracked reported = _trace.get().into_consumer(); }
                proof_with! { |= Tracked(reported) }
                count
            }
        }
    };
}

partition_drains!(Single, &mut Self, old, final);
partition_drains!(Multi, &Self, current, current);
