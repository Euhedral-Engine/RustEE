// verus: proven
use super::super::queue::consumer_claims::clear_all;
#[cfg(verus_keep_ghost)]
use super::super::queue::consumer_claims::{ClearObservation, attempted_claims};
use super::drains::PartitionedConsumer;
#[cfg(verus_keep_ghost)]
use super::drains::current;
use super::trusted::{clear_multi, clear_single, peek_multi, peek_multi_once, peek_single};
use super::{Consumer, Multi, Role, Single, SlotStorage};
use vstd::prelude::*;

verus! {

impl<T, C: Role, S: SlotStorage<T>> PartitionedConsumer<T, C, S> {
    pub closed spec fn consumer_partitions(&self) -> Seq<Consumer<T, C, S>> {
        self.consumers@
    }

    pub(super) proof fn consumer_view(&self)
        ensures self.consumer_partitions() == self.consumers@,
    {}
}

pub type Lookup<P> = (usize, P, bool);
pub type ReadObservation<P, T> = Option<(P, Option<T>)>;
pub type ScanObservation<P, T> = (Seq<Lookup<P>>, ReadObservation<P, T>);
pub type CallbackObservation<P, F, R> = Option<(P, F, Option<R>)>;
type ReadResult<'a, T, P> = (Option<&'a T>, Ghost<ReadObservation<P, T>>);
type ScanResult<'a, T, P> = (Option<&'a T>, Ghost<ScanObservation<P, T>>);
type CallbackResult<P, F, R> = (Option<R>, Ghost<CallbackObservation<P, F, R>>);
type LookupResult<R, P> = (Option<R>, Ghost<Seq<Lookup<P>>>);
type CallbackLookupResult<R, P, F> = (Option<R>, Ghost<(Seq<Lookup<P>>, F)>);
type ClearedPartitions<P> = ((), Ghost<Seq<P>>);

pub open spec fn selected_consumer<P>(consumers: Seq<P>, index: usize, selected: Option<P>) -> bool {
    if index < consumers.len() {
        selected == Some(consumers[index as int])
    } else {
        selected.is_none()
    }
}

pub open spec fn selected_clear<P>(
    consumers: Seq<P>, index: usize, selected: Option<P>, cleared: bool, can_contend: bool,
) -> bool {
    &&& selected_consumer(consumers, index, selected)
    &&& cleared ==> selected.is_some()
    &&& !can_contend ==> cleared == selected.is_some()
}

pub open spec fn peek_observed<T, P>(value: Option<&T>, observation: ReadObservation<P, T>) -> bool {
    match observation {
        Some((_, sampled)) => match value {
            Some(item) => sampled == Some(*item),
            None => sampled.is_none(),
        },
        None => value.is_none(),
    }
}

pub open spec fn peek_consumer<P, T>(observation: ReadObservation<P, T>) -> Option<P> {
    match observation {
        Some((selected, _)) => Some(selected),
        None => None,
    }
}

pub open spec fn first_match<P>(consumers: Seq<P>, lookups: Seq<Lookup<P>>, found: bool) -> bool {
    &&& lookups.len() <= consumers.len()
    &&& if found { lookups.len() > 0 } else { lookups.len() == consumers.len() }
    &&& forall|i: int| 0 <= i < lookups.len() ==> {
        let lookup = #[trigger] lookups[i];
        lookup == (i as usize, consumers[i], i + 1 == lookups.len() && found)
    }
}

pub open spec fn lookup_consumer<P, F, R>(observation: CallbackObservation<P, F, R>) -> Option<P> {
    match observation {
        Some((selected, _, _)) => Some(selected),
        None => None,
    }
}

pub open spec fn observed_callback<P, F, R>(observation: CallbackObservation<P, F, R>, look: F, value: Option<R>) -> bool {
    match observation {
        Some((_, callback, result)) => callback == look && result == value,
        None => value.is_none(),
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    #[inline]
    fn peek_selected(&mut self, partition: usize) -> ((value, observation): ReadResult<'_, T, Consumer<T, Single, S>>)
        ensures
            selected_consumer(old(self).consumer_partitions(), partition, peek_consumer(observation@)),
            peek_observed(value, observation@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof { self.consumer_view(); }
        if partition >= self.consumers.len() {
            return (None, Ghost(None));
        }
        let (value, Ghost(observation)) = peek_single(&mut self.consumers[partition]);
        (value, Ghost(Some(observation)))
    }

    #[inline]
    fn peek_in_order(&mut self) -> ((value, observation): ScanResult<'_, T, Consumer<T, Single, S>>)
        ensures
            first_match(old(self).consumer_partitions(), observation@.0, observation@.1.is_some()),
            observation@.1 is Some ==> observation@.1.unwrap().0 == observation@.0.last().1,
            peek_observed(value, observation@.1),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        let (found, Ghost(lookups)) = self.find_front();
        let Some(index) = found else {
            return (None, Ghost((lookups, None)));
        };
        let (value, Ghost(observed)) = self.peek_selected(index);
        (value, Ghost((lookups, observed)))
    }

    #[inline]
    fn find_front(&mut self) -> ((found, lookups): LookupResult<usize, Consumer<T, Single, S>>)
        ensures
            first_match(old(self).consumer_partitions(), lookups@, found.is_some()),
            found is Some ==> found.unwrap() + 1 == lookups@.len(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof { self.consumer_view(); }
        let ghost configured = self.consumer_partitions();
        let ghost mut lookups = Seq::<Lookup<Consumer<T, Single, S>>>::empty();
        let mut index = 0;
        let len = self.consumers.len();
        while index < len
            invariant
                configured.len() == len,
                index == lookups.len() <= len,
                self.consumer_partitions() == configured,
                configured == old(self).consumer_partitions(),
                forall|i: int| 0 <= i < lookups.len() ==> (#[trigger] lookups[i]) == (i as usize, configured[i], false),
            decreases len - index,
        {
            let available = {
                let (value, Ghost(observed)) = self.peek_selected(index);
                let available = value.is_some();
                proof { lookups = lookups.push((index, observed.unwrap().0, available)); }
                available
            };
            if available {
                return (Some(index), Ghost(lookups));
            }
            index += 1;
        }
        (None, Ghost(lookups))
    }

    #[inline]
    fn clear_in_order(&mut self) -> ((_unit, cleared_partitions): ClearedPartitions<Consumer<T, Single, S>>)
        ensures
            cleared_partitions@ == old(self).consumer_partitions(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof { self.consumer_view(); }
        let ghost configured = self.consumer_partitions();
        let ghost mut cleared = Seq::<Consumer<T, Single, S>>::empty();
        let len = self.consumers.len();
        let mut index = 0;
        while index < len
            invariant
                index <= len == configured.len(),
                configured == old(self).consumer_partitions(),
                self.consumer_partitions() == configured,
                cleared == configured.take(index as int),
            decreases len - index,
        {
            proof { self.consumer_view(); }
            let (_cleared, Ghost(selected)) = clear_single(&mut self.consumers[index]);
            proof {
                self.consumer_view();
                assert(selected == configured[index as int]);
                cleared = cleared.push(selected);
                assert(cleared =~= configured.take(index as int + 1));
            }
            index += 1;
        }
        proof { assert(cleared =~= configured); }
        ((), Ghost(cleared))
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    #[inline]
    fn look_selected<R, F: FnOnce(&T) -> R>(&self, partition: usize, look: F)
        -> ((value, observation): CallbackResult<Consumer<T, Multi, S>, F, R>)
        requires
            partition < self.consumer_partitions().len() ==>
                forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            selected_consumer(self.consumer_partitions(), partition, lookup_consumer(observation@)),
            observed_callback(observation@, look, value),
    {
        proof { self.consumer_view(); }
        if partition >= self.consumers.len() {
            return (None, Ghost(None));
        }
        let (value, Ghost(observed)) = peek_multi(&self.consumers[partition], look);
        (value, Ghost(Some(observed)))
    }

    #[inline]
    fn find_with<R, F: FnOnce(&T) -> R>(&self, look: F)
        -> ((value, observation): CallbackLookupResult<R, Consumer<T, Multi, S>, F>)
        requires forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            first_match(self.consumer_partitions(), observation@.0, value.is_some()),
            observation@.1 == look,
    {
        proof { self.consumer_view(); }
        let ghost configured = self.consumer_partitions();
        let ghost mut lookups = Seq::<Lookup<Consumer<T, Multi, S>>>::empty();
        let mut callback = Some(look);
        let mut index = 0;
        let len = self.consumers.len();
        while index < len
            invariant
                configured.len() == len,
                index == lookups.len() <= len,
                self.consumer_partitions() == configured,
                self.consumers@ == configured,
                callback == Some(look),
                forall|value: &T| #[trigger] call_requires(look, (value,)),
                forall|i: int| 0 <= i < lookups.len() ==> (#[trigger] lookups[i]) == (i as usize, configured[i], false),
            decreases len - index,
        {
            let (value, Ghost(observed)) = peek_multi_once(&self.consumers[index], &mut callback);
            proof { lookups = lookups.push((index, observed.0, value.is_some())); }
            if value.is_some() {
                return (value, Ghost((lookups, observed.1)));
            }
            index += 1;
        }
        (None, Ghost((lookups, look)))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Removes every published element of every partition.
    #[verus_spec(
        with -> observed: Ghost<Seq<Consumer<T, Single, S>>>
        ensures
            observed@ == old(self).consumer_partitions(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    )]
    #[inline]
    pub fn clear(&mut self) {
        let (unit, _observed) = self.clear_in_order();
        proof_with! { |= _observed }
        unit
    }

    /// The oldest published element of one partition, left in place.
    #[verus_spec(value =>
        with -> observation: Ghost<ReadObservation<Consumer<T, Single, S>, T>>
        ensures
            selected_consumer(old(self).consumer_partitions(), partition, peek_consumer(observation@)),
            peek_observed(value, observation@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    )]
    #[inline]
    pub fn peek_partition(&mut self, partition: usize) -> Option<&T> {
        let (value, _observation) = self.peek_selected(partition);
        proof_with! { |= _observation }
        value
    }

    /// The oldest published element of the first partition that has one, left in place.
    #[verus_spec(value =>
        with -> observation: Ghost<ScanObservation<Consumer<T, Single, S>, T>>
        ensures
            first_match(old(self).consumer_partitions(), observation@.0, observation@.1.is_some()),
            observation@.1 is Some ==> observation@.1.unwrap().0 == observation@.0.last().1,
            peek_observed(value, observation@.1),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    )]
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        let (value, _observation) = self.peek_in_order();
        proof_with! { |= _observation }
        value
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    /// Runs `look` on the oldest published element of one partition.
    #[verus_spec(value =>
        with -> observation: Ghost<CallbackObservation<Consumer<T, Multi, S>, F, R>>
        requires
            partition < self.consumer_partitions().len() ==>
                forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            selected_consumer(self.consumer_partitions(), partition, lookup_consumer(observation@)),
            observed_callback(observation@, look, value),
    )]
    #[inline]
    pub fn peek_partition_with<R, F: FnOnce(&T) -> R>(
        &self,
        partition: usize,
        look: F,
    ) -> Option<R> {
        let (value, _observation) = self.look_selected(partition, look);
        proof_with! { |= _observation }
        value
    }

    /// Runs `look` on the oldest published element of the first partition that has one.
    #[verus_spec(value =>
        with -> observation: Ghost<(Seq<Lookup<Consumer<T, Multi, S>>>, F)>
        requires forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            first_match(self.consumer_partitions(), observation@.0, value.is_some()),
            observation@.1 == look,
    )]
    #[inline]
    pub fn peek_with<R, F: FnOnce(&T) -> R>(&self, look: F) -> Option<R> {
        let (value, _observation) = self.find_with(look);
        proof_with! { |= _observation }
        value
    }

    /// Clears every partition, or returns false without draining if any consumer is active.
    #[verus_spec(result =>
        with -> observed: Ghost<ClearObservation<Consumer<T, Multi, S>>>
        ensures
            result ==> attempted_claims(self.consumer_partitions(), self.consumer_partitions().len() as usize, observed@.0),
            result ==> observed@.1 == self.consumer_partitions(),
            !result ==> observed@.1.len() == 0,
            !result ==> 0 < observed@.0.len() <= self.consumer_partitions().len(),
            !result ==> attempted_claims(self.consumer_partitions(), (observed@.0.len() - 1) as usize, observed@.0),
    )]
    pub fn clear(&self) -> bool {
        proof! { self.consumer_view(); }
        let (result, _observed) = clear_all(self.consumers.as_slice());
        proof_with! { |= _observed }
        result
    }
}

macro_rules! partition_clear {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $clear:ident, $can_contend:literal $(, $borrow:tt)?) => {
        verus! {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            #[inline]
            fn clear_selected(self: $recv, partition: usize) -> ((cleared, observation): (bool, Ghost<Option<Consumer<T, $role, S>>>))
                ensures
                    selected_clear($initial(self).consumer_partitions(), partition, observation@, cleared, $can_contend),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            {
                proof { self.consumer_view(); }
                if partition >= self.consumers.len() {
                    return (false, Ghost(None));
                }
                let (cleared, Ghost(selected)) = $clear(&$($borrow)? self.consumers[partition]);
                proof { self.consumer_view(); }
                (cleared, Ghost(Some(selected)))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Clears the named partition, returning false if the index is absent or the claim is refused.
            #[verus_spec(cleared =>
                with -> observation: Ghost<Option<Consumer<T, $role, S>>>
                ensures
                    selected_clear($initial(self).consumer_partitions(), partition, observation@, cleared, $can_contend),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
            )]
            #[inline]
            pub fn clear_partition(self: $recv, partition: usize) -> bool {
                let (cleared, _observation) = self.clear_selected(partition);
                proof_with! { |= _observation }
                cleared
            }
        }
    };
}

partition_clear!(Single, &mut Self, old, final, clear_single, false, mut);
partition_clear!(Multi, &Self, current, current, clear_multi, true);
