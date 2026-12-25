// verus: proven
use super::super::queue_utils::unsigned_multiply_high;
#[cfg(verus_keep_ghost)]
use super::trusted::Dispatch;
use super::trusted::{DispatchHistory, offer_multi, offer_single};
use super::{Multi, Producer, Role, Single, SlotStorage, TaggedSlot};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

verus! {

/// The producing side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedProducer<T, P: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) producers: Vec<Producer<T, P, S>>,
    pub(super) _identity: Ghost<FracGhost<()>>,
    pub(super) _views: (Ghost<Map<int, ViewSeen>>, Tracked<ViewSeen>),
}

pub type OfferObservation<T, H> = Option<(usize, H, T, Result<(), T>)>;

pub open spec fn offer_effect<T, H>(observation: OfferObservation<T, H>) -> Seq<Dispatch<H, T>> {
    match observation {
        Some((_, handle, item, result)) => seq![Dispatch::Offer(handle, item, result)],
        None => Seq::empty(),
    }
}

impl<T, P: Role, S: SlotStorage<T>> PartitionedProducer<T, P, S> {
    pub closed spec fn dispatch_identity(&self) -> Loc {
        self._identity@.id()
    }

    pub closed spec fn producer_partitions(&self) -> Seq<Producer<T, P, S>> {
        self.producers@
    }

    pub(super) proof fn producer_view(&self)
        ensures self.producer_partitions() == self.producers@, self.dispatch_identity() == self._identity@.id(),
    {}
}

pub open spec fn current<T>(value: T) -> T { value }

pub open spec fn observed_offer<T, P: Role, S: SlotStorage<T>>(
    configured: Seq<Producer<T, P, S>>,
    partition: usize,
    item: T,
    result: Result<(), T>,
    observation: OfferObservation<T, Producer<T, P, S>>,
) -> bool {
    &&& if partition < configured.len() {
        observation == Some((partition, configured[partition as int], item, result))
    } else {
        observation.is_none() && result == Err(item)
    }
    &&& result matches Err(refused) ==> refused == item
}

} // verus!

macro_rules! partition_offers {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $offer:ident $(, $borrow:tt)?) => {
        verus! {
        impl<T, S: SlotStorage<T>> PartitionedProducer<T, $role, S> {
            #[inline]
            fn offer_selected(self: $recv, partition: usize, item: T,
                Tracked(history): Tracked<&mut DispatchHistory<Producer<T, $role, S>, T>>,
            )
                -> ((result, observation): (Result<(), T>, Ghost<OfferObservation<T, Producer<T, $role, S>>>))
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).producer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + offer_effect(observation@),
                    observed_offer($initial(self).producer_partitions(), partition, item, result, observation@),
                    $after(self).producer_partitions() == $initial(self).producer_partitions(),
            {
                if partition >= self.producers.len() {
                    return (Err(item), Ghost(None));
                }
                let (result, Ghost(offered)) = $offer(&$($borrow)? self.producers[partition], item, Tracked(&mut *history));
                (result, Ghost(Some((partition, offered.0, offered.1, offered.2))))
            }

            #[inline]
            fn offer_seed(self: $recv, seed: u64, item: T,
                Tracked(history): Tracked<&mut DispatchHistory<Producer<T, $role, S>, T>>,
            )
                -> ((result, observation): (Result<(), T>, Ghost<OfferObservation<T, Producer<T, $role, S>>>))
                requires $initial(self).producer_partitions().len() > 0, old(history).matches($initial(self).dispatch_identity(), $initial(self).producer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + offer_effect(observation@),
                    observation@.is_some(),
                    observation@.unwrap().0 as int
                        == seed as int * $initial(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
                    observed_offer($initial(self).producer_partitions(), observation@.unwrap().0, item, result, observation@),
                    $after(self).producer_partitions() == $initial(self).producer_partitions(),
            {
                let partition = unsigned_multiply_high(seed, self.producers.len() as u64) as usize;
                self.offer_selected(partition, item, Tracked(&mut *history))
            }
        }
        } // verus!

        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedProducer<T, $role, S> {
            /// Appends `item` to the named partition or returns it unchanged if the index is invalid.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, $role, S>, T>>
                -> observation: Ghost<OfferObservation<T, Producer<T, $role, S>>>
                requires old(history).matches($initial(self).dispatch_identity(), $initial(self).producer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + offer_effect(observation@),
                    observed_offer($initial(self).producer_partitions(), partition, item, result, observation@),
                    $after(self).producer_partitions() == $initial(self).producer_partitions(),
            )]
            #[inline]
            pub fn offer_to(self: $recv, partition: usize, item: T) -> Result<(), T> {
                let (result, _observation) = verus_exec_expr!(self.offer_selected(partition, item, Tracked(&mut *history)));
                proof_with! { |= _observation }
                result
            }

            /// Appends `item` to the partition `seed` maps to. The same seed always picks the same one.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, $role, S>, T>>
                -> observation: Ghost<OfferObservation<T, Producer<T, $role, S>>>
                requires $initial(self).producer_partitions().len() > 0, old(history).matches($initial(self).dispatch_identity(), $initial(self).producer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + offer_effect(observation@),
                    observation@.is_some(),
                    observation@.unwrap().0 as int
                        == seed as int * $initial(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
                    observed_offer($initial(self).producer_partitions(), observation@.unwrap().0, item, result, observation@),
                    $after(self).producer_partitions() == $initial(self).producer_partitions(),
            )]
            #[inline]
            pub fn offer_seeded(self: $recv, seed: u64, item: T) -> Result<(), T> {
                let (result, _observation) = verus_exec_expr!(self.offer_seed(seed, item, Tracked(&mut *history)));
                proof_with! { |= _observation }
                result
            }

            /// Appends `item` to a randomly chosen partition.
            #[verus_spec(result =>
                with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, $role, S>, T>>
                -> observation: Ghost<(u64, OfferObservation<T, Producer<T, $role, S>>)>
                requires $initial(self).producer_partitions().len() > 0, old(history).matches($initial(self).dispatch_identity(), $initial(self).producer_partitions()),
                ensures
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events().push(Dispatch::Seed(observation@.0)) + offer_effect(observation@.1),
                    observation@.1.is_some(),
                    observation@.1.unwrap().0 as int
                        == observation@.0 as int * $initial(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
                    observed_offer($initial(self).producer_partitions(), observation@.1.unwrap().0, item, result, observation@.1),
                    $after(self).producer_partitions() == $initial(self).producer_partitions(),
            )]
            #[inline]
            pub fn offer(self: $recv, item: T) -> Result<(), T> {
                proof_decl! { let ghost _step; }
                let seed = {
                    proof_with! { Tracked(&mut *history) => Ghost(_step) }
                    super::partition_seed::<Producer<T, $role, S>, T>()
                };
                let (result, _observation) = verus_exec_expr!(self.offer_seed(seed, item, Tracked(&mut *history)));
                proof_decl! { let ghost selected = (seed, _observation@); }
                proof_with! { |= Ghost(selected) }
                result
            }
        }
    };
}

partition_offers!(Single, &mut Self, old, final, offer_single, mut);
partition_offers!(Multi, &Self, current, current, offer_multi);
