// verus: proven
#[cfg(verus_keep_ghost)]
use super::super::queue::role_types::{MpOfferReceipt, SpscEnqueue};
use super::super::queue_utils::unsigned_multiply_high;
#[cfg(verus_keep_ghost)]
use super::OfferBudget;
#[cfg(verus_keep_ghost)]
use super::mp_access::PartitionedMpAccess;
#[cfg(verus_keep_ghost)]
use super::trusted::{Dispatch, DispatchHistory};
use super::{Multi, Producer, Role, Single, SlotStorage, TaggedSlot};
use crate::atomics::Leaving;
#[cfg(verus_keep_ghost)]
use crate::atomics::{CountMachine, LeavingHandle};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

/// Selects the partition for a counted offer.
#[derive(Clone, Copy)]
#[verus_verify]
pub enum OfferDestination {
    /// Draw a seed on the calling thread.
    Random,
    /// Use the same partition as a seeded offer.
    Seed(u64),
    /// Address a partition by its zero-based index.
    Partition(usize),
}

verus! {

impl OfferDestination {
    pub open spec fn recorded<T, S: SlotStorage<T>>(
        self, before: &DispatchHistory<Producer<T, Multi, S>, T>,
        after: &DispatchHistory<Producer<T, Multi, S>, T>,
        handles: Seq<Producer<T, Multi, S>>, partition: usize, item: T,
    ) -> bool {
        let offer = Dispatch::Offer {
            offer_handle: handles[partition as int], offer_item: item, offer_result: Ok(()),
        };
        &&& self.may_choose(partition as int, handles.len())
        &&& if self is Random {
            after.events()[before.events().len() as int] matches Dispatch::Seed { seed }
                && partition as int == seed as int * handles.len() / 0x1_0000_0000_0000_0000
                && after.events() == before.events().push(Dispatch::Seed { seed }).push(offer)
        } else {
            after.events() == before.events().push(offer)
        }
    }

    pub open spec fn funded<T, S: SlotStorage<T>>(
        self, partitions: nat, mp: &PartitionedMpAccess<T, S>, funds: &Map<int, OfferBudget>,
        count: InstanceId,
    ) -> bool {
        forall |p: int| self.may_choose(p, partitions) ==> {
            &&& #[trigger] funds.contains_key(p)
            &&& funds[p].bound(&mp.sessions[p], count)
            &&& funds[p].remaining() >= 2
        }
    }

    pub open spec fn may_choose(self, p: int, partitions: nat) -> bool {
        &&& 0 <= p < partitions
        &&& match self {
            Self::Random => true,
            Self::Partition(i) => p == i,
            Self::Seed(seed) => p == seed as int * partitions / 0x1_0000_0000_0000_0000,
        }
    }
}

/// The producing side of a [`PartitionedQueue`](super::PartitionedQueue).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(S)]
pub struct PartitionedProducer<T, P: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    pub(super) producers: Vec<Producer<T, P, S>>,
    pub(super) _identity: Ghost<FracGhost<()>>,
    pub(super) _views: (Ghost<Map<int, ViewSeen>>, Tracked<ViewSeen>),
    pub(super) _initial: Ghost<Seq<Producer<T, P, S>>>,
}

pub type OfferObservation<T, H> = Option<(usize, H, T, Result<(), T>)>;
type OfferResult<T, P, S> = (Result<(), T>, Ghost<OfferObservation<T, Producer<T, P, S>>>);

pub open spec fn offer_effect<T, H>(observation: OfferObservation<T, H>) -> Seq<Dispatch<H, T>> {
    match observation {
        Some((_, handle, item, result)) => seq![Dispatch::Offer {
            offer_handle: handle,
            offer_item: item,
            offer_result: result,
        }],
        None => Seq::empty(),
    }
}

impl<T, P: Role, S: SlotStorage<T>> PartitionedProducer<T, P, S> {
    pub closed spec fn dispatch_identity(&self) -> Loc {
        self._identity@.id()
    }

    pub closed spec fn producer_partitions(&self) -> Seq<Producer<T, P, S>> {
        if P::MULTI { self.producers@ } else { self._initial@ }
    }

    pub closed spec fn live_producers(&self) -> Seq<Producer<T, P, S>> {
        self.producers@
    }

    pub closed spec fn live_producers_ready(&self) -> bool {
        &&& self.producers@.len() == self._initial@.len()
        &&& forall|i: int| 0 <= i < self.producers@.len() ==> {
            &&& (#[trigger] self.producers@[i]).same_handle_as(&self._initial@[i])
            &&& self.producers@[i].requested_bounded_capacity().is_none()
            &&& self._initial@[i].requested_bounded_capacity().is_none()
            &&& (P::MULTI ==> self.producers@[i] == self._initial@[i])
            &&& (!P::MULTI ==> self.producers@[i].spsc_attached_at(self._views.1@@))
        }
    }

    pub(super) proof fn producer_view(&self)
        ensures
            self.producer_partitions() == if P::MULTI { self.producers@ } else { self._initial@ },
            self.live_producers() == self.producers@,
            self.dispatch_identity() == self._identity@.id(),
            self.live_producers_ready() == (
                self.producers@.len() == self._initial@.len()
                && forall|i: int| 0 <= i < self.producers@.len() ==> {
                    &&& (#[trigger] self.producers@[i]).same_handle_as(&self._initial@[i])
                    &&& self.producers@[i].requested_bounded_capacity().is_none()
                    &&& self._initial@[i].requested_bounded_capacity().is_none()
                    &&& (P::MULTI ==> self.producers@[i] == self._initial@[i])
                    &&& (!P::MULTI ==> self.producers@[i].spsc_attached_at(self._views.1@@))
                }
            ),
    {}
}

impl<T, S: SlotStorage<T>> PartitionedProducer<T, Single, S> {
    /// Only the selected writer can advance. An absent index leaves every writer untouched.
    pub open spec fn offered_to(&self, next: &Self, partition: usize, item: T) -> bool {
        let before = self.live_producers();
        let after = next.live_producers();
        let k = partition as int;
        &&& after.len() == before.len()
        &&& (forall |i: int| 0 <= i < before.len() && i != k ==> #[trigger] after[i] == before[i])
        &&& (k < before.len() ==> {
            let ticket = before[k].spsc_ticket();
            &&& after[k].spsc_ticket() == ticket + 1
            &&& after[k].spsc_registry() == before[k].spsc_registry()
            &&& (forall |t: int| t != ticket ==>
                #[trigger] after[k].enqueued_ticket(t) == before[k].enqueued_ticket(t))
            &&& after[k].enqueued_ticket(ticket) matches Some(issued)
                && issued.registry() == before[k].spsc_registry()
                && issued.ticket() == ticket
                && issued.item() == item
                && next.checkout_view().contains(issued.published_view())
        })
    }
}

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

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedProducer<T, Single, S> {
    #[inline]
    #[verus_spec(out =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
            -> receipt: Tracked<Option<SpscEnqueue<T, S>>>
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).producer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).producer_partitions() == old(self).producer_partitions(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.1@),
            observed_offer(old(self).producer_partitions(), partition, item, out.0, out.1@),
            old(self).offered_to(final(self), partition, item),
            partition < old(self).producer_partitions().len() ==> {
                &&& out.0 == Ok(())
                &&& receipt@ matches Some(enq)
                    && enq.item() == item
                    && enq.registry() == old(self).live_producers()[partition as int].spsc_registry()
                    && enq.ticket() == old(self).live_producers()[partition as int].spsc_ticket()
                    && final(self).checkout_view().contains(enq.published_view())
            },
            partition >= old(self).producer_partitions().len() ==> receipt@.is_none(),
        opens_invariants any
    )]
    fn offer_selected(&mut self, partition: usize, item: T) -> OfferResult<T, Single, S> {
        proof! {
            Single::requires_exclusive_ownership();
            self.producer_view();
            self.expose_views();
        }
        proof_decl! { let tracked opt_receipt; }
        let out = if partition >= self.producers.len() {
            proof! {
                ThreadView::contains_refl(self._views.1@@);
                opt_receipt = None;
            }
            (Err(item), verus_exec_expr! { Ghost(None) })
        } else {
            proof_decl! {
                let ghost prior_self = *self;
                let ghost before_view = self._views.1@@;
                let ghost canonical = self._initial@[partition as int];
                let tracked receipt;
                assert(self._initial@.contains(canonical));
            }
            let (result, _offered) = {
                proof_with! { Ghost(canonical), Tracked(self._views.1.borrow_mut()), Tracked(&mut *history) => Tracked(receipt) }
                super::trusted::offer_single(&mut self.producers[partition], item)
            };
            proof! {
                self.producer_view();
                self.expose_views();
                let ghost after_view = self._views.1@@;
                assert forall|i: int| 0 <= i < self.producers@.len() implies {
                    &&& (#[trigger] self.producers@[i]).same_handle_as(&self._initial@[i])
                    &&& self.producers@[i].requested_bounded_capacity().is_none()
                    &&& self._initial@[i].requested_bounded_capacity().is_none()
                    &&& (Single::MULTI ==> self.producers@[i] == self._initial@[i])
                    &&& (!Single::MULTI ==> self.producers@[i].spsc_attached_at(after_view))
                } by {
                    if i != partition as int {
                        assert(self.producers@[i] == prior_self.producers@[i]);
                        self.producers@[i].spsc_attached_later(before_view, after_view);
                    }
                };
                assert forall|i: int|
                    #![trigger self.producer_partitions()[i]]
                    #![trigger self.acquired_views().dom().contains(i)]
                    0 <= i < self.producer_partitions().len() implies
                    self.acquired_views().dom().contains(i)
                        && self.checkout_view().contains(self.acquired_views()[i]@)
                        && (Single::MULTI ==> self.producer_partitions()[i].shared_handle())
                        && (!Single::MULTI ==> self.producer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                    assert(prior_self.producer_partitions()[i] == self.producer_partitions()[i]);
                    ThreadView::contains_trans(after_view, before_view, self.acquired_views()[i]@);
                };
                opt_receipt = receipt;
            }
            (
                result,
                verus_exec_expr! { Ghost(Some((partition, _offered@.0, _offered@.1, _offered@.2))) },
            )
        };
        proof_with! { |= Tracked(opt_receipt) }
        out
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
            -> receipt: Tracked<Option<SpscEnqueue<T, S>>>
        requires
            old(self).checked_out(),
            old(self).producer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).producer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).producer_partitions() == old(self).producer_partitions(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.1@),
            out.1@.is_some(),
            out.1@.unwrap().0 as int
                == seed as int * old(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(old(self).producer_partitions(), out.1@.unwrap().0, item, out.0, out.1@),
            old(self).offered_to(final(self), out.1@.unwrap().0, item),
            out.0 == Ok(()),
            receipt@ matches Some(enq)
                && enq.item() == item
                && enq.registry() == old(self).live_producers()[out.1@.unwrap().0 as int].spsc_registry()
                && enq.ticket() == old(self).live_producers()[out.1@.unwrap().0 as int].spsc_ticket()
                && final(self).checkout_view().contains(enq.published_view()),
        opens_invariants any
    )]
    fn offer_seed(&mut self, seed: u64, item: T) -> OfferResult<T, Single, S> {
        proof! { self.producer_view(); }
        let partition = unsigned_multiply_high(seed, self.producers.len() as u64) as usize;
        proof_decl! { let tracked receipt; }
        let out = {
            proof_with! { Tracked(&mut *history) => Tracked(receipt) }
            self.offer_selected(partition, item)
        };
        proof_with! { |= Tracked(receipt) }
        out
    }

    /// Appends `item` to the named partition or returns it unchanged if the index is invalid.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
        -> out: (Ghost<OfferObservation<T, Producer<T, Single, S>>>, Tracked<Option<SpscEnqueue<T, S>>>)
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).producer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).producer_partitions() == old(self).producer_partitions(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.0@),
            observed_offer(old(self).producer_partitions(), partition, item, result, out.0@),
            old(self).offered_to(final(self), partition, item),
            partition < old(self).producer_partitions().len() ==> {
                &&& result == Ok(())
                &&& out.1@ matches Some(enq)
                    && enq.item() == item
                    && enq.registry() == old(self).live_producers()[partition as int].spsc_registry()
                    && enq.ticket() == old(self).live_producers()[partition as int].spsc_ticket()
                    && final(self).checkout_view().contains(enq.published_view())
            },
            partition >= old(self).producer_partitions().len() ==> out.1@.is_none(),
        opens_invariants any
    )]
    #[inline]
    pub fn offer_to(&mut self, partition: usize, item: T) -> Result<(), T> {
        proof_decl! { let tracked receipt; }
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history) => Tracked(receipt) }
            self.offer_selected(partition, item)
        };
        proof_with! { |= (_observation, Tracked(receipt)) }
        result
    }

    /// Appends `item` to the partition `seed` maps to. The same seed always picks the same one.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
        -> out: (Ghost<OfferObservation<T, Producer<T, Single, S>>>, Tracked<Option<SpscEnqueue<T, S>>>)
        requires
            old(self).checked_out(),
            old(self).producer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).producer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).producer_partitions() == old(self).producer_partitions(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.0@),
            out.0@.is_some(),
            out.0@.unwrap().0 as int
                == seed as int * old(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(old(self).producer_partitions(), out.0@.unwrap().0, item, result, out.0@),
            old(self).offered_to(final(self), out.0@.unwrap().0, item),
            result == Ok(()),
            out.1@ matches Some(enq)
                && enq.item() == item
                && enq.registry() == old(self).live_producers()[out.0@.unwrap().0 as int].spsc_registry()
                && enq.ticket() == old(self).live_producers()[out.0@.unwrap().0 as int].spsc_ticket()
                && final(self).checkout_view().contains(enq.published_view()),
        opens_invariants any
    )]
    #[inline]
    pub fn offer_seeded(&mut self, seed: u64, item: T) -> Result<(), T> {
        proof_decl! { let tracked receipt; }
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history) => Tracked(receipt) }
            self.offer_seed(seed, item)
        };
        proof_with! { |= (_observation, Tracked(receipt)) }
        result
    }

    /// Appends `item` to a randomly chosen partition.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
        -> out: (Ghost<(u64, OfferObservation<T, Producer<T, Single, S>>)>, Tracked<Option<SpscEnqueue<T, S>>>)
        requires
            old(self).checked_out(),
            old(self).producer_partitions().len() > 0,
            old(history).matches(old(self).dispatch_identity(), old(self).producer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).producer_partitions() == old(self).producer_partitions(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Seed { seed: out.0@.0 }) + offer_effect(out.0@.1),
            out.0@.1.is_some(),
            out.0@.1.unwrap().0 as int
                == out.0@.0 as int * old(self).producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(old(self).producer_partitions(), out.0@.1.unwrap().0, item, result, out.0@.1),
            old(self).offered_to(final(self), out.0@.1.unwrap().0, item),
            result == Ok(()),
            out.1@ matches Some(enq)
                && enq.item() == item
                && enq.registry() == old(self).live_producers()[out.0@.1.unwrap().0 as int].spsc_registry()
                && enq.ticket() == old(self).live_producers()[out.0@.1.unwrap().0 as int].spsc_ticket()
                && final(self).checkout_view().contains(enq.published_view()),
        opens_invariants any
    )]
    #[inline]
    pub fn offer(&mut self, item: T) -> Result<(), T> {
        proof_decl! {
            let ghost _step;
            let tracked receipt;
        }
        let seed = {
            proof_with! { Tracked(&mut *history) => Ghost(_step) }
            super::partition_seed::<Producer<T, Single, S>, T>()
        };
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history) => Tracked(receipt) }
            self.offer_seed(seed, item)
        };
        proof_decl! { let ghost selected = (seed, _observation@); }
        proof_with! { |= (Ghost(selected), Tracked(receipt)) }
        result
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedProducer<T, Multi, S> {
    /// Transfers one held entry to the queue when the item is published.
    /// An invalid index or a guard holding other than one entry returns the
    /// untouched item and leaves the held entries.
    /// The guard also leaves the entry on unwind before reservation.
    #[inline]
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(funds): Tracked<&mut Map<int, OfferBudget>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(handle): Tracked<LeavingHandle>
            -> out: (Ghost<usize>, Tracked<Option<MpOfferReceipt<T, S>>>,
                Tracked<Result<(), CountMachine::left>>)
        requires
            self.checked_out(), self.producer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            guard.wf(), handle.id() == guard.handle_id(),
            handle@.0 == 1 ==> destination.funded(
                self.producer_partitions().len(), old(mp), old(funds), guard.id(),
            ),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            *final(mp) == *old(mp),
            result.is_err() ==> *final(funds) == *old(funds),
            result.is_ok() ==> {
                let p = out.0@ as int;
                &&& final(funds).contains_key(p)
                &&& final(funds)[p].bound(&final(mp).sessions[p], guard.id())
                &&& final(funds)[p].remaining() + 2 == old(funds)[p].remaining()
                &&& *final(funds) == old(funds).insert(p, final(funds)[p])
            },
            final(view)@.contains(old(view)@),
            result.is_ok() == (out.0@ < self.producer_partitions().len()),
            handle@.0 == 1 ==> (destination matches OfferDestination::Partition(i) ==> out.0@ == i),
            handle@.0 == 1 ==> (destination matches OfferDestination::Seed(s) ==> out.0@ as int ==
                s as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000),
            handle@.0 != 1 ==> result == Err(item),
            result.is_err() ==> (handle@.0 != 1 || destination is Partition) && result == Err(item) &&
                final(history).events() == old(history).events() && *final(mp) == *old(mp)
                && out.1@.is_none() && (out.2@ matches Err(left) && left.instance_id() == guard.id() && left.count() == handle@.0),
            result.is_ok() ==> out.2@ == Ok(()),
            result.is_ok() ==> destination.recorded(
                old(history), final(history), self.producer_partitions(), out.0@, item,
            ),
            result.is_ok() ==> (out.1@ matches Some(r)
                && final(mp).sessions[out.0@ as int].published_offer(&r, item)
                && r.started_at() == old(view)@ && r.completed_at() == final(view)@
                && r.item() == Some(item) && r.slot_position() >= 0),
    )]
    pub fn offer_counted(
        &self,
        destination: OfferDestination,
        item: T,
        guard: Leaving<'_>,
    ) -> Result<(), T> {
        proof_decl! {
            Multi::permits_shared_ownership();
            self.producer_view();
            let tracked mut handle = handle;
            let ghost before = view@;
            let tracked receipt;
            let tracked settlement;
        }
        let held = {
            proof_with! { Tracked(&handle) }
            guard.held()
        };
        let partition = if held != 1 {
            self.producers.len()
        } else {
            match destination {
                OfferDestination::Partition(i) => i,
                OfferDestination::Seed(seed) => {
                    unsigned_multiply_high(seed, self.producers.len() as u64) as usize
                }
                OfferDestination::Random => {
                    let seed = {
                        proof_with! { Tracked(&mut *history) => _ }
                        super::partition_seed::<Producer<T, Multi, S>, T>()
                    };
                    unsigned_multiply_high(seed, self.producers.len() as u64) as usize
                }
            }
        };
        let result = if partition >= self.producers.len() {
            proof_decl! { let tracked left; }
            proof_with! { Tracked(&mut *view), Tracked(&mut handle) => Tracked(left) }
            guard.leave_now();
            proof! {
                mp.ready_later(self.producer_partitions(), before, view@);
                receipt = None;
                settlement = Err(left);
            }
            Err(item)
        } else {
            proof_decl! {
                let ghost part = partition as int;
                assert(destination.may_choose(part, self.producer_partitions().len()));
                assert(funds.contains_key(part));
                assert(funds[part].bound(&mp.sessions[part], guard.id()));
                let tracked mut grant = funds.tracked_remove(part);
                let tracked sent;
            }
            let result = {
                proof_with! {
                    Tracked(mp.sessions.tracked_borrow(part)), Tracked(mp.observers.tracked_borrow(part)),
                    Tracked(mp.budgets.tracked_borrow(part)), Tracked(&mut grant), Tracked(&mut *view), Tracked(handle) => Tracked(sent)
                }
                self.producers[partition].offer_guarded(item, guard)
            };
            proof! {
                history.append_offer(self.producers@[part], item, result);
                funds.tracked_insert(part, grant);
                assert(*funds =~= old(funds).insert(part, grant));
                mp.ready_later(self.producer_partitions(), before, view@);
                receipt = Some(sent);
                settlement = Ok(());
            }
            result
        };
        proof_with! { |= (Ghost(partition), Tracked(receipt), Tracked(settlement)) }
        result
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<Option<MpOfferReceipt<T, S>>>
        requires
            self.checked_out(),
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            partition < self.producer_partitions().len() ==> old(mp).has_budget(partition as int, 2),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.1@),
            observed_offer(self.producer_partitions(), partition, item, out.0, out.1@),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            final(mp).sessions == old(mp).sessions,
            final(mp).observers == old(mp).observers,
            final(view)@.contains(old(view)@),
            partition < self.producer_partitions().len() ==> {
                &&& out.0 == Ok(())
                &&& final(mp).budgets.contains_key(partition as int)
                &&& final(mp).budgets[partition as int].remaining()
                    == old(mp).budgets[partition as int].remaining() - 2
                &&& receipt@ matches Some(r)
                    && final(mp).sessions[partition as int].published_offer(&r, item)
                    && 0 <= r.slot_position()
                    && r.started_at() == old(view)@
                    && r.completed_at() == final(view)@
                    && r.item() == Some(item)
            },
            forall|i: int| i != partition as int ==>
                (#[trigger] final(mp).budgets.contains_key(i) == old(mp).budgets.contains_key(i))
                && (old(mp).budgets.contains_key(i) ==> final(mp).budgets[i] == old(mp).budgets[i]),
            partition >= self.producer_partitions().len() ==> {
                &&& *final(mp) == *old(mp)
                &&& *final(view) == *old(view)
                &&& receipt@.is_none()
            },
        opens_invariants any
    )]
    fn offer_selected(&self, partition: usize, item: T) -> OfferResult<T, Multi, S> {
        proof! {
            Multi::permits_shared_ownership();
            self.producer_view();
        }
        proof_decl! { let tracked opt_receipt; }
        let out = if partition >= self.producers.len() {
            proof! {
                ThreadView::contains_refl(view@);
                opt_receipt = None;
            }
            (Err(item), verus_exec_expr! { Ghost(None) })
        } else {
            proof_decl! {
                let ghost prior_mp = *mp;
                let ghost before_view = view@;
                let ghost part = partition as int;
                assert(self.producers@[part] == self.producer_partitions()[part]);
                assert(self.producer_partitions().contains(self.producers@[part]));
                assert(mp.sessions.contains_key(part));
                let tracked session_ref = mp.sessions.tracked_borrow(part);
                let tracked observer_ref = mp.observers.tracked_borrow(part);
                let tracked mut budget = mp.budgets.tracked_remove(part);
                let tracked receipt;
            }
            let (result, _offered) = {
                proof_with! {
                    Tracked(session_ref), Tracked(observer_ref), Tracked(&mut budget), Tracked(&mut *view), Tracked(&mut *history)
                    => Tracked(receipt)
                }
                super::trusted::offer_multi(&self.producers[partition], item)
            };
            proof! {
                mp.budgets.tracked_insert(part, budget);
                mp.preserve_after_partition_offer(&prior_mp, self.producer_partitions(), part, before_view, view@);
                opt_receipt = Some(receipt);
            }
            (
                result,
                verus_exec_expr! { Ghost(Some((partition, _offered@.0, _offered@.1, _offered@.2))) },
            )
        };
        proof_with! { |= Tracked(opt_receipt) }
        out
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<Option<MpOfferReceipt<T, S>>>
        requires
            self.checked_out(),
            self.producer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            old(mp).has_budget(seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000, 2),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.1@),
            out.1@.is_some(),
            out.1@.unwrap().0 as int
                == seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(self.producer_partitions(), out.1@.unwrap().0, item, out.0, out.1@),
            out.0 == Ok(()),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            final(mp).sessions == old(mp).sessions,
            final(mp).observers == old(mp).observers,
            final(view)@.contains(old(view)@),
            final(mp).budgets.contains_key(out.1@.unwrap().0 as int),
            final(mp).budgets[out.1@.unwrap().0 as int].remaining()
                == old(mp).budgets[out.1@.unwrap().0 as int].remaining() - 2,
            forall|i: int| i != out.1@.unwrap().0 as int ==>
                (#[trigger] final(mp).budgets.contains_key(i) == old(mp).budgets.contains_key(i))
                && (old(mp).budgets.contains_key(i) ==> final(mp).budgets[i] == old(mp).budgets[i]),
            receipt@ matches Some(r)
                && final(mp).sessions[out.1@.unwrap().0 as int].published_offer(&r, item)
                && 0 <= r.slot_position()
                && r.started_at() == old(view)@
                && r.completed_at() == final(view)@
                && r.item() == Some(item),
        opens_invariants any
    )]
    fn offer_seed(&self, seed: u64, item: T) -> OfferResult<T, Multi, S> {
        proof! {
            Multi::permits_shared_ownership();
            self.producer_view();
        }
        let partition = unsigned_multiply_high(seed, self.producers.len() as u64) as usize;
        proof_decl! {
            let ghost prior_mp = *mp;
            let ghost before_view = view@;
            let ghost part = partition as int;
            assert(0 <= part < self.producers@.len()) by (nonlinear_arith)
                requires
                    0 <= seed < 0x1_0000_0000_0000_0000,
                    0 < self.producers@.len(),
                    part == seed as int * self.producers@.len() / 0x1_0000_0000_0000_0000;
            assert(self.producers@[part] == self.producer_partitions()[part]);
            assert(self.producer_partitions().contains(self.producers@[part]));
            assert(mp.sessions.contains_key(part));
            let tracked session_ref = mp.sessions.tracked_borrow(part);
            let tracked observer_ref = mp.observers.tracked_borrow(part);
            let tracked mut budget = mp.budgets.tracked_remove(part);
            let tracked receipt;
        }
        let (result, _offered) = {
            proof_with! {
                Tracked(session_ref), Tracked(observer_ref), Tracked(&mut budget), Tracked(&mut *view), Tracked(&mut *history)
                => Tracked(receipt)
            }
            super::trusted::offer_multi(&self.producers[partition], item)
        };
        proof! {
            mp.budgets.tracked_insert(part, budget);
            mp.preserve_after_partition_offer(&prior_mp, self.producer_partitions(), part, before_view, view@);
        }
        let out = (
            result,
            verus_exec_expr! { Ghost(Some((partition, _offered@.0, _offered@.1, _offered@.2))) },
        );
        proof_with! { |= Tracked(Some(receipt)) }
        out
    }

    /// Appends `item` to the named partition or returns it unchanged if the index is invalid.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
        -> out: (Ghost<OfferObservation<T, Producer<T, Multi, S>>>, Tracked<Option<MpOfferReceipt<T, S>>>)
        requires
            self.checked_out(),
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            partition < self.producer_partitions().len() ==> old(mp).has_budget(partition as int, 2),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.0@),
            observed_offer(self.producer_partitions(), partition, item, result, out.0@),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            final(mp).sessions == old(mp).sessions,
            final(mp).observers == old(mp).observers,
            final(view)@.contains(old(view)@),
            partition < self.producer_partitions().len() ==> {
                &&& result == Ok(())
                &&& final(mp).budgets.contains_key(partition as int)
                &&& final(mp).budgets[partition as int].remaining()
                    == old(mp).budgets[partition as int].remaining() - 2
                &&& out.1@ matches Some(r)
                    && final(mp).sessions[partition as int].published_offer(&r, item)
                    && 0 <= r.slot_position()
                    && r.started_at() == old(view)@
                    && r.completed_at() == final(view)@
                    && r.item() == Some(item)
            },
            forall|i: int| i != partition as int ==>
                (#[trigger] final(mp).budgets.contains_key(i) == old(mp).budgets.contains_key(i))
                && (old(mp).budgets.contains_key(i) ==> final(mp).budgets[i] == old(mp).budgets[i]),
            partition >= self.producer_partitions().len() ==> {
                &&& *final(mp) == *old(mp)
                &&& *final(view) == *old(view)
                &&& out.1@.is_none()
            },
        opens_invariants any
    )]
    #[inline(never)]
    pub fn offer_to(&self, partition: usize, item: T) -> Result<(), T> {
        proof_decl! { let tracked receipt; }
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history), Tracked(&mut *mp), Tracked(&mut *view) => Tracked(receipt) }
            self.offer_selected(partition, item)
        };
        proof_with! { |= (_observation, Tracked(receipt)) }
        result
    }

    /// Appends `item` to the partition `seed` maps to. The same seed always picks the same one.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
        -> out: (Ghost<OfferObservation<T, Producer<T, Multi, S>>>, Tracked<Option<MpOfferReceipt<T, S>>>)
        requires
            self.checked_out(),
            self.producer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            old(mp).has_budget(seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000, 2),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + offer_effect(out.0@),
            out.0@.is_some(),
            out.0@.unwrap().0 as int
                == seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(self.producer_partitions(), out.0@.unwrap().0, item, result, out.0@),
            result == Ok(()),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            final(mp).sessions == old(mp).sessions,
            final(mp).observers == old(mp).observers,
            final(view)@.contains(old(view)@),
            final(mp).budgets.contains_key(out.0@.unwrap().0 as int),
            final(mp).budgets[out.0@.unwrap().0 as int].remaining()
                == old(mp).budgets[out.0@.unwrap().0 as int].remaining() - 2,
            forall|i: int| i != out.0@.unwrap().0 as int ==>
                (#[trigger] final(mp).budgets.contains_key(i) == old(mp).budgets.contains_key(i))
                && (old(mp).budgets.contains_key(i) ==> final(mp).budgets[i] == old(mp).budgets[i]),
            out.1@ matches Some(r)
                && final(mp).sessions[out.0@.unwrap().0 as int].published_offer(&r, item)
                && 0 <= r.slot_position()
                && r.started_at() == old(view)@
                && r.completed_at() == final(view)@
                && r.item() == Some(item),
        opens_invariants any
    )]
    #[inline]
    pub fn offer_seeded(&self, seed: u64, item: T) -> Result<(), T> {
        proof_decl! { let tracked receipt; }
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history), Tracked(&mut *mp), Tracked(&mut *view) => Tracked(receipt) }
            self.offer_seed(seed, item)
        };
        proof_with! { |= (_observation, Tracked(receipt)) }
        result
    }

    /// Appends `item` to a randomly chosen partition.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
            Tracked(mp): Tracked<&mut PartitionedMpAccess<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
        -> out: (Ghost<(u64, OfferObservation<T, Producer<T, Multi, S>>)>, Tracked<Option<MpOfferReceipt<T, S>>>)
        requires
            self.checked_out(),
            self.producer_partitions().len() > 0,
            old(history).matches(self.dispatch_identity(), self.producer_partitions()),
            old(mp).ready_for(self.producer_partitions(), old(view)@),
            old(mp).has_budget_all(self.producer_partitions().len() as int, 2),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Seed { seed: out.0@.0 }) + offer_effect(out.0@.1),
            out.0@.1.is_some(),
            out.0@.1.unwrap().0 as int
                == out.0@.0 as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000,
            observed_offer(self.producer_partitions(), out.0@.1.unwrap().0, item, result, out.0@.1),
            result == Ok(()),
            final(mp).ready_for(self.producer_partitions(), final(view)@),
            final(mp).sessions == old(mp).sessions,
            final(mp).observers == old(mp).observers,
            final(view)@.contains(old(view)@),
            final(mp).budgets.contains_key(out.0@.1.unwrap().0 as int),
            final(mp).budgets[out.0@.1.unwrap().0 as int].remaining()
                == old(mp).budgets[out.0@.1.unwrap().0 as int].remaining() - 2,
            forall|i: int| i != out.0@.1.unwrap().0 as int ==>
                (#[trigger] final(mp).budgets.contains_key(i) == old(mp).budgets.contains_key(i))
                && (old(mp).budgets.contains_key(i) ==> final(mp).budgets[i] == old(mp).budgets[i]),
            out.1@ matches Some(r)
                && final(mp).sessions[out.0@.1.unwrap().0 as int].published_offer(&r, item)
                && 0 <= r.slot_position()
                && r.started_at() == old(view)@
                && r.completed_at() == final(view)@
                && r.item() == Some(item),
        opens_invariants any
    )]
    #[inline]
    pub fn offer(&self, item: T) -> Result<(), T> {
        proof_decl! {
            let ghost _step;
            let tracked receipt;
        }
        let seed = {
            proof_with! { Tracked(&mut *history) => Ghost(_step) }
            super::partition_seed::<Producer<T, Multi, S>, T>()
        };
        proof! {
            Multi::permits_shared_ownership();
            self.producer_view();
            let ghost idx = seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000;
            assert(0 <= idx < self.producer_partitions().len()) by (nonlinear_arith)
                requires
                    0 <= seed < 0x1_0000_0000_0000_0000,
                    0 < self.producer_partitions().len(),
                    idx == seed as int * self.producer_partitions().len() / 0x1_0000_0000_0000_0000;
            assert(mp.has_budget(idx, 2));
        }
        let (result, _observation) = {
            proof_with! { Tracked(&mut *history), Tracked(&mut *mp), Tracked(&mut *view) => Tracked(receipt) }
            self.offer_seed(seed, item)
        };
        proof_decl! { let ghost selected = (seed, _observation@); }
        proof_with! { |= (Ghost(selected), Tracked(receipt)) }
        result
    }
}
