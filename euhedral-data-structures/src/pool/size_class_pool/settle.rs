// verus: proven
//! Reading a popped value and returning its slot, from the pair the class stack handed out, and
//! one step of the drain over a detached chain.

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ReturnRights;
#[cfg(verus_keep_ghost)]
use super::construction::{class_link_namespace, startup_bitmap_namespace};
#[cfg(verus_keep_ghost)]
use super::proof::{
    PairChain, SlotPair, actors_after_pop, actors_ready, chain_values, receipts_after_return,
    receipts_ready, skip_step, top as chain_top, values_step,
};
#[cfg(verus_keep_ghost)]
use super::value_slots::{SlotActors, SlotReturn};
use super::{EMPTY_INDEX, SizeClassPool};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::ActorPhase;

verus! {

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// The class head reads the same links the slots own, in the pool's shared banked storage.
    pub(super) open spec fn walks_class(&self, class: nat, base: int) -> bool {
        &&& class < CLASSES
        &&& self.head_at(class).uses(&self.lifo, class_link_namespace(base))
        &&& self.head_at(class).links() == self.slots.link_directory()
        &&& self.slots.capacity() == self.lifo.capacity() as nat
    }
}

pub(super) open spec fn receipts_seen<const CLASSES: usize>(
    pool: &SizeClassPool<CLASSES>,
    first: nat,
    done: int,
    receipts: Map<nat, SlotReturn>,
    view: ThreadView,
) -> bool {
    forall|k: int| 0 <= k < done && #[trigger] receipts.dom().contains((first + k) as nat)
        ==> pool.credit_seen(view, receipts[(first + k) as nat].receipt.element().1)
}

proof fn receipts_seen_after_return<const CLASSES: usize>(
    pool: &SizeClassPool<CLASSES>,
    first: nat,
    done: int,
    before: Map<nat, SlotReturn>,
    returned: SlotReturn,
    after: Map<nat, SlotReturn>,
    before_view: ThreadView,
    after_view: ThreadView,
)
    requires
        0 <= done,
        receipts_seen(pool, first, done, before, before_view),
        after_view.contains(before_view),
        pool.credit_seen(after_view, returned.receipt.element().1),
        after == before.insert((first + done) as nat, returned),
    ensures
        receipts_seen(pool, first, done + 1, after, after_view),
{
    assert forall|k: int| 0 <= k < done + 1
        && #[trigger] after.dom().contains((first + k) as nat)
        implies pool.credit_seen(after_view, after[(first + k) as nat].receipt.element().1) by {
        if k < done {
            assert(before.dom().contains((first + k) as nat));
            assert(after[(first + k) as nat] == before[(first + k) as nat]);
            pool.carry_credit_seen(
                before_view,
                after_view,
                before[(first + k) as nat].receipt.element().1,
            );
        } else {
            assert((first + k) as nat == (first + done) as nat);
            assert(after[(first + k) as nat] == returned);
        }
    };
}

} // verus!

/// One revision per delivery, including consecutive equal values.
#[inline(always)]
#[verus_verify]
#[verus_spec(
    with Tracked(delivered): Tracked<&mut Seq<u64>>
    requires call_requires(*old(callback), (value,)),
    ensures
        *final(callback) == *old(callback),
        call_ensures(*old(callback), (value,), ()),
        *final(delivered) == old(delivered).push(value),
)]
fn deliver<F: FnMut(u64)>(callback: &mut F, value: u64) {
    callback(value);
    proof_decl! { delivered.tracked_push(value); }
}

#[verus_verify]
impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Reads the value of a popped slot, then returns the slot, in that order.
    ///
    /// The pair is the one the class stack held for `idx`. It is consumed here: the value lease
    /// goes to the slot return together with the link permission and the returning actor, and
    /// the credit follows the read.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipt and remaining rights"
    )]
    #[verus_spec(value =>
        with Ghost(base): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(pair): Tracked<SlotPair>, Tracked(actors): Tracked<SlotActors>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(SlotReturn, ReturnRights)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            pair.held(&self.slots, idx, old(view)@),
            actors.matches(self.slots.slot_actor_id(), ActorPhase::Returning(idx)),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            value == pair.value.lease.value_owner().value,
            out@.1.spent_next(rights),
            out@.0.receipt.instance_id() == self.credit_id(),
            out@.0.receipt.element().0 == rights.next_id(),
            out@.0.receipt.element().2.returned_slot == Some(idx as nat),
            out@.0.publication.instance_id() == self.credit_id(),
            out@.0.publication.element().0 == idx,
            out@.0.publication.element().1.1.contains(old(view)@),
            final(view)@.contains(old(view)@),
            self.credit_seen(final(view)@, out@.0.receipt.element().1),
        no_unwind
    )]
    pub(super) fn finish_pop(&self, idx: u32) -> u64 {
        proof_decl! {
            let tracked SlotPair { value: published, link } = pair;
            let ghost before = view@;
        }
        let value = {
            proof_with! { Tracked(view), Tracked(&published) }
            self.slots.read(idx)
        };
        proof_decl! {
            let ghost after = view@;
            let tracked returned;
            SlotPair { value: published, link }.held_after(&self.slots, idx, before, after);
            ThreadView::contains_trans(after, before, published.view);
        }
        proof_with! {
            Ghost(base), Tracked(view), Tracked((published, link, actors)), Tracked(rights)
                => Tracked(returned)
        }
        self.return_next_slot(idx);
        proof_decl! {
            ThreadView::contains_trans(view@, after, before);
            ThreadView::contains_trans(returned.0.publication.element().1.1, after, before);
        }
        proof_with! { |= Tracked(returned) }
        value
    }

    /// One step of the walk: the top pair is read, its successor loaded and its slot returned.
    #[inline]
    #[verus_spec(value =>
        with Ghost(base): Ghost<int>, Ghost(class): Ghost<nat>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(chain): Tracked<PairChain>, Tracked(actors): Tracked<Map<nat, SlotActors>>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(PairChain, Map<nat, SlotActors>, ReturnRights, SlotReturn)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.walks_class(class, base),
            chain.valid(&self.slots),
            *old(next) == chain_top(chain.order), *old(next) != EMPTY_INDEX,
            old(view)@.contains(chain.view),
            actors_ready(chain.order, actors, self.slots.slot_actor_id()),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            value == chain.pairs[chain.order[0] as nat].value.lease.value_owner().value,
            chain_values(out@.0) == chain_values(chain).drop_first(),
            out@.0.valid(&self.slots),
            out@.0.order == chain.order.drop_first(),
            out@.0.view == chain.view,
            *final(next) == chain_top(out@.0.order),
            final(view)@.contains(old(view)@),
            actors_ready(out@.0.order, out@.1, self.slots.slot_actor_id()),
            out@.2.spent_next(rights),
            out@.3.receipt.instance_id() == self.credit_id(),
            out@.3.receipt.element().0 == rights.next_id(),
            out@.3.receipt.element().2.returned_slot == Some(chain.order[0] as nat),
            out@.3.publication.instance_id() == self.credit_id(),
            out@.3.publication.element().0 == chain.order[0],
            out@.3.publication.element().1.1.contains(old(view)@),
            self.credit_seen(final(view)@, out@.3.receipt.element().1),
        no_unwind
    )]
    pub(super) fn walk_step(&self, next: &mut u32) -> u64 {
        let idx = *next;
        proof_decl! {
            let ghost before_read = view@;
            let ghost order = chain.order;
            assert(chain.order.len() > 0);
            assert(idx == chain.order[0]);
            assert(chain.order.contains(idx));
            let tracked (rest, popped) = chain.pop(&self.slots, view@);
            let tracked mut actors = actors;
            let ghost actors_before = actors;
            let tracked actor = actors.tracked_remove(idx as nat);
            actors_after_pop(order, actors_before, actors, self.slots.slot_actor_id());
            self.slots.published_in_range(idx, popped.value);
            let tracked SlotPair { value: published, link } = popped;
        }
        let value = {
            proof_with! { Tracked(view), Tracked(&published) }
            self.slots.read(idx)
        };
        proof_decl! {
            let ghost after_read = view@;
            SlotPair { value: published, link }.held_after(&self.slots, idx, before_read, after_read);
            self.slots.published_in_range(idx, published);
            self.lifo.owns_successor(&self.head_at(class), idx, link, after_read, class_link_namespace(base));
        }
        let following = {
            proof_decl! { let ghost read; }
            proof_with! { Tracked(view), Tracked(&link) => Ghost(read) }
            self.lifo.successor(idx)
        };
        *next = following;
        proof_decl! {
            let ghost after_succ = view@;
            SlotPair { value: published, link }.held_after(&self.slots, idx, after_read, after_succ);
            let tracked both;
        }
        proof_with! {
            Ghost(base), Tracked(view), Tracked((published, link, actor)), Tracked(rights)
                => Tracked(both)
        }
        self.return_next_slot(idx);
        proof_decl! {
            let tracked (returned, spent) = both;
            ThreadView::contains_trans(after_succ, after_read, before_read);
            ThreadView::contains_trans(view@, after_succ, before_read);
            ThreadView::contains_trans(returned.publication.element().1.1, after_succ, before_read);
        }
        proof_with! { |= Tracked((rest, actors, spent, returned)) }
        value
    }

    /// Walks a detached chain from the top: each pair is read, its successor loaded, its slot
    /// returned, and only then is the callback run. The pairs are returned once each, in chain
    /// order. The cursor `next` names the first pair not yet returned at every loop head and
    /// again directly before each callback, where it is asserted.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipts and remaining rights"
    )]
    #[verus_spec(
        with Ghost(base): Ghost<int>, Ghost(class): Ghost<nat>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(chain): Tracked<PairChain>, Tracked(actors): Tracked<Map<nat, SlotActors>>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(Map<nat, SlotReturn>, ReturnRights, Seq<u64>)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.walks_class(class, base),
            chain.valid(&self.slots),
            *old(next) == chain_top(chain.order),
            old(view)@.contains(chain.view),
            actors_ready(chain.order, actors, self.slots.slot_actor_id()),
            rights.valid_for(self.credit_id()),
            rights.next_id() + chain.order.len() <= rights.end_id(),
            forall|v: u64| #[trigger] call_requires(f, (v,)),
        ensures
            *final(next) == EMPTY_INDEX,
            out@.2 == chain_values(chain),
            chain.order.len() == 0 ==> out@.1 == rights && out@.0.dom().is_empty(),
            out@.1.valid_for(self.credit_id()),
            out@.1.next_id() == rights.next_id() + chain.order.len(),
            out@.1.end_id() == rights.end_id(),
            receipts_ready(chain.order, rights.next_id(), chain.order.len() as int, out@.0, self.credit_id()),
            receipts_seen(self, rights.next_id(), chain.order.len() as int, out@.0, final(view)@),
            final(view)@.contains(old(view)@),
            forall|k: int| 0 <= k < chain_values(chain).len() ==>
                #[trigger] call_ensures(f, (chain_values(chain)[k],), ()),
    )]
    pub(super) fn drain_walk<F: FnMut(u64)>(&self, next: &mut u32, mut f: F) {
        proof_decl! {
            let tracked mut chain = chain;
            let tracked mut actors = actors;
            let ghost issued = rights;
            let tracked mut rights = rights;
            let ghost order0 = chain.order;
            let ghost first = rights.next_id();
            let ghost end0 = rights.end_id();
            let ghost view0 = view@;
            let ghost values0 = chain_values(chain);
            let ghost f0 = f;
            let tracked mut delivered = Seq::<u64>::tracked_empty();
            assert(values0.skip(0) =~= values0);
            ThreadView::contains_refl(view0);
            let tracked mut receipts = Map::<nat, SlotReturn>::tracked_empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.slots.well_formed(startup_bitmap_namespace(base)),
                self.walks_class(class, base),
                chain.valid(&self.slots),
                *next == chain_top(chain.order),
                view@.contains(view0),
                view@.contains(chain.view),
                actors_ready(chain.order, actors, self.slots.slot_actor_id()),
                rights.valid_for(self.credit_id()),
                rights.end_id() == end0,
                first <= rights.next_id(),
                first == rights.next_id() ==> rights == issued && receipts.dom().is_empty(),
                rights.next_id() - first + chain.order.len() == order0.len(),
                rights.next_id() + chain.order.len() <= rights.end_id(),
                chain.order == order0.skip(rights.next_id() - first),
                chain_values(chain) == values0.skip(rights.next_id() - first),
                values0.len() == order0.len(),
                f == f0,
                delivered.len() == rights.next_id() - first,
                forall|k: int| 0 <= k < delivered.len() ==> #[trigger] delivered[k] == values0[k],
                forall|k: int| 0 <= k < rights.next_id() - first ==>
                    #[trigger] call_ensures(f0, (values0[k],), ()),
                receipts_ready(order0, first, rights.next_id() - first, receipts, self.credit_id()),
                receipts_seen(self, first, rights.next_id() - first, receipts, view@),
                forall|v: u64| #[trigger] call_requires(f, (v,)),
            decreases chain.order.len(),
        ))]
        while *next != EMPTY_INDEX {
            proof_decl! {
                let ghost rights_before = rights;
                let ghost chain_before = chain;
                let ghost receipts_before = receipts;
                let ghost before = view@;
                let ghost values_before = chain_values(chain);
                let tracked both;
            }
            let value = {
                proof_with! {
                    Ghost(base), Ghost(class), Tracked(view), Tracked(chain), Tracked(actors),
                        Tracked(rights) => Tracked(both)
                }
                self.walk_step(next)
            };
            proof_decl! {
                let tracked (rest, rest_actors, spent, returned) = both;
                chain = rest;
                actors = rest_actors;
                rights = spent;
                super::available_slots::traffic::before_delivery(returned.receipt);
                receipts.tracked_insert(rights_before.next_id(), returned);
                receipts_after_return(
                    order0, first, rights_before.next_id() - first, receipts_before, returned,
                    receipts, self.credit_id(),
                );
                skip_step(order0, rights_before.next_id() - first, chain_before.order, chain.order);
                values_step(
                    values0, rights_before.next_id() - first, values_before, chain_values(chain),
                );
                ThreadView::contains_trans(view@, before, view0);
                ThreadView::contains_trans(view@, before, chain_before.view);
                receipts_seen_after_return(
                    self, first, rights_before.next_id() - first, receipts_before, returned,
                    receipts, before, view@,
                );
            }
            proof_decl! { assert(*next == chain_top(chain.order)); }
            {
                proof_with! { Tracked(&mut delivered) }
                deliver(&mut f, value);
            }
            proof_decl! {
                assert(value == values_before[0]);
                assert(value == values0[rights_before.next_id() - first]);
                assert(call_ensures(f0, (value,), ()));
            }
        }
        proof_decl! {
            assert(chain.order.len() == 0);
            assert(delivered =~= values0);
        }
        proof_with! { |= Tracked((receipts, rights, delivered)) }
        ()
    }

    /// One step of the unwind: the top pair's successor is loaded and its slot returned, with
    /// no read of the value and no callback.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipt and remaining custody"
    )]
    #[verus_spec(
        with Ghost(base): Ghost<int>, Ghost(class): Ghost<nat>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(chain): Tracked<PairChain>, Tracked(actors): Tracked<Map<nat, SlotActors>>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(PairChain, Map<nat, SlotActors>, ReturnRights, SlotReturn)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.walks_class(class, base),
            chain.valid(&self.slots),
            *old(next) == chain_top(chain.order), *old(next) != EMPTY_INDEX,
            old(view)@.contains(chain.view),
            actors_ready(chain.order, actors, self.slots.slot_actor_id()),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            out@.0.valid(&self.slots),
            out@.0.order == chain.order.drop_first(),
            out@.0.view == chain.view,
            *final(next) == chain_top(out@.0.order),
            final(view)@.contains(old(view)@),
            actors_ready(out@.0.order, out@.1, self.slots.slot_actor_id()),
            out@.2.spent_next(rights),
            out@.3.receipt.instance_id() == self.credit_id(),
            out@.3.receipt.element().0 == rights.next_id(),
            out@.3.receipt.element().2.returned_slot == Some(chain.order[0] as nat),
            out@.3.publication.instance_id() == self.credit_id(),
            out@.3.publication.element().0 == chain.order[0],
            out@.3.publication.element().1.1.contains(old(view)@),
            self.credit_seen(final(view)@, out@.3.receipt.element().1),
        no_unwind
    )]
    pub(super) fn unwind_step(&self, next: &mut u32) {
        let idx = *next;
        proof_decl! {
            let ghost before = view@;
            let ghost order = chain.order;
            assert(chain.order.len() > 0);
            assert(idx == chain.order[0]);
            assert(chain.order.contains(idx));
            let tracked (rest, popped) = chain.pop(&self.slots, view@);
            let tracked mut actors = actors;
            let ghost actors_before = actors;
            let tracked actor = actors.tracked_remove(idx as nat);
            actors_after_pop(order, actors_before, actors, self.slots.slot_actor_id());
            self.slots.published_in_range(idx, popped.value);
            let tracked SlotPair { value: published, link } = popped;
            self.lifo.owns_successor(&self.head_at(class), idx, link, before, class_link_namespace(base));
        }
        let following = {
            proof_decl! { let ghost read; }
            proof_with! { Tracked(view), Tracked(&link) => Ghost(read) }
            self.lifo.successor(idx)
        };
        *next = following;
        proof_decl! {
            let ghost after_succ = view@;
            SlotPair { value: published, link }.held_after(&self.slots, idx, before, after_succ);
            let tracked both;
        }
        proof_with! {
            Ghost(base), Tracked(view), Tracked((published, link, actor)), Tracked(rights)
                => Tracked(both)
        }
        self.return_next_slot(idx);
        proof_decl! {
            let tracked (returned, spent) = both;
            ThreadView::contains_trans(view@, after_succ, before);
            ThreadView::contains_trans(returned.publication.element().1.1, after_succ, before);
        }
        proof_with! { |= Tracked((rest, actors, spent, returned)) }
        ()
    }

    /// Returns the pairs a drain did not reach, once each and in chain order, when its callback
    /// unwinds. `next` names the first pair not yet returned; no callback runs.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipts and remaining rights"
    )]
    #[verus_spec(
        with Ghost(base): Ghost<int>, Ghost(class): Ghost<nat>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(chain): Tracked<PairChain>, Tracked(actors): Tracked<Map<nat, SlotActors>>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(Map<nat, SlotReturn>, ReturnRights)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.walks_class(class, base),
            chain.valid(&self.slots),
            *old(next) == chain_top(chain.order),
            old(view)@.contains(chain.view),
            actors_ready(chain.order, actors, self.slots.slot_actor_id()),
            rights.valid_for(self.credit_id()),
            rights.next_id() + chain.order.len() <= rights.end_id(),
        ensures
            *final(next) == EMPTY_INDEX,
            out@.1.valid_for(self.credit_id()),
            out@.1.next_id() == rights.next_id() + chain.order.len(),
            out@.1.end_id() == rights.end_id(),
            receipts_ready(chain.order, rights.next_id(), chain.order.len() as int, out@.0, self.credit_id()),
            final(view)@.contains(old(view)@),
    )]
    pub(super) fn unwind_walk(&self, next: &mut u32) {
        proof_decl! {
            let tracked mut chain = chain;
            let tracked mut actors = actors;
            let tracked mut rights = rights;
            let ghost order0 = chain.order;
            let ghost first = rights.next_id();
            let ghost end0 = rights.end_id();
            let ghost view0 = view@;
            ThreadView::contains_refl(view0);
            let tracked mut receipts = Map::<nat, SlotReturn>::tracked_empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.slots.well_formed(startup_bitmap_namespace(base)),
                self.walks_class(class, base),
                chain.valid(&self.slots),
                *next == chain_top(chain.order),
                view@.contains(view0),
                view@.contains(chain.view),
                actors_ready(chain.order, actors, self.slots.slot_actor_id()),
                rights.valid_for(self.credit_id()),
                rights.end_id() == end0,
                first <= rights.next_id(),
                rights.next_id() - first + chain.order.len() == order0.len(),
                rights.next_id() + chain.order.len() <= rights.end_id(),
                chain.order == order0.skip(rights.next_id() - first),
                receipts_ready(order0, first, rights.next_id() - first, receipts, self.credit_id()),
                decreases chain.order.len(),
        ))]
        while *next != EMPTY_INDEX {
            proof_decl! {
                let ghost rights_before = rights;
                let ghost chain_before = chain;
                let ghost receipts_before = receipts;
                let ghost before = view@;
                let tracked both;
            }
            proof_with! {
                Ghost(base), Ghost(class), Tracked(view), Tracked(chain), Tracked(actors),
                    Tracked(rights) => Tracked(both)
            }
            self.unwind_step(next);
            proof_decl! {
                let tracked (rest, rest_actors, spent, returned) = both;
                chain = rest;
                actors = rest_actors;
                rights = spent;
                receipts.tracked_insert(rights_before.next_id(), returned);
                receipts_after_return(
                    order0, first, rights_before.next_id() - first, receipts_before, returned,
                    receipts, self.credit_id(),
                );
                skip_step(order0, rights_before.next_id() - first, chain_before.order, chain.order);
                ThreadView::contains_trans(view@, before, view0);
                ThreadView::contains_trans(view@, before, chain_before.view);
            }
        }
        proof_decl! { assert(chain.order.len() == 0); }
        proof_with! { |= Tracked((receipts, rights)) }
        ()
    }
}
