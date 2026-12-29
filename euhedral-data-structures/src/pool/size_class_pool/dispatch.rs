// verus: proven
//! Verified public operations for `SizeClassPool`: construction, push, pop, and drain.

#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::dispatch::progress::{
    Invocation, InvocationRight, Operation, RecordCounter,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use super::available_slots::{Awaiting, CreditReading, SlotCheckout};
#[cfg(verus_keep_ghost)]
use super::construction::{class_link_namespace, startup_bitmap_namespace};
use super::drain_guard::panic_default_pool;
#[cfg(verus_keep_ghost)]
use super::proof::{
    PairChain, PopSource, SlotPair, actors_ready, chain_values, receipts_ready, top as chain_top,
};
#[cfg(verus_keep_ghost)]
use super::value_slots::SlotActors;
#[cfg(verus_keep_ghost)]
use super::{
    CreditCall, CreditReceipt, CreditRequest, DrainReceipt, EMPTY_INDEX, PopReceipt, PushReceipt,
    ReturnRights, SizeClassPoolAccess, SizeClassPoolInitial, SlotReturn, ValuePublication,
    WithdrawnEntry,
};
use super::{SizeClassPool, SizeClassPoolCapacityError};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::dispatch::returning_actors;
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};

verus! {

/// Unwind guard that recycles any remaining detached chain entries if a drain callback panics.
pub(super) struct DrainGuard<'a, const CLASSES: usize> {
    pub(super) pool: &'a SizeClassPool<CLASSES>,
    pub(super) next: u32,
}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Consume the right from this decision only after the matching
    /// push has closed. Refusal records a response without publication.
    pub(super) proof fn record_decision(
        tracked &self, base: int, tracked startup: &SizeClassPoolInitial, class: usize,
        tracked event: &CreditReceipt, tracked pending: Awaiting, tracked closed: &InvocationRight,
    ) -> (tracked current: CreditReading)
        requires
            self.can_issue_credit(base, *startup), class < CLASSES,
            event.instance_id() == self.credit_id(), pending.instance_id() == self.credit_id(),
            pending.element() == event.element(), event.element().2.returned_slot.is_none(),
            closed.instance_id() == self.slot_actor_id(),
            closed.value().operation == Operation::Push(class, event.element().0),
            closed.value().result.is_some(),
            closed.value().result.unwrap().0 == if event.element().2.granted() { 1nat } else { 0nat },
        ensures
            current.instance_id() == self.credit_id(),
            current.element().accounted() && current.element().responses > 0,
            current.element().admissions.contains(event.element()),
            current.element().admissions.len() <= startup.credit_calls(),
    {
        self.project_credit_id();
        self.slots.log().respond(self.credit_issuer(base, startup), pending)
    }

    /// This later read still counts the held decision. The other
    /// response has already been recorded in the same credit history.
    pub(super) proof fn during_decision(
        tracked &self, base: int, tracked startup: &SizeClassPoolInitial,
        tracked pending: &Awaiting, tracked prior: &CreditReading,
    ) -> (counts: (nat, nat, nat))
        requires
            self.can_issue_credit(base, *startup), pending.instance_id() == self.credit_id(),
            prior.instance_id() == self.credit_id(),
        ensures
            counts.0 == counts.1 + counts.2,
            counts.0 <= startup.credit_calls(), counts.1 > 0, counts.2 >= prior.element().responses,
    {
        self.project_credit_id();
        self.slots.log().while_awaiting(self.credit_issuer(base, startup), pending, prior)
    }

    /// A caller may stop here after claiming the slot and before
    /// publishing. It keeps both the slot and the invocation right.
    pub(super) proof fn authorize_checkout(
        tracked &self, idx: u32, view: ThreadView, tracked invocation: InvocationRight,
        tracked claimed: SlotCheckout, class: usize, request: nat,
    ) -> (tracked paid: (InvocationRight, SlotCheckout, RecordCounter))
        requires
            self.slots.slot_actor_id() == self.lifo.slot_actor_id(),
            self.slots.acquired(idx, claimed, view),
            invocation.instance_id() == self.lifo.slot_actor_id(),
            invocation.value() == Invocation::start(Operation::Push(class, request)),
        ensures
            paid.0.instance_id() == invocation.instance_id(), paid.0.key() == invocation.key(),
            paid.0.value() == invocation.value().authorized(idx),
            self.slots.checked_out(idx, paid.1, view),
            paid.1.lease == claimed.lease, paid.1.link == claimed.link,
            paid.2.valid(invocation.instance_id()), paid.2.index() == invocation.key(), paid.2.used() == 0, paid.2.visits() == 0, paid.2.fresh_gate(),
    {
        let tracked SlotCheckout { lease, link, actors } = claimed;
        let tracked (launched, actor, counter) = invocation.authorize_push(self.lifo.slot_actor_catalog(), actors.actor, idx);
        (launched, SlotCheckout { lease, link, actors: SlotActors { actor, raw: actors.raw } }, counter)
    }

    /// Location of the class's physical rollover word.
    pub closed spec fn class_cohort(&self, class: nat) -> vstd::cell::CellId
        recommends class < CLASSES,
    {
        self.head_at(class).cohort_location()
    }

    /// A fixed upper bound on initialization credits for this catalog.
    pub closed spec fn startup_limit(&self) -> nat {
        self.lifo.slot_head_count() * (self.lifo.slot_actor_capacity() as nat)
    }

    /// Read the transfer counters at this observation, including
    /// withdrawals whose callbacks have yet to return.
    pub proof fn transfer_counts(tracked &self) -> (counts: crate::pool::banked_lifo::dispatch::progress::TransferCounts)
        ensures counts.bounded(), counts.startup <= self.startup_limit(),
    {
        self.lifo.slot_actor_catalog().census()
    }
}

proof fn wrap_returning_actors(
    order: Seq<u32>,
    tracked mut raw: Map<nat, (SlotActor, RawActorRight)>,
    catalog: InstanceId,
) -> (tracked wrapped: Map<nat, SlotActors>)
    requires returning_actors(order, raw, catalog),
    ensures
        wrapped.dom() == raw.dom(),
        actors_ready(order, wrapped, catalog),
    decreases raw.dom().len(),
{
    if raw.dom().is_empty() {
        return Map::tracked_empty();
    }
    let ghost before = raw;
    let slot = raw.dom().choose();
    let tracked (actor, idle) = raw.tracked_remove(slot);
    let tracked mut out = wrap_returning_actors_map(raw, catalog, before);
    out.tracked_insert(slot, SlotActors { actor, raw: idle });
    assert(out.dom() =~= before.dom());
    assert forall|s: u32| #[trigger] order.contains(s) implies {
        &&& out.dom().contains(s as nat)
        &&& out[s as nat].matches(catalog, crate::pool::banked_lifo::trusted::ActorPhase::Returning(s))
    } by {
        assert(before.dom().contains(s as nat));
        if s as nat == slot {
            assert(out[s as nat].actor == before[slot].0);
            assert(out[s as nat].raw == before[slot].1);
        } else {
            assert(out[s as nat].actor == before[s as nat].0);
            assert(out[s as nat].raw == before[s as nat].1);
        }
    };
    out
}

proof fn wrap_returning_actors_map(
    tracked mut raw: Map<nat, (SlotActor, RawActorRight)>,
    catalog: InstanceId,
    orig: Map<nat, (SlotActor, RawActorRight)>,
) -> (tracked wrapped: Map<nat, SlotActors>)
    requires
        forall|k: nat| #[trigger] raw.dom().contains(k) ==> orig.dom().contains(k) && raw[k] == orig[k],
    ensures
        wrapped.dom() == raw.dom(),
        forall|k: nat| #[trigger] wrapped.dom().contains(k) ==> {
            &&& wrapped[k].actor == orig[k].0
            &&& wrapped[k].raw == orig[k].1
        },
    decreases raw.dom().len(),
{
    if raw.dom().is_empty() {
        return Map::tracked_empty();
    }
    let ghost before = raw;
    let k = raw.dom().choose();
    let tracked (actor, idle) = raw.tracked_remove(k);
    let tracked mut out = wrap_returning_actors_map(raw, catalog, orig);
    out.tracked_insert(k, SlotActors { actor, raw: idle });
    assert(out.dom() =~= before.dom());
    out
}

} // verus!

#[verus_verify]
impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Creates an empty pool capped at [`DEFAULT_MAX_ENTRIES`](Self::DEFAULT_MAX_ENTRIES) entries.
    ///
    /// Allocates storage for all entries at construction.
    #[verus_spec(pool =>
        with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
            -> construction: Tracked<(ViewSeen, SizeClassPoolInitial)>
        ensures
            construction@.0@.contains(initial@),
            pool.slots() == Self::DEFAULT_MAX_ENTRIES,
            pool.heads_ready(base),
            pool.can_issue_credit(base, construction@.1),
            construction@.1.credit_calls() == 0,
            pool.started(Self::DEFAULT_MAX_ENTRIES, base, construction@.0@, construction@.1),
    )]
    pub fn new() -> Self {
        proof_decl! { let tracked construction; }
        let built = {
            proof_with! { Ghost(base), Tracked(initial) => Tracked(construction) }
            Self::with_max_entries(Self::DEFAULT_MAX_ENTRIES)
        };
        if built.is_err() {
            panic_default_pool(SizeClassPoolCapacityError {
                requested: Self::DEFAULT_MAX_ENTRIES,
            });
        }
        let pool = built.unwrap();
        proof_decl! {
            let tracked (view, startup, _) = construction;
            let tracked startup = startup.tracked_unwrap();
        }
        proof_with! { |= Tracked((view, startup)) }
        pool
    }

    /// Pushes `value` onto `class` in LIFO order.
    ///
    /// Returns `Err(value)` untouched if `class >= CLASSES` or the pool is at
    /// [`max_entries`](Self::max_entries). Capacity includes slots reserved by in-flight pushes.
    #[inline]
    #[verus_spec(result =>
        with Ghost(max_entries): Ghost<usize>, Ghost(base): Ghost<int>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(startup): Tracked<&SizeClassPoolInitial>,
            Tracked(access): Tracked<&mut SizeClassPoolAccess>,
            Tracked(call): Tracked<CreditCall>
            -> receipt: Tracked<PushReceipt>
        requires
            self.ready(max_entries, base, old(view)@, *startup),
            old(access).valid(),
            old(access).vault_id() == self.vault_id(),
            old(access).roster_id() == self.slot_actor_id(),
            old(access).capacity() == self.slots(),
            old(access).classes() == CLASSES as nat,
            call.instance_id() == self.credit_id(),
            call.value() == CreditRequest::Reserve,
        ensures
            final(view)@.contains(old(view)@),
            self.ready(max_entries, base, final(view)@, *startup),
            result is Ok ==> result == Ok(()),
            result is Err ==> result->Err_0 == value,
            class >= CLASSES ==> {
                &&& result is Err
                &&& final(view)@ == old(view)@
                &&& *final(access) == *old(access)
                &&& receipt@.invalid == Some(call)
                &&& receipt@.credit is None
                &&& receipt@.publication is None
                &&& receipt@.slot is None
            },
            class < CLASSES && result is Err ==> {
                &&& *final(access) == *old(access)
                &&& receipt@.invalid is None
                &&& receipt@.publication is None
                &&& receipt@.slot is None
                &&& receipt@.credit is Some
                &&& receipt@.credit->Some_0.instance_id() == self.credit_id()
                &&& receipt@.credit->Some_0.element().0 == call.key()
                &&& receipt@.credit->Some_0.element().2.full()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(view)@, ts)
                    ==> ts < receipt@.credit->Some_0.element().1
            },
            class < CLASSES && result is Ok ==> {
                &&& receipt@.invalid is None
                &&& receipt@.credit is Some
                &&& receipt@.credit->Some_0.instance_id() == self.credit_id()
                &&& receipt@.credit->Some_0.element().0 == call.key()
                &&& receipt@.credit->Some_0.element().2.granted()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(view)@, ts)
                    ==> ts < receipt@.credit->Some_0.element().1
                &&& receipt@.publication is Some
                &&& receipt@.slot is Some
                &&& {
                    let pub_rec = receipt@.publication.unwrap();
                    let idx = receipt@.slot.unwrap();
                    &&& pub_rec.valid()
                    &&& pub_rec.includes_decision(receipt@.credit.unwrap())
                    &&& {
                        let (decided, pending, answers) = pub_rec.decisions();
                        &&& decided <= startup.credit_calls() && answers > 0
                        &&& decided == pending + answers
                    }
                    &&& pub_rec.pool_id() == self.vault_id()
                    &&& pub_rec.slot() == idx
                    &&& pub_rec.head().is_some()
                    &&& {
                        let sample = pub_rec.head().unwrap();
                        &&& sample.catalog == self.slot_actor_id() && sample.ordinal == class
                        &&& sample.selector.loc() == self.class_head_identity(class as nat).0 && sample.root.loc() == self.class_cohort(class as nat)
                        &&& sample.charged(self.slots() as nat)
                        &&& sample.invocation == pub_rec.counts().0
                    }
                    &&& (idx as nat) < self.slots()
                    &&& pub_rec.class() == class
                    &&& pub_rec.value() == value
                    &&& old(access).pending() == final(access).pending()
                    &&& pub_rec.witnessed(self.slot_actor_id(), call.key(),
                        old(access).predecessor(), old(access).held_slot(), final(access).changes()((class as nat, None)))
                    &&& old(access).ordered_push(*final(access), class as nat, idx)
                    &&& old(access).after_push(*final(access), idx as nat, pub_rec.stamp(), class as nat, value)
                }
            },
    )]
    pub fn push(&self, class: usize, value: u64) -> Result<(), u64> {
        proof_decl! {
            let tracked calls = self.lifo.slot_actor_catalog();
            let ghost request = call.key();
            let ghost before_view = view@;
            self.project_ready_base(max_entries, base, before_view, *startup);
            let tracked invocation = access.open_push(calls, class, request);
            if class < CLASSES {
                self.project_ready_class(max_entries, base, before_view, *startup, class as nat);
            }
            let tracked admission;
        }
        let acquired = {
            proof_with! { Tracked(&mut *view), Ghost(startup_bitmap_namespace(base)), Tracked(call) => Tracked(admission) }
            self.slots.acquire::<CLASSES>(class, value)
        };
        let idx = match acquired {
            Ok(idx) => idx,
            Err(rejected) => {
                return {
                    proof_decl! {
                        if class < CLASSES {
                            assert forall|ts: nat| #[trigger] self.credit_seen(before_view, ts)
                                implies ts < admission.receipt->Some_0.element().1 by {
                                self.project_credit_seen(before_view, ts);
                            };
                        }
                        self.carry_ready(max_entries, base, before_view, view@, *startup);
                        let tracked closed = invocation.close(calls, 0);
                        if class < CLASSES {
                            self.record_decision(base, startup, class, admission.receipt.tracked_borrow(),
                                admission.pending.tracked_unwrap(), &closed);
                        }
                        let tracked failed = PushReceipt {
                            invalid: admission.invalid,
                            credit: admission.receipt,
                            publication: None,
                            slot: None,
                        };
                    }
                    proof_with! { |= Tracked(failed) }
                    Err(rejected)
                };
            }
        };
        proof_decl! {
            let ghost mid_view = view@;
            self.carry_ready(max_entries, base, before_view, mid_view, *startup);
            let tracked (launched, checkout, counter) = self.authorize_checkout(
                idx, mid_view, invocation, admission.checkout.tracked_unwrap(), class, request,
            );
            let tracked credit = admission.receipt;
            assert forall|ts: nat| #[trigger] self.credit_seen(before_view, ts)
                implies ts < credit->Some_0.element().1 by {
                self.project_credit_seen(before_view, ts);
            };
            let tracked pub_rec;
        }
        {
            proof_with! {
                Ghost(max_entries), Ghost(base), Tracked(&mut *view), Tracked(startup),
                Tracked(&mut *access), Tracked(checkout), Tracked(&launched), Tracked(counter) => Tracked(pub_rec)
            }
            self.publish(class, idx, value);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, mid_view, before_view);
            let tracked returned = launched.close(calls, 1);
            let tracked reading = self.record_decision(base, startup, class, credit.tracked_borrow(),
                admission.pending.tracked_unwrap(), &returned);
            let tracked pub_rec = access.record_response(calls, request, returned, pub_rec, reading, credit.unwrap());
            let tracked done = PushReceipt {
                invalid: None,
                credit,
                publication: Some(pub_rec),
                slot: Some(idx),
            };
        }
        proof_with! { |= Tracked(done) }
        Ok(())
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the publication witness"
    )]
    #[verus_spec(
        with Ghost(max_entries): Ghost<usize>, Ghost(base): Ghost<int>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(startup): Tracked<&SizeClassPoolInitial>,
            Tracked(access): Tracked<&mut SizeClassPoolAccess>,
            Tracked(checkout): Tracked<SlotCheckout>, Tracked(active): Tracked<&InvocationRight>,
            Tracked(counter): Tracked<RecordCounter>
            -> pub_rec: Tracked<ValuePublication>
        requires
            class < CLASSES,
            self.ready(max_entries, base, old(view)@, *startup),
            self.slots.checked_out(idx, checkout, old(view)@),
            active.instance_id() == self.slot_actor_id(), active.value().result.is_none(),
            counter.valid(self.slot_actor_id()), counter.index() == active.key(), counter.used() == 0, counter.visits() == 0, counter.fresh_gate(),
            active.value().banked, active.value().slot == Some(idx),
            old(access).valid(),
            old(access).vault_id() == self.vault_id(),
            old(access).roster_id() == self.slot_actor_id(),
            old(access).capacity() == self.slots(),
            old(access).classes() == CLASSES as nat,
        ensures
            final(view)@.contains(old(view)@),
            self.ready(max_entries, base, final(view)@, *startup),
            pub_rec@.valid(),
            pub_rec@.pool_id() == self.vault_id(),
            pub_rec@.slot() == idx,
            pub_rec@.class() == class,
            pub_rec@.value() == value,
            pub_rec@.head().is_some(),
            ({
                let sample = pub_rec@.head().unwrap();
                &&& sample.catalog == self.slot_actor_id() && sample.ordinal == class
                &&& sample.selector.loc() == self.class_head_identity(class as nat).0 && sample.root.loc() == self.class_cohort(class as nat)
                &&& sample.charged(self.slots() as nat)
                &&& sample.invocation == active.key()
            }),
            old(access).predecessor() == final(access).predecessor(),
            old(access).held_slot() == final(access).held_slot(),
            old(access).pending() == final(access).pending(),
            old(access).ordered_push(*final(access), class as nat, idx),
            old(access).after_push(*final(access), idx as nat, pub_rec@.stamp(), class as nat, value),
    )]
    pub(super) fn publish(&self, class: usize, idx: u32, value: u64) {
        let head = self.class_head(class);
        proof_decl! {
            let ghost before_view = view@;
            let ghost initial_access = *access;
            self.project_ready_class(max_entries, base, before_view, *startup, class as nat);
            self.vault.borrow().project_order(
                head, &self.lifo, class_link_namespace(base), &*access,
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            self.slots.owns_in_range(idx, checkout.lease);
            let tracked written;
        }
        {
            proof_with! { Tracked(&mut *view), Tracked(checkout) => Tracked(written) }
            self.slots.write(idx, value);
        }
        proof_decl! {
            let ghost after_write = view@;
            let tracked (published, mut link, actors) = written;
            self.slots.published_to_at(startup_bitmap_namespace(base), idx, published);
            let tracked mut roster_access = access.take_roster();
            let tracked (ticket, pub_rec) = self.vault.borrow().deposit(
                idx, class, value, published, &mut *access, create_open_invariant_credit(),
            );
            link.attach(ticket);
            ThreadView::contains_refl(after_write);
            let tracked held = (link, actors.actor, actors.raw);
            ThreadView::contains_trans(after_write, before_view, startup.head_view(class as nat));
            let tracked pushed;
        }
        {
            proof_with! {
                Tracked(&mut *view), Ghost(class_link_namespace(base)),
                Ghost(startup.head_view(class as nat)), Tracked(startup.borrow_banked()),
                Tracked(startup.borrow_actor_census()), Tracked(held),
                Tracked(&mut roster_access), Tracked(counter) => Tracked(pushed)
            }
            self.lifo.push(head, idx);
        }
        proof_decl! {
            self.use_class_head(class as nat, base, head);
            let ghost sample = head.progress(
                &self.lifo, class_link_namespace(base), pushed.0@, &pushed.1, active, create_open_invariant_credit(),
            );
            let tracked pub_rec = pub_rec.sampled(sample);
            access.put_roster(roster_access);
            SizeClassPoolAccess::rebalance_after_push(
                initial_access, *access, idx as nat, pub_rec.stamp(), class as nat, value,
            );
            self.vault.borrow().project_order(
                head, &self.lifo, class_link_namespace(base), &*access,
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            initial_access.same_predecessor(*access);
            initial_access.push_order(*access, class as nat, idx, pub_rec.stamp(), value);
            ThreadView::contains_trans(view@, after_write, before_view);
            self.carry_ready(max_entries, base, before_view, view@, *startup);
        }
        proof_with! { |= Tracked(pub_rec) }
        ()
    }

    /// Pops one value from `class` in LIFO order, or returns `None` if `class >= CLASSES` or the
    /// class is empty.
    #[inline]
    #[verus_spec(result =>
        with Ghost(max_entries): Ghost<usize>, Ghost(base): Ghost<int>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(startup): Tracked<&SizeClassPoolInitial>,
            Tracked(access): Tracked<&mut SizeClassPoolAccess>,
            Tracked(rights): Tracked<ReturnRights>
            -> receipt: Tracked<PopReceipt>
        requires
            self.ready(max_entries, base, old(view)@, *startup),
            old(access).valid(),
            old(access).vault_id() == self.vault_id(),
            old(access).roster_id() == self.slot_actor_id(),
            old(access).capacity() == self.slots(),
            old(access).classes() == CLASSES as nat,
            rights.valid_for(self.credit_id()),
            class < CLASSES ==> rights.next_id() < rights.end_id(),
        ensures
            final(view)@.contains(old(view)@),
            self.ready(max_entries, base, final(view)@, *startup),
            class >= CLASSES ==> result.is_none(),
            receipt@.edit == if old(access).scoped() && result.is_some() {
                Some(final(access).observation())
            } else { None },
            old(access).private() && class < CLASSES ==>
                (result.is_some() <==> old(access).class_count(class as nat) > 0),
            match result {
                None => {
                    &&& class >= CLASSES ==> *final(access) == *old(access)
                    &&& class < CLASSES ==> old(access).after_empty(*final(access), class as nat)
                    &&& receipt@.entry.is_none()
                    &&& receipt@.tips().is_none()
                    &&& receipt@.removed_stamp().is_none()
                    &&& receipt@.returned.is_none()
                    &&& receipt@.rights == rights
                    &&& (old(access).private() && class < CLASSES ==>
                        old(access).class_count(class as nat) == 0
                            && old(access).class_slots(class as nat).is_empty())
                },
                Some(v) => {
                    &&& class < CLASSES
                    &&& receipt@.entry.is_some()
                    &&& receipt@.returned.is_some()
                    &&& receipt@.rights.spent_next(rights)
                    &&& {
                        let e = receipt@.entry.unwrap();
                        let ret = receipt@.returned.unwrap();
                        &&& e.valid()
                        &&& e.pool_id() == self.vault_id()
                        &&& (e.slot() as nat) < self.slots()
                        &&& e.class() == class
                        &&& e.value() == v
                        &&& ret.receipt.instance_id() == self.credit_id()
                        &&& ret.receipt.element().0 == rights.next_id()
                        &&& ret.receipt.element().2.returned_slot == Some(e.slot() as nat)
                        &&& self.credit_seen(final(view)@, ret.receipt.element().1)
                        &&& ret.publication.instance_id() == self.credit_id()
                        &&& ret.publication.element().0 == e.slot()
                        &&& old(access).ordered_pop(*final(access), class as nat, e.slot())
                        &&& receipt@.removed(self, class as nat, old(view)@, final(view)@)
                        &&& receipt@.tips().is_some() && receipt@.tips().unwrap().0 == e.slot()
                        &&& receipt@.removed_stamp() == Some(e.stamp())
                        &&& old(access).scoped() && receipt@.tagged() ==>
                            final(access).observation().prior[class as nat][0] == e.slot()
                        &&& old(access).scoped() && !receipt@.tagged()
                            && final(access).observation().revision == final(access).observation().checked ==>
                            !final(access).observation().orders[class as nat].contains(e.slot())
                        &&& old(access).after_pop(*final(access), e.slot() as nat, e.stamp(), class as nat, v)
                    }
                },
            },
    )]
    pub fn pop(&self, class: usize) -> Option<u64> {
        proof_decl! {
            let tracked calls = self.lifo.slot_actor_catalog();
            let tracked invocation = calls.public_call(Operation::Pop(class));
        }
        let Some(head) = self.find_class_head(class) else {
            return {
                proof_decl! {
                    invocation.close(calls, 0);
                    ThreadView::contains_refl(view@);
                    let tracked empty = PopReceipt { entry: None, returned: None, rights, source: None, edit: None };
                    empty.empty_source();
                }
                proof_with! { |= Tracked(empty) }
                None
            };
        };
        proof_decl! {
            let tracked (launched, counter) = invocation.launch(calls);
            let ghost before_view = view@;
            let ghost initial_access = *access;
            self.project_ready_class(max_entries, base, before_view, *startup, class as nat);
            self.vault.borrow().project_order(
                head, &self.lifo, class_link_namespace(base), &*access,
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            let tracked mut roster_access = access.take_roster();
            let ghost mid_access = *access;
            let tracked popped;
        }
        let removed = {
            proof_with! {
                Tracked(&mut *view), Ghost(class_link_namespace(base)),
                Ghost(startup.head_view(class as nat)), Tracked(startup.borrow_banked()),
                Tracked(startup.borrow_actor_census()), Tracked(&mut roster_access), Tracked(counter) => Tracked(popped)
            }
            self.lifo.pop(head)
        };
        let Some(idx) = removed else {
            return {
                proof_decl! {
                    launched.close(calls, 0);
                    access.put_roster(roster_access);
                    SizeClassPoolAccess::same_vault_parts_trans(*access, mid_access, initial_access);
                    initial_access.empty_order(*access, class as nat);
                    if initial_access.private() {
                        initial_access.class_count_zero_iff_empty(class as nat);
                    }
                    self.carry_ready(max_entries, base, before_view, view@, *startup);
                    let tracked empty = PopReceipt { entry: None, returned: None, rights, source: None, edit: None };
                    empty.empty_source();
                }
                proof_with! { |= Tracked(empty) }
                None
            };
        };
        proof_decl! {
            let ghost after_pop = view@;
            let ghost source = PopSource { evidence: (popped.1@, popped.0.unwrap(), after_pop) };
            let tracked (custody_opt, _) = popped;
            let tracked (mut link, actor, raw) = custody_opt.tracked_unwrap();
            let tracked ticket = link.take_attachment();
            let tracked (published, entry) = self.vault.borrow().withdraw_one(
                idx, class, ticket, &mut *access, create_open_invariant_credit(),
            );
            self.slots.published_from_at(startup_bitmap_namespace(base), idx, published);
            self.slots.published_in_range(idx, published);
            let tracked pair = SlotPair::join(published, link, &self.slots, idx, after_pop);
            let tracked actors = SlotActors { actor, raw };
            access.put_roster(roster_access);
            SizeClassPoolAccess::rebalance_after_pop(
                initial_access, *access, idx as nat, entry.stamp(), class as nat, entry.value(),
            );
            self.vault.borrow().project_order(
                head, &self.lifo, class_link_namespace(base), &*access,
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            initial_access.pop_order(*access, class as nat, idx, entry.stamp(), entry.value());
            let tracked finished;
        }
        let value = {
            proof_with! {
                Ghost(base), Tracked(&mut *view), Tracked(pair), Tracked(actors),
                Tracked(rights) => Tracked(finished)
            }
            self.finish_pop(idx)
        };
        proof_decl! {
            let tracked (returned, remaining) = finished;
            ThreadView::contains_trans(view@, after_pop, before_view);
            self.carry_ready(max_entries, base, before_view, view@, *startup);
            let tracked receipt = PopReceipt {
                entry: Some(entry),
                source: Some(source),
                edit: if initial_access.scoped() { Some(access.observation()) } else { None },
                returned: Some(returned),
                rights: remaining,
            };
            receipt.record_source(self, class as nat, before_view, view@);
            launched.close(calls, 1);
        }
        proof_with! { |= Tracked(receipt) }
        Some(value)
    }

    /// Detaches all values currently in `class` and passes each one (LIFO order) to `f`.
    ///
    /// Does nothing if `class >= CLASSES` or the class is empty. If `f` panics, any remaining
    /// detached entries are still recycled before unwinding.
    #[allow(clippy::unused_unit, reason = "the proof returns the drain receipt")]
    #[verus_spec(
        with Ghost(max_entries): Ghost<usize>, Ghost(base): Ghost<int>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(startup): Tracked<&SizeClassPoolInitial>,
            Tracked(access): Tracked<&mut SizeClassPoolAccess>,
            Tracked(rights): Tracked<ReturnRights>
            -> receipt: Tracked<DrainReceipt>
        requires
            self.ready(max_entries, base, old(view)@, *startup),
            old(access).valid(),
            old(access).vault_id() == self.vault_id(),
            old(access).roster_id() == self.slot_actor_id(),
            old(access).capacity() == self.slots(),
            old(access).classes() == CLASSES as nat,
            rights.valid_for(self.credit_id()),
            class < CLASSES ==> rights.next_id()
                + (if old(access).private() { old(access).class_count(class as nat) } else { self.slots() })
                <= rights.end_id(),
            forall|v: u64| #[trigger] call_requires(f, (v,)),
        ensures
            final(view)@.contains(old(view)@),
            self.ready(max_entries, base, final(view)@, *startup),
            receipt@.order.no_duplicates(),
            receipt@.edit == if old(access).scoped() && receipt@.order.len() > 0 {
                Some(final(access).observation())
            } else { None },
            forall|slot: nat| #[trigger] receipt@.entries.dom().contains(slot) <==>
                slot < EMPTY_INDEX && receipt@.order.contains(slot as u32),
            receipt@.values.len() == receipt@.order.len(),
            receipt@.delivered == receipt@.values,
            receipt@.order.len() <= self.slots(),
            receipt@.rights.valid_for(self.credit_id()),
            receipt@.rights.next_id() == rights.next_id() + receipt@.order.len(),
            receipt@.rights.end_id() == rights.end_id(),
            forall|k: int| 0 <= k < receipt@.values.len() ==>
                #[trigger] call_ensures(f, (receipt@.values[k],), ()),
            class >= CLASSES ==> {
                &&& receipt@.order.len() == 0
                &&& *final(access) == *old(access)
            },
            receipt@.order.len() == 0 ==> {
                &&& receipt@.rights == rights
                &&& receipt@.entries.dom().is_empty()
                &&& receipt@.returns.dom().is_empty()
            },
            class < CLASSES ==> {
                &&& old(access).after_drain(*final(access), class as nat, receipt@.order, receipt@.entries)
                &&& forall|k: int| 0 <= k < receipt@.order.len() ==> {
                    let slot = (#[trigger] receipt@.order[k]) as nat;
                    let e = receipt@.entries[slot];
                    &&& slot < self.slots()
                    &&& receipt@.entries.dom().contains(slot)
                    &&& e.valid()
                    &&& e.pool_id() == self.vault_id()
                    &&& e.slot() == slot as u32
                    &&& e.class() == class
                    &&& e.value() == receipt@.values[k]
                    &&& receipt@.returns.dom().contains((rights.next_id() + k) as nat)
                    &&& receipt@.returns[(rights.next_id() + k) as nat].receipt.instance_id() == self.credit_id()
                    &&& receipt@.returns[(rights.next_id() + k) as nat].receipt.element().0 == rights.next_id() + k
                    &&& receipt@.returns[(rights.next_id() + k) as nat].receipt.element().2.returned_slot == Some(slot)
                    &&& self.credit_seen(final(view)@, receipt@.returns[(rights.next_id() + k) as nat].receipt.element().1)
                }
            },
    )]
    pub fn drain_class(&self, class: usize, f: impl FnMut(u64)) {
        proof_decl! {
            let tracked calls = self.lifo.slot_actor_catalog();
            let tracked invocation = calls.public_call(Operation::Drain(class));
        }
        let Some(head) = self.find_class_head(class) else {
            return {
                proof_decl! {
                    invocation.close(calls, 0);
                    ThreadView::contains_refl(view@);
                    let tracked empty = DrainReceipt {
                        edit: None,
                        order: Seq::empty(),
                        values: Seq::empty(),
                        delivered: Seq::empty(),
                        entries: Map::tracked_empty(),
                        returns: Map::tracked_empty(),
                        rights,
                    };
                }
                proof_with! { |= Tracked(empty) }
                ()
            };
        };
        proof_decl! {
            let tracked (launched, mut counter) = invocation.launch(calls);
            let tracked ticket = counter.take_gate(calls.id());
            let ghost before_view = view@;
            let ghost initial_access = *access;
            self.project_ready_class(max_entries, base, before_view, *startup, class as nat);
            self.vault.borrow().project_order(
                head, &self.lifo, class_link_namespace(base), &*access,
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            let tracked mut roster_access = access.take_roster();
            let ghost mid_access = *access;
            let tracked detached;
        }
        let next = {
            proof_with! {
                Tracked(&mut *view), Ghost(class_link_namespace(base)),
                Ghost(startup.head_view(class as nat)), Tracked(startup.borrow_banked()),
                Tracked(startup.borrow_actor_census()), Tracked(&mut roster_access), Tracked(ticket) => Tracked(detached)
            }
            self.lifo.detach(head)
        };
        let mut guard = DrainGuard { pool: self, next };
        proof_decl! {
            let ghost after_detach = view@;
            let tracked (chain_opt, actors_opt, _) = detached;
            let tracked (pairs, actors, entries) = if guard.next == EMPTY_INDEX {
                access.put_roster(roster_access);
                SizeClassPoolAccess::same_vault_parts_trans(*access, mid_access, initial_access);
                initial_access.empty_order(*access, class as nat);
                initial_access.drain_empty(*access, class as nat);
                if initial_access.private() {
                    initial_access.class_count_zero_iff_empty(class as nat);
                    assert(initial_access.order(class as nat) =~= Seq::<u32>::empty());
                    assert(initial_access.live_entries().remove_keys(initial_access.class_slots(class as nat))
                        =~= initial_access.live_entries());
                }
                (
                    PairChain { pairs: Map::tracked_empty(), order: Seq::empty(), view: after_detach },
                    Map::<nat, SlotActors>::tracked_empty(),
                    Map::<nat, WithdrawnEntry>::tracked_empty(),
                )
            } else {
                let tracked chain = chain_opt.tracked_unwrap();
                let tracked raw_actors = actors_opt.tracked_unwrap();
                let tracked actors = wrap_returning_actors(chain.order, raw_actors, self.slot_actor_id());
                let tracked (pairs, entries) = self.vault.borrow().withdraw_chain(
                    &self.slots, startup_bitmap_namespace(base), class, chain, after_detach,
                    &mut *access, create_open_invariant_credit(),
                );
                access.put_roster(roster_access);
                SizeClassPoolAccess::rebalance_after_drain(
                    initial_access, *access, class as nat, pairs.order, entries.dom(), entries,
                );
                (pairs, actors, entries)
            };
            let ghost order = pairs.order;
            let ghost values = chain_values(pairs);
            ThreadView::contains_refl(after_detach);
            assert(guard.next == chain_top(pairs.order));
            assert(values.len() == order.len());
            assert forall|slot: nat| #[trigger] entries.dom().contains(slot) <==>
                slot < EMPTY_INDEX && order.contains(slot as u32) by {}
            assert(order.len() <= self.slots());
            launched.snapshot(calls);
            let tracked walked;
        }
        {
            proof_with! {
                Ghost(base), Ghost(class as nat), Tracked(&mut *view), Tracked(pairs),
                Tracked(actors), Tracked(rights) => Tracked(walked)
            }
            self.drain_walk(&mut guard.next, f);
        }
        proof_decl! {
            let tracked (returns, remaining, delivered) = walked;
            ThreadView::contains_trans(view@, after_detach, before_view);
            self.carry_ready(max_entries, base, before_view, view@, *startup);
            assert(receipts_ready(order, rights.next_id(), order.len() as int, returns, self.credit_id()));
            assert(remaining.end_id() == rights.end_id());
            assert forall|k: int| 0 <= k < order.len() implies {
                let slot = (#[trigger] order[k]) as nat;
                let e = entries[slot];
                &&& slot < self.slots()
                &&& entries.dom().contains(slot)
                &&& e.valid()
                &&& e.pool_id() == self.vault_id()
                &&& e.slot() == slot as u32
                &&& e.class() == class
                &&& e.value() == values[k]
                &&& returns.dom().contains((rights.next_id() + k) as nat)
                &&& returns[(rights.next_id() + k) as nat].receipt.instance_id() == self.credit_id()
                &&& returns[(rights.next_id() + k) as nat].receipt.element().0 == rights.next_id() + k
                &&& returns[(rights.next_id() + k) as nat].receipt.element().2.returned_slot == Some(slot)
                &&& self.credit_seen(view@, returns[(rights.next_id() + k) as nat].receipt.element().1)
            } by {
                assert(order.contains(order[k]));
                assert(returns.dom().contains((rights.next_id() + k) as nat));
            };
            let ghost edit = if initial_access.scoped() && order.len() > 0 { Some(access.observation()) } else { None };
            let tracked receipt = DrainReceipt { edit, order, values, delivered, entries, returns, rights: remaining };
            launched.close(calls, order.len());
        }
        proof_with! { |= Tracked(receipt) }
        ()
    }
}

#[verus_verify]
impl<const CLASSES: usize> Default for SizeClassPool<CLASSES> {
    #[verus_spec(pool =>
        ensures pool.slots() == Self::DEFAULT_MAX_ENTRIES, pool.has_default_startup(),
    )]
    fn default() -> Self {
        proof_decl! { let tracked built; }
        #[allow(
            unused_mut,
            reason = "the default constructor stores erased startup rights"
        )]
        let mut pool = {
            proof_with! { Ghost(0), Tracked(ViewSeen::new()) => Tracked(built) }
            Self::new()
        };
        proof! {
            let before = pool;
            let initial = built;
            *pool.default_startup.borrow_mut() = Some(built);
            pool.preserve_default_startup(before, initial.0@, initial.1);
        }
        pool
    }
}
