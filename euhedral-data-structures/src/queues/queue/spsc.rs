// verus: proven
//! Verified single-consumer handle operations (`poll`, `peek`, `drain`, `clear`, `drain_to`).

use super::role_types::single_consumer::SpscDequeue;
use super::{Consumer, Single, Sink, SlotStorage};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::role_types::SpscPeek;
#[cfg(verus_keep_ghost)]
use super::sink::{SinkSpec, sink_transferred, sink_transferred_from};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::ParkingReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{PhysicalReader, ReaderLease};
#[cfg(verus_keep_ghost)]
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::{
    SpscActiveFront, spsc_active_slots, spsc_consumer_active, spsc_consumer_active_later,
};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use group_thread_view_axioms;

trait ClearStep<T, S: SlotStorage<T>> {
    fn clear_pass(
        consumer: &mut Consumer<T, Single, S>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(all_receipts): Tracked<&mut Map<int, SpscDequeue<T, S>>>,
        Ghost(total_cleared): Ghost<int>,
        Ghost(reg): Ghost<vstd::tokens::InstanceId>,
        Ghost(base_ticket): Ghost<int>,
    ) -> (drained: u64)
        requires
            old(consumer).spsc_attached_at(old(view)@),
            old(consumer).spsc_registry() == reg,
            0 <= total_cleared,
            old(consumer).spsc_ticket() == base_ticket + total_cleared,
            forall |i: int| #[trigger] old(all_receipts).contains_key(i) <==> 0 <= i < total_cleared,
            forall |i: int| 0 <= i < total_cleared ==> {
                let d = #[trigger] old(all_receipts)[i];
                &&& d.registry() == reg
                &&& d.ticket() == base_ticket + i
            },
        ensures
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).spsc_registry() == reg,
            final(consumer).spsc_attached_at(final(view)@),
            final(view)@.contains(old(view)@),
            final(consumer).spsc_ticket() == base_ticket + total_cleared + drained as int,
            forall |i: int| #[trigger] final(all_receipts).contains_key(i) <==> 0 <= i < total_cleared + drained as int,
            forall |i: int| 0 <= i < total_cleared + drained as int ==> {
                let d = #[trigger] final(all_receipts)[i];
                &&& d.registry() == reg
                &&& d.ticket() == base_ticket + i
            },
        opens_invariants any;
}

proof fn prepare_spsc_front<T, S: SlotStorage<T>>(
    tracked core: &Core<T, S>,
    role: RoleRight,
    tracked lease: ReaderLease,
    tracked active_opt: Option<SpscActiveFront<T, S>>,
    tracked view: ViewSeen,
    tracked c1: OpenInvariantCredit,
    tracked c2: OpenInvariantCredit,
    tracked c3: OpenInvariantCredit,
    tracked c4: OpenInvariantCredit,
) -> (tracked out: (Ghost<CellId>, PhysicalReader, Option<ParkingReceipt>, SpscActiveFront<T, S>))
    requires
        core.spsc_attached(),
        role.matches(&core.role_fields().consumer_flag()),
        view@.contains(role.required_view()),
        view@.contains(lease.required_view()),
        lease.matches(core.role_fields().consumer_flag().id(), role.stamp()),
        lease.head() == core.head_counter().loc(),
        lease.parking_id() == role.parking_id(),
        lease.parking_id() == core.reader_parking_id(),
        lease.physical().id() == core.spsc_reader_id(),
        active_opt.is_none() ==> {
            &&& lease.ready_to_return()
            &&& match lease.parking_receipt() {
                Some(r) => r.mark().is_some() ==> (
                    core.configuration().bounded_mode()
                    && Some(r.id()) == S::parking_id(core.bounded_state())
                    && r.matches_reader(lease.physical(), core.role_fields().consumer_flag().id())
                ),
                None => true,
            }
        },
        active_opt matches Some(active) ==> {
            &&& (lease.parking_receipt() matches Some(r) ==> {
                &&& r.mark().is_none()
                &&& Some(r.id()) == lease.parking_id()
            })
            &&& spsc_consumer_active(
                core, active.cursor, active.held, lease.physical(), view@,
                active.held matches Some(hf) && hf.word_loan.is_some(),
            )
            &&& lease.physical()@.published == spsc_front_ticket(lease.physical())
        },
    ensures
        out.0@ == lease.head(),
        out.1.id() == lease.physical().id(),
        out.1@.published == lease.physical()@.published,
        out.1@.published == spsc_front_ticket(out.1),
        !out.1@.parked,
        out.2.is_some() == lease.parking_receipt().is_some(),
        out.2 matches Some(r) ==> r.mark().is_none() && Some(r.id()) == lease.parking_id(),
        spsc_consumer_active(core, out.3.cursor, out.3.held, out.1, view@, false),
        out.3.held.is_some() == match active_opt {
            Some(active) => active.held.is_some(),
            None => lease.physical()@.front_parked
                || (lease.parking_receipt() matches Some(r) && r.mark().is_some()),
        },
    opens_invariants any
{
    let ghost flag_id = core.role_fields().consumer_flag().id();
    let tracked (Ghost(head), mut physical, receipt) = lease.into_spsc(flag_id, role.stamp());
    if active_opt.is_some() {
        let tracked mut active = active_opt.tracked_unwrap();
        core.restore_active_word_loan(&mut active, &mut physical, view@, c1);
        (Ghost(head), physical, receipt, active)
    } else {
        let tracked (active, out_receipt) = core.unpark_spsc_consumer(
            &mut physical, receipt, view, c1, c2, c3, c4,
        );
        (Ghost(head), physical, out_receipt, active)
    }
}

proof fn restore_consumer_spsc<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Single, S>,
    prior: &Consumer<T, Single, S>,
    view: ThreadView,
    before: ThreadView,
)
    requires
        consumer.arc() == prior.arc(),
        consumer.carried() == prior.carried(),
        view.contains(before),
        prior.spsc_attached_at(before),
        consumer.held_front().is_none(),
        consumer.carried_spsc_active().is_some(),
        consumer.carried_reader().is_some(),
        prior.carried_reader().is_some(),
        ({
            let active = consumer.carried_spsc_active().unwrap();
            let lease = consumer.carried_reader().unwrap();
            let old_lease = prior.carried_reader().unwrap();
            &&& lease.flag() == consumer.arc().role_fields().consumer_flag().id()
            &&& lease.stamp() == consumer.carried().unwrap().stamp()
            &&& lease.matches(lease.flag(), lease.stamp())
            &&& lease.head() == consumer.arc().head_counter().loc()
            &&& lease.parking_id() == old_lease.parking_id()
            &&& lease.physical().id() == consumer.arc().spsc_reader_id()
            &&& lease.parking_receipt().is_some() == old_lease.parking_receipt().is_some()
            &&& (lease.parking_receipt() matches Some(r) ==> r.mark().is_none() && Some(r.id()) == lease.parking_id())
            &&& view.contains(lease.required_view())
            &&& spsc_consumer_active(
                &*consumer.arc(), active.cursor, active.held, lease.physical(), view,
                active.held matches Some(hf) && hf.word_loan.is_some(),
            )
            &&& lease.physical()@.published == spsc_front_ticket(lease.physical())
        }),
    ensures
        consumer.same_handle_as(prior),
        consumer.requested_bounded_capacity() == prior.requested_bounded_capacity(),
        consumer.spsc_registry() == prior.spsc_registry(),
        consumer.spsc_attached_at(view),
        consumer.droppable(view),
        consumer.can_use(view),
        consumer.carries_enrolled_reader(),
        consumer.spsc_ticket() == consumer.carried_reader().unwrap().physical()@.published,
        consumer.spsc_held_peek() == consumer.carried_spsc_active().unwrap().held.is_some(),
{
    consumer.bind_arc();
    prior.bind_arc();
    prior.expose_spsc_attached(before);
    prior.bind_reader_enrollment();
    consumer.bind_same_handle(prior);
    let ghost rid = consumer.arc().spsc_reader_id();
    assert(consumer.arc().reader_enrolled(rid));
    assert forall |id: Loc| #[trigger] consumer.arc().reader_enrolled(id) implies
        (consumer.carried_reader() matches Some(l)
            && l.physical().id() == id
            && l.parking_id() == consumer.arc().reader_parking_id()) by {
        consumer.arc().reader_enrollment_unique(id, rid);
    };
    consumer.bind_reader_enrollment();
    consumer.can_use_at(view);
    consumer.spsc_releasable_is(view);
    consumer.expose_spsc_attached(view);
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` at an unpublished front even if a later item is ready.
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<Option<SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            old(self).spsc_held_peek() ==> result.is_some(),
            !final(self).spsc_held_peek(),
            result.is_some() == receipt@.is_some(),
            match result {
                Some(v) => {
                    &&& final(self).spsc_ticket() == old(self).spsc_ticket() + 1
                    &&& receipt@ matches Some(deq)
                        && deq.registry() == old(self).spsc_registry()
                        && deq.ticket() == old(self).spsc_ticket()
                        && deq.item() == v
                }
                None => final(self).spsc_ticket() == old(self).spsc_ticket(),
            },
        opens_invariants any
    )]
    pub fn poll(&mut self) -> Option<T> {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            self.expose_spsc_attached(view@);
            let ghost before = view@;
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let ghost rid = self.arc().spsc_reader_id();
            assert(self.arc().reader_enrolled(rid));
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked active_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), mut physical, receipt, mut active) =
                prepare_spsc_front(&*self.core, role_val, lease, active_opt, *view, c1, c2, c3, c4);
            let tracked raw_claim;
        }
        // SAFETY: this is the only live single-consumer handle, and `&mut self` excludes concurrent use.
        let result = unsafe {
            proof_with! { Tracked(&mut active), Tracked(&mut physical), Tracked(&mut *view) => Tracked(raw_claim) }
            self.core.sc_poll()
        };
        proof_decl! {
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, physical, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            *self.spsc_active.borrow_mut() = Some(active);
            self.bind_arc();
            self.bind_custody();
            restore_consumer_spsc(self, old(self), view@, before);
            let tracked wrapped = if raw_claim.is_some() {
                Some(SpscDequeue::wrap(raw_claim.tracked_unwrap()))
            } else {
                None
            };
        }
        proof_with! { |= Tracked(wrapped) }
        result
    }

    /// Borrows the first item if it has been published, leaving it queued.
    /// Returns `None` at an unpublished front even if a later item is ready.
    /// The borrow ends before the next poll or drain.
    #[inline]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked view and peek receipt share the borrow lifetime"
    )]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&'a mut ViewSeen>
            -> receipt: Tracked<Option<SpscPeek<'a, T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(self).spsc_ticket() == old(self).spsc_ticket(),
            old(self).spsc_held_peek() ==> result.is_some(),
            final(self).spsc_held_peek() == result.is_some(),
            result.is_some() == receipt@.is_some(),
            result matches Some(r) ==> {
                &&& receipt@ matches Some(pk)
                &&& pk.registry() == old(self).spsc_registry()
                &&& pk.ticket() == old(self).spsc_ticket()
                &&& *r == pk.item()
            },
        opens_invariants any
    )]
    pub fn peek<'a>(&'a mut self) -> Option<&'a T> {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            self.expose_spsc_attached(view@);
            let ghost before = view@;
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let ghost rid = self.arc().spsc_reader_id();
            assert(self.arc().reader_enrolled(rid));
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked active_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), mut physical, receipt, mut active) =
                prepare_spsc_front(&*self.core, role_val, lease, active_opt, *view, c1, c2, c3, c4);
        }
        // SAFETY: as for `poll`; the returned borrow keeps `&'a mut self` alive, so nothing can consume it.
        let selected = unsafe {
            proof_with! { Tracked(&mut active), Tracked(&mut physical), Tracked(&mut *view) }
            self.core.sc_peek_select()
        };
        proof! {
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, physical, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            *self.spsc_active.borrow_mut() = Some(active);
            self.bind_arc();
            self.bind_custody();
            restore_consumer_spsc(self, old(self), view@, before);
        }
        proof_decl! {
            let tracked mut out_receipt: Option<SpscPeek<'a, T, S>> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = selected {
            proof_decl! {
                let tracked (shared, registry) = (&*self.core).borrow_spsc_invariant();
                let tracked active_ref: &'a SpscActiveFront<T, S> =
                    self.spsc_active.borrow().tracked_borrow();
                let ghost cur_slots = spsc_active_slots(&*self.core, active_ref.cursor);
                let tracked share_ref: Option<&'a Frac<ChunkLease<T, S>>> =
                    if (&*self.core).configuration().bounded_mode() {
                        None
                    } else {
                        let tracked c = active_ref.cursor.tracked_borrow();
                        ThreadView::contains_trans(view@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    };
                let tracked held_ref = active_ref.held.tracked_borrow();
                let ghost phys_val = self.reader@.unwrap().physical();
                let tracked view_ref: &'a ViewSeen = &*view;
                out_receipt = Some(SpscPeek::wrap(&held_ref.front.claim));
            }
            // SAFETY: `chunk_ptr` is the live current head chunk matched by `share_ref` / `bounded_chunk`.
            let slot = unsafe {
                proof_with! { Tracked(share_ref), Tracked(view_ref) }
                self.core.borrow_spsc_slot(chunk_ptr, idx)
            };
            // SAFETY: `held_ref` and `view_ref` stay live for `'a`.
            let item = verus_exec_expr! { unsafe {
                slot.peek_spsc(
                    Tracked(held_ref), Tracked(view_ref),
                    Ghost(*shared), Ghost(registry.id()), Ghost(cur_slots), Ghost(phys_val),
                )
            } };
            Some(item)
        } else {
            None
        };
        proof_with! { |= Tracked(out_receipt) }
        result
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item.
    /// Publishes progress at chunk crossings and when each batch ends.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            count <= limit,
            final(self).spsc_ticket() == old(self).spsc_ticket() + count as int,
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] receipts@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
        opens_invariants any
    )]
    pub fn drain(&mut self, consume: impl FnMut(T), limit: u64) -> u64 {
        proof_decl! { let tracked out_receipts; }
        let count = {
            proof_with! { Tracked(view) => Tracked(out_receipts) }
            self.drain_while(consume, |_| false, limit)
        };
        proof_with! { |= Tracked(out_receipts) }
        count
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(self).spsc_ticket() == old(self).spsc_ticket() + count as int,
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] receipts@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
        opens_invariants any
    )]
    pub fn drain_all(&mut self, consume: impl FnMut(T)) -> u64 {
        proof_decl! { let tracked out_receipts; }
        let count = {
            proof_with! { Tracked(view) => Tracked(out_receipts) }
            self.drain(consume, u64::MAX)
        };
        proof_with! { |= Tracked(out_receipts) }
        count
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
            forall |x: &T| #[trigger] call_requires(stop, (x,)),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            count <= limit,
            final(self).spsc_ticket() == old(self).spsc_ticket() + count as int,
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] receipts@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
        opens_invariants any
    )]
    pub fn drain_while(
        &mut self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            self.expose_spsc_attached(view@);
            let ghost before = view@;
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let ghost rid = self.arc().spsc_reader_id();
            let ghost reg = self.arc().spsc_registry_id();
            assert(self.arc().reader_enrolled(rid));
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let ghost base_ticket = lease.physical()@.published;
            let tracked active_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), mut physical, receipt, mut active) =
                prepare_spsc_front(&*self.core, role_val, lease, active_opt, *view, c1, c2, c3, c4);
            let tracked raw_claims;
        }
        // SAFETY: as for `poll`.
        let count = unsafe {
            proof_with! { Tracked(&mut active), Tracked(&mut physical), Tracked(&mut *view) => Tracked(raw_claims) }
            self.core.sc_drain(&mut consume, &mut stop, limit)
        };
        proof_decl! {
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, physical, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            *self.spsc_active.borrow_mut() = Some(active);
            self.bind_arc();
            self.bind_custody();
            restore_consumer_spsc(self, old(self), view@, before);
            let tracked wrapped = super::role_types::single_consumer::wrap_dequeue_map(
                raw_claims, count as int, reg, base_ticket,
            );
        }
        proof_with! { |= Tracked(wrapped) }
        count
    }

    /// Removes items in FIFO order until a drain makes no progress.
    /// An unpublished front item can leave later items queued.
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the cleared dequeue receipts"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>
            -> cleared: (Ghost<int>, Tracked<Map<int, SpscDequeue<T, S>>>)
        requires
            old(self).spsc_attached_at(old(view)@),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            0 <= cleared.0@,
            final(self).spsc_ticket() == old(self).spsc_ticket() + cleared.0@,
            forall |i: int| #[trigger] cleared.1@.contains_key(i) <==> 0 <= i < cleared.0@,
            forall |i: int| 0 <= i < cleared.0@ ==> {
                let d = #[trigger] cleared.1@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
        opens_invariants any
    )]
    pub fn clear(&mut self) {
        proof_decl! {
            let ghost orig_view = view@;
            let ghost base_ticket = self.spsc_ticket();
            let ghost reg = self.spsc_registry();
            let ghost cap = self.requested_bounded_capacity();
            let ghost mut total_cleared: int = 0;
            let tracked mut all_receipts = Map::<int, SpscDequeue<T, S>>::tracked_empty();
            self.same_handle_refl();
        }
        verus_exec_expr! {
            loop
                invariant
                    self.same_handle_as(old(self)),
                    self.requested_bounded_capacity() == cap,
                    self.spsc_registry() == reg,
                    self.spsc_attached_at(view@),
                    view@.contains(orig_view),
                    0 <= total_cleared,
                    self.spsc_ticket() == base_ticket + total_cleared,
                    forall |i: int| #[trigger] all_receipts.contains_key(i) <==> 0 <= i < total_cleared,
                    forall |i: int| 0 <= i < total_cleared ==> {
                        let d = #[trigger] all_receipts[i];
                        &&& d.registry() == reg
                        &&& d.ticket() == base_ticket + i
                    },
            {
                let ghost iter_view = view@;
                let ghost prior_self = *self;
                let drained = Self::clear_pass(
                    self,
                    Tracked(&mut *view),
                    Tracked(&mut all_receipts),
                    Ghost(total_cleared),
                    Ghost(reg),
                    Ghost(base_ticket),
                );
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    self.same_handle_trans(&prior_self, old(self));
                    total_cleared = total_cleared + drained as int;
                }
                if drained == 0 {
                    break;
                }
            }
        }
        proof! {
            self.spsc_attached_later(view@, view@);
        }
        proof_with! { |= (Ghost(total_cleared), Tracked(all_receipts)) }
        ()
    }

    /// Moves up to `limit` elements in FIFO order into `sink` and returns how many moved.
    /// Stops at an unavailable front item or a sink refusal. A refused item stays at the front.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
            old(sink).sink_ready(old(view)@),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(sink).sink_ready(final(view)@),
            count <= limit,
            final(self).spsc_ticket() == old(self).spsc_ticket() + count as int,
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] receipts@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
            sink_transferred_from(
                *old(sink),
                *final(sink),
                Seq::new(count as nat, |i: int| receipts@[i].item()),
            ),
        opens_invariants any
    )]
    pub fn drain_to(&mut self, sink: &mut impl Sink<T>, limit: u64) -> u64 {
        proof_decl! { let tracked out_receipts; }
        let count = {
            proof_with! { Tracked(view) => Tracked(out_receipts) }
            self.drain_to_inspect(sink, |_| {}, limit)
        };
        proof_with! { |= Tracked(out_receipts) }
        count
    }

    /// Like [`drain_to`](Self::drain_to), calling `inspect` on each element just before it is pushed.
    /// An element the sink rejects has been inspected already and is inspected again on the next call.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscDequeue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
            old(sink).sink_ready(old(view)@),
            forall |x: &T| #[trigger] call_requires(inspect, (x,)),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(sink).sink_ready(final(view)@),
            count <= limit,
            final(self).spsc_ticket() == old(self).spsc_ticket() + count as int,
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] receipts@[i];
                &&& d.registry() == old(self).spsc_registry()
                &&& d.ticket() == old(self).spsc_ticket() + i
            },
            sink_transferred_from(
                *old(sink),
                *final(sink),
                Seq::new(count as nat, |i: int| receipts@[i].item()),
            ),
        opens_invariants any
    )]
    pub fn drain_to_inspect(
        &mut self,
        sink: &mut impl Sink<T>,
        mut inspect: impl FnMut(&T),
        limit: u64,
    ) -> u64 {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            self.expose_spsc_attached(view@);
            let ghost before = view@;
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let ghost rid = self.arc().spsc_reader_id();
            let ghost reg = self.arc().spsc_registry_id();
            assert(self.arc().reader_enrolled(rid));
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let ghost base_ticket = lease.physical()@.published;
            let tracked active_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), mut physical, receipt, mut active) =
                prepare_spsc_front(&*self.core, role_val, lease, active_opt, *view, c1, c2, c3, c4);
            let tracked raw_claims;
            let ghost trace;
        }
        // SAFETY: as for `poll`.
        let count = unsafe {
            proof_with! { Tracked(&mut active), Tracked(&mut physical), Tracked(&mut *view) => (Tracked(raw_claims), Ghost(trace)) }
            self.core.sc_transfer(sink, &mut inspect, limit)
        };
        proof_decl! {
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, physical, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            *self.spsc_active.borrow_mut() = Some(active);
            self.bind_arc();
            self.bind_custody();
            restore_consumer_spsc(self, old(self), view@, before);
            let ghost raw_items = Seq::new(count as nat, |i: int| S::item(raw_claims[i].record().payload));
            let tracked wrapped = super::role_types::single_consumer::wrap_dequeue_map(
                raw_claims, count as int, reg, base_ticket,
            );
            let ghost wrapped_items = Seq::new(count as nat, |i: int| wrapped[i].item());
            assert(wrapped_items =~= raw_items);
            assert(sink_transferred(*old(sink), *sink, wrapped_items, trace));
        }
        proof_with! { |= Tracked(wrapped) }
        count
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ClearStep<T, S> for Consumer<T, Single, S> {
    #[inline(always)]
    fn clear_pass(
        consumer: &mut Consumer<T, Single, S>,
        _view: Tracked<&mut ViewSeen>,
        _all_receipts: Tracked<&mut Map<int, SpscDequeue<T, S>>>,
        _total_cleared: Ghost<int>,
        _reg: Ghost<vstd::tokens::InstanceId>,
        _base_ticket: Ghost<int>,
    ) -> u64 {
        proof_decl! {
            let tracked view = _view.get();
            let tracked all_receipts = _all_receipts.get();
            let tracked pass_receipts;
        }
        let drained = {
            proof_with! { Tracked(&mut *view) => Tracked(pass_receipts) }
            consumer.drain_all(|_| {})
        };
        proof! {
            super::role_types::single_consumer::append_dequeue_map(
                all_receipts, _total_cleared@, pass_receipts, drained as int, _reg@, _base_ticket@,
            );
        }
        drained
    }
}
