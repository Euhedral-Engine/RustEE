// verus: proven
//! Verified single-consumer handle operations (`poll`, `peek`, `drain`, `clear`, `drain_to`)
//! across SPSC (`SpscQueue`, `PointerSpscQueue`) and live multi-producer (`MpscQueue`,
//! `PointerMpscQueue`) protocols.

use super::role_types::single_consumer::SpscDequeue;
#[cfg(verus_keep_ghost)]
use super::role_types::{
    MpDequeue, MpHeadObservation, MpOfferReceipt, SpscConsumeTrace, SpscDrainTrace, SpscEmptyFront,
    SpscInspectTrace, SpscPeek, SpscRollback,
};
#[cfg(verus_keep_ghost)]
use super::sink::{
    SinkSpec, TransferBound, TransferTrace, sink_transferred, sink_transferred_from,
};
use super::{Consumer, Single, Sink, SlotStorage};
#[cfg(verus_keep_ghost)]
use super::{MpPublications, MpRead};
use crate::queues::ErasedEmptyFront;
#[cfg(verus_keep_ghost)]
use crate::queues::SingleClear;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::ParkingReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::live_window_types::ConsumerShare;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::{PhysicalReader, ReaderLease};
#[cfg(verus_keep_ghost)]
use crate::queues::core::Core;
use crate::queues::core::assembly::drain_guard::DrainGuard;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard::{self, Payment};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::mp_protocol::{MpActiveFront, mp_consumer_active};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::{
    SpscActiveFront, UnifiedActiveFront, spsc_consumer_active, unified_active_slots,
    unified_consumer_active, unified_consumer_active_later, unified_front_ready,
    unified_front_ticket, unified_held_item, unified_held_some,
};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    authenticate_pub_unique, clone_publication,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::ConsumerMode;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

use crate::queues::erased_queue_types::{ErasedMpDequeueMap, ErasedMpHeadObsOpt, ErasedMpMiss};

verus! {

broadcast use group_thread_view_axioms;

type ClearPass<T, S> = (
    u64,
    Tracked<Option<ErasedEmptyFront>>,
    Tracked<ErasedMpHeadObsOpt>,
    Tracked<ErasedMpMiss<T, S>>,
);

trait ClearStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "erased ghost witnesses vanish from native code"
    )]
    fn clear_pass(
        consumer: &mut Consumer<T, Single, S>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(known): Tracked<super::consumer_claims::Known<'_, T>>,
        Tracked(all_receipts): Tracked<&mut Map<int, SpscDequeue<T, S>>>,
        Tracked(all_mp_receipts): Tracked<&mut ErasedMpDequeueMap<T, S>>,
        Ghost(total_cleared): Ghost<int>,
        Ghost(is_spsc): Ghost<bool>,
        Ghost(reg): Ghost<vstd::tokens::InstanceId>,
        Ghost(base_pos): Ghost<int>,
    ) -> (res: ClearPass<T, S>)
        requires
            is_spsc ==> old(consumer).spsc_attached_at(old(view)@),
            !is_spsc ==> old(consumer).mp_attached_at(old(view)@),
            0 <= total_cleared,
            is_spsc ==> {
                &&& old(consumer).spsc_registry() == reg
                &&& old(consumer).spsc_ticket() == base_pos + total_cleared
                &&& (forall |i: int| #[trigger] old(all_receipts).contains_key(i) <==> 0 <= i < total_cleared)
                &&& (forall |i: int| 0 <= i < total_cleared ==> {
                    let d = #[trigger] old(all_receipts)[i];
                    &&& old(view)@.contains(d.published_view())
                    &&& d.registry() == reg
                    &&& d.ticket() == base_pos + i
                })
                &&& old(all_mp_receipts).dom().is_empty()
            },
            !is_spsc ==> {
                &&& old(consumer).mp_consumed() == base_pos + total_cleared
                &&& old(all_receipts).dom().is_empty()
                &&& (forall |i: int| #[trigger] old(all_mp_receipts).contains_key(i) <==> 0 <= i < total_cleared)
                &&& (forall |i: int| 0 <= i < total_cleared ==> {
                    let d = #[trigger] old(all_mp_receipts)[i];
                    &&& d.matches_consumer(old(consumer))
                    &&& old(view)@.contains(d.published_view())
                    &&& d.position() == base_pos + i
                })
            },
        ensures
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(view)@.contains(old(view)@),
            is_spsc ==> {
                &&& final(consumer).spsc_registry() == reg
                &&& final(consumer).spsc_attached_at(final(view)@)
                &&& final(consumer).spsc_ticket() == base_pos + total_cleared + res.0 as int
                &&& (res.0 == 0 ==> {
                    &&& !final(consumer).spsc_held_peek()
                    &&& !final(consumer).spsc_front_ready()
                    &&& res.1@ matches Some(e)
                        && e.registry() == reg
                        && e.ticket() == base_pos + total_cleared
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                })
                &&& (forall |i: int| #[trigger] final(all_receipts).contains_key(i) <==> 0 <= i < total_cleared + res.0 as int)
                &&& (forall |i: int| 0 <= i < total_cleared + res.0 as int ==> {
                    let d = #[trigger] final(all_receipts)[i];
                    &&& final(view)@.contains(d.published_view())
                    &&& d.registry() == reg
                    &&& d.ticket() == base_pos + i
                })
                &&& final(all_mp_receipts).dom().is_empty()
                &&& res.2@.is_none() && res.3@.is_none()
                &&& (old(consumer).spsc_front_ready() ==> res.0 > 0)
            },
            !is_spsc ==> {
                &&& final(consumer).mp_attached_at(final(view)@)
                &&& final(consumer).mp_cursor_active()
                &&& (old(consumer).mp_held_peek() ==> res.0 > 0)
                &&& (res.0 == 0 ==> {
                    &&& res.3@ matches Some(miss)
                        && miss.issued_for(old(consumer), old(view)@, final(view)@)
                        && miss.position() == Some(base_pos + total_cleared)
                        && miss.unavailable() && !miss.busy() && miss.item().is_none()
                    &&& (known matches Some(pubs) ==>
                        !pubs.visible(old(consumer), base_pos + total_cleared, old(view)@))
                })
                &&& final(consumer).mp_consumed() == base_pos + total_cleared + res.0 as int
                &&& !final(consumer).mp_held_peek()
                &&& final(consumer).mp_held_item().is_none()
                &&& res.1@.is_none()
                &&& final(all_receipts).dom().is_empty()
                &&& (forall |i: int| #[trigger] final(all_mp_receipts).contains_key(i) <==> 0 <= i < total_cleared + res.0 as int)
                &&& (forall |i: int| 0 <= i < total_cleared + res.0 as int ==> {
                    let d = #[trigger] final(all_mp_receipts)[i];
                    &&& d.matches_consumer(final(consumer))
                    &&& final(view)@.contains(d.published_view())
                    &&& d.position() == base_pos + i
                })
                &&& res.2@ matches Some(ho)
                    && ho.matches_consumer(final(consumer))
                    && ho.position() == 2 * (base_pos + total_cleared + res.0 as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * (base_pos + total_cleared))
            },
        opens_invariants any;
}

proof fn prepare_single_front<T, S: SlotStorage<T>>(
    tracked core: &Core<T, S>,
    role: RoleRight,
    tracked lease: ReaderLease,
    tracked spsc_opt: Option<SpscActiveFront<T, S>>,
    tracked mp_opt: Option<MpActiveFront<T, S>>,
    tracked view: ViewSeen,
    tracked c1: OpenInvariantCredit,
    tracked c2: OpenInvariantCredit,
    tracked c3: OpenInvariantCredit,
    tracked c4: OpenInvariantCredit,
) -> (tracked out: (Ghost<CellId>, PhysicalReader, Option<ParkingReceipt>, UnifiedActiveFront<T, S>))
    requires
        core.spsc_attached() || core.mp_attached(),
        role.matches(&core.role_fields().consumer_flag()),
        view@.contains(role.required_view()),
        view@.contains(lease.required_view()),
        lease.matches(core.role_fields().consumer_flag().id(), role.stamp()),
        lease.head() == core.head_counter().loc(),
        lease.parking_id() == role.parking_id(),
        lease.parking_id() == core.reader_parking_id(),
        core.spsc_attached() ==> {
            &&& mp_opt.is_none()
            &&& lease.physical().id() == core.spsc_reader_id()
            &&& (spsc_opt.is_none() ==> {
                &&& lease.ready_to_return()
                &&& match lease.parking_receipt() {
                    Some(r) => r.mark().is_some() ==> (
                        core.configuration().bounded_mode()
                        && Some(r.id()) == S::parking_id(core.bounded_state())
                        && r.matches_reader(lease.physical(), core.role_fields().consumer_flag().id())
                    ),
                    None => true,
                }
            })
            &&& (spsc_opt matches Some(active) ==> {
                &&& (lease.parking_receipt() matches Some(r) ==> {
                    &&& r.mark().is_none()
                    &&& Some(r.id()) == lease.parking_id()
                })
                &&& spsc_consumer_active(
                    core, active.cursor, active.held, lease.physical(), view@,
                    active.held matches Some(hf) && hf.word_loan.is_some(),
                )
                &&& lease.physical()@.published == spsc_front_ticket(lease.physical())
            })
        },
        core.mp_attached() ==> {
            &&& spsc_opt.is_none()
            &&& lease.physical().id() == core.mp_reader_id()
            &&& lease.parking_id().is_none()
            &&& lease.parking_receipt().is_none()
            &&& (mp_opt.is_none() ==> lease.ready_to_return())
            &&& (mp_opt matches Some(active) ==> {
                &&& lease.physical()@.loaned()
                &&& active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed
                &&& mp_consumer_active(
                    core.mp_live_shared().constant(),
                    core.head_chunk_id(),
                    active.cursor,
                    active.held,
                    view@,
                    active.held matches Some(h) && h.word_loan.is_some(),
                )
            })
        },
    ensures
        out.0@ == lease.head(),
        out.1.id() == lease.physical().id(),
        !out.1@.parked,
        out.2.is_some() == lease.parking_receipt().is_some(),
        out.2 matches Some(r) ==> r.mark().is_none() && Some(r.id()) == lease.parking_id(),
        unified_consumer_active(core, out.3, Some(out.1), view@, false),
        core.spsc_attached() ==> {
            &&& core.consumer_mode() is Spsc
            &&& out.1@.published == lease.physical()@.published
            &&& out.1@.published == spsc_front_ticket(out.1)
            &&& out.3.spsc matches Some(sa) && {
                &&& (spsc_opt.is_some() && spsc_opt.unwrap().held.is_some()
                    ==> sa.held.unwrap().front == spsc_opt.unwrap().held.unwrap().front)
                &&& sa.held.is_some() == match spsc_opt {
                    Some(active) => active.held.is_some(),
                    None => lease.physical()@.front_parked
                        || (lease.parking_receipt() matches Some(r) && r.mark().is_some()),
                }
                &&& (sa.held.is_some() || out.1@.republished) == match spsc_opt {
                    Some(active) => active.held.is_some() || lease.physical()@.republished,
                    None => lease.physical()@.front_parked
                        || (lease.parking_receipt() matches Some(r) && r.mark().is_some())
                        || lease.physical()@.republished,
                }
            }
        },
        core.mp_attached() ==> {
            &&& core.consumer_mode() is LiveMp
            &&& out.1@.loaned()
            &&& view@.contains(out.1@.seen)
            &&& out.2.is_none()
            &&& out.3.mp matches Some(ma) && {
                &&& ma.cursor.head_tok@.head_pos == 2 * ma.cursor.head_tok@.gen_consumed
                &&& ma.cursor.head_tok@.gen_consumed == match mp_opt {
                    Some(active) => active.cursor.head_tok@.gen_consumed,
                    None => lease.physical()@.published,
                }
                &&& (mp_opt.is_some() && mp_opt.unwrap().held.is_some()
                    ==> ma.held.unwrap().meta == mp_opt.unwrap().held.unwrap().meta)
                &&& ma.held.is_some() == match mp_opt {
                    Some(active) => active.held.is_some(),
                    None => lease.physical()@.front_parked,
                }
            }
        },
    opens_invariants any
{
    core.expose_consumer_mode();
    let ghost flag_id = core.role_fields().consumer_flag().id();
    let tracked (Ghost(head), mut physical, receipt) = lease.into_spsc(flag_id, role.stamp());
    if core.spsc_attached() {
        let tracked (sa, out_receipt) = if spsc_opt.is_some() {
            let tracked mut active = spsc_opt.tracked_unwrap();
            core.restore_active_word_loan(&mut active, &mut physical, view@, c1);
            (active, receipt)
        } else {
            core.unpark_spsc_consumer(&mut physical, receipt, view, c1, c2, c3, c4)
        };
        let tracked unified = UnifiedActiveFront { spsc: Some(sa), mp: None, bmp_held: None };
        (Ghost(head), physical, out_receipt, unified)
    } else {
        let tracked ma = if mp_opt.is_some() {
            let tracked mut active = mp_opt.tracked_unwrap();
            core.restore_mp_word_loan_on_core(&mut active, view@, c1);
            active
        } else {
            core.unpark_mp_active(&mut physical, view, c1)
        };
        let tracked unified = UnifiedActiveFront { spsc: None, mp: Some(ma), bmp_held: None };
        (Ghost(head), physical, receipt, unified)
    }
}

proof fn restore_consumer_single<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Single, S>,
    prior: &Consumer<T, Single, S>,
    view: ThreadView,
    before: ThreadView,
)
    requires
        consumer.arc() == prior.arc(),
        consumer.carried() == prior.carried(),
        view.contains(before),
        prior.spsc_attached_at(before) || prior.mp_attached_at(before),
        consumer.held_front().is_none(),
        consumer.carried_reader().is_some(),
        prior.carried_reader().is_some(),
        ({
            let lease = consumer.carried_reader().unwrap();
            let old_lease = prior.carried_reader().unwrap();
            &&& lease.flag() == consumer.arc().role_fields().consumer_flag().id()
            &&& lease.stamp() == consumer.carried().unwrap().stamp()
            &&& lease.matches(lease.flag(), lease.stamp())
            &&& lease.head() == consumer.arc().head_counter().loc()
            &&& lease.parking_id() == old_lease.parking_id()
            &&& lease.parking_receipt().is_some() == old_lease.parking_receipt().is_some()
            &&& (lease.parking_receipt() matches Some(r) ==> r.mark().is_none() && Some(r.id()) == lease.parking_id())
            &&& view.contains(lease.required_view())
        }),
        prior.spsc_attached_at(before) ==> {
            &&& consumer.carried_mp_active().is_none()
            &&& consumer.carried_spsc_active() matches Some(active) && {
                let lease = consumer.carried_reader().unwrap();
                &&& lease.physical().id() == consumer.arc().spsc_reader_id()
                &&& spsc_consumer_active(
                    &*consumer.arc(), active.cursor, active.held, lease.physical(), view,
                    active.held matches Some(hf) && hf.word_loan.is_some(),
                )
                &&& lease.physical()@.published == spsc_front_ticket(lease.physical())
            }
        },
        prior.mp_attached_at(before) ==> {
            &&& consumer.carried_spsc_active().is_none()
            &&& consumer.carried_mp_active() matches Some(active) && {
                let lease = consumer.carried_reader().unwrap();
                &&& lease.parking_id().is_none()
                &&& lease.parking_receipt().is_none()
                &&& lease.physical().id() == consumer.arc().mp_reader_id()
                &&& lease.physical()@.loaned()
                &&& active.cursor.head_tok@.head_pos == 2 * active.cursor.head_tok@.gen_consumed
                &&& mp_consumer_active(
                    consumer.arc().mp_live_shared().constant(),
                    consumer.arc().head_chunk_id(),
                    active.cursor,
                    active.held,
                    view,
                    active.held matches Some(h) && h.word_loan.is_some(),
                )
            }
        },
    ensures
        consumer.same_handle_as(prior),
        consumer.requested_bounded_capacity() == prior.requested_bounded_capacity(),
        consumer.droppable(view),
        consumer.can_use(view),
        consumer.carries_enrolled_reader(),
        prior.spsc_attached_at(before) ==> {
            &&& consumer.spsc_registry() == prior.spsc_registry()
            &&& consumer.spsc_attached_at(view)
            &&& consumer.spsc_ticket() == consumer.carried_reader().unwrap().physical()@.published
            &&& consumer.spsc_held_peek() == consumer.carried_spsc_active().unwrap().held.is_some()
            &&& consumer.spsc_front_ready() == (
                consumer.carried_spsc_active().unwrap().held.is_some()
                || consumer.carried_reader().unwrap().physical()@.republished
            )
            &&& consumer.spsc_held_item() == match consumer.carried_spsc_active().unwrap().held {
                Some(hf) => Some(S::item(hf.front.claim.record().payload)),
                None => None,
            }
        },
        prior.mp_attached_at(before) ==> {
            &&& consumer.mp_attached_at(view)
            &&& consumer.mp_cursor_active()
            &&& consumer.mp_consumed() == consumer.carried_mp_active().unwrap().cursor.head_tok@.gen_consumed
            &&& consumer.mp_held_peek() == consumer.carried_mp_active().unwrap().held.is_some()
            &&& consumer.mp_held_item() == match consumer.carried_mp_active().unwrap().held {
                Some(h) => Some(h.meta.item),
                None => None,
            }
        },
{
    consumer.bind_arc();
    consumer.expose_mp_cursor();
    prior.bind_arc();
    prior.bind_reader_enrollment();
    consumer.bind_same_handle(prior);
    if prior.spsc_attached_at(before) {
        prior.expose_spsc_attached(before);
        let ghost rid = consumer.arc().spsc_reader_id();
        consumer.arc().without_mc_excludes_mc_enrolled(rid);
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
    } else {
        prior.expose_mp_attached(before);
        let ghost rid = consumer.arc().mp_reader_id();
        consumer.arc().without_mc_excludes_mc_enrolled(rid);
        assert(consumer.arc().reader_enrolled(rid));
        assert forall |id: Loc| #[trigger] consumer.arc().reader_enrolled(id) implies
            (consumer.carried_reader() matches Some(l)
                && l.physical().id() == id
                && l.parking_id() == consumer.arc().reader_parking_id()) by {
            consumer.arc().reader_enrollment_unique(id, rid);
        };
        consumer.bind_reader_enrollment();
        consumer.can_use_at(view);
        consumer.mp_releasable_is(view);
        consumer.expose_mp_attached(view);
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` at an unpublished front even if a later item is ready.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (
                Tracked<Option<SpscDequeue<T, S>>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Option<MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            front matches Some(offer) ==> old(self).mp_attached_at(old(view)@)
                && offer.visible_to(old(self), old(view)@),
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
        ensures
            out.4@.is_some() == old(self).mp_attached_at(old(view)@),
            out.4@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.item() == result
                &&& !read.busy()
                &&& read.position() == Some(old(self).mp_consumed())
                &&& read.unavailable() == result.is_none()
            },
            front matches Some(offer) ==> offer.slot_position() == old(self).mp_consumed()
                ==> result.is_some() && result == offer.item(),
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& (old(self).spsc_held_peek() ==> result.is_some())
                &&& (old(self).spsc_front_ready() ==> result.is_some())
                &&& !final(self).spsc_held_peek()
                &&& !final(self).spsc_front_ready()
                &&& result.is_some() == out.0@.is_some()
                &&& result.is_none() == out.1@.is_some()
                &&& out.2@.is_none()
                &&& out.3@.is_none()
                &&& match result {
                    Some(v) => {
                        &&& final(self).spsc_ticket() == old(self).spsc_ticket() + 1
                        &&& out.0@ matches Some(deq)
                            && deq.registry() == old(self).spsc_registry()
                            && deq.ticket() == old(self).spsc_ticket()
                            && final(view)@.contains(deq.published_view())
                            && deq.item() == v
                    }
                    None => {
                        &&& final(self).spsc_ticket() == old(self).spsc_ticket()
                        &&& out.1@ matches Some(e)
                            && e.registry() == old(self).spsc_registry()
                            && e.ticket() == old(self).spsc_ticket()
                            && e.observed_from().contains(old(view)@)
                            && final(view)@.contains(e.observed_from())
                    }
                }
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& (old(self).mp_held_peek() ==> result.is_some())
                &&& !final(self).mp_held_peek()
                &&& final(self).mp_held_item().is_none()
                &&& out.0@.is_none()
                &&& out.1@.is_none()
                &&& result.is_some() == out.2@.is_some()
                &&& result.is_some() == out.3@.is_some()
                &&& match result {
                    Some(v) => {
                        &&& final(self).mp_consumed() == old(self).mp_consumed() + 1
                        &&& out.2@ matches Some(deq)
                            && deq.matches_consumer(final(self))
                            && deq.position() == old(self).mp_consumed()
                            && final(view)@.contains(deq.published_view())
                            && deq.item() == v
                        &&& out.3@ matches Some(ho)
                            && ho.matches_consumer(final(self))
                            && ho.position() == 2 * (old(self).mp_consumed() + 1)
                            && ho.seen_at() == final(view)@
                            && ho.release_before() == Some(old(view)@)
                            && ho.prior_position() == Some(2 * old(self).mp_consumed())
                    }
                    None => {
                        &&& final(self).mp_consumed() == old(self).mp_consumed()
                    }
                }
            },
        opens_invariants any
    )]
    pub fn poll(&mut self) -> Option<T> {
        proof_decl! {
            use_type_invariant(&*self);
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            let ghost before = view@;
            let ghost is_spsc = self.spsc_attached_at(before);
            self.expose_spsc_attached(before);
            self.expose_mp_attached(before);
            (&*self.core).expose_consumer_mode();
            if is_spsc {
                let ghost rid = self.arc().spsc_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            } else {
                let ghost rid = self.arc().mp_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            }
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked spsc_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked mp_opt = if self.mp_active@.is_some() {
                Some(self.mp_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), physical, receipt, mut active) = prepare_single_front(
                &*self.core, role_val, lease, spsc_opt, mp_opt, *view, c1, c2, c3, c4,
            );
            if let Some(offer) = front {
                offer.expose_visible(old(self), before);
                let tracked proto = self.core.borrow_mp_protocol();
                let tracked pr = clone_publication(
                    proto.shared.borrow(), create_open_invariant_credit(), offer.pub_receipt.tracked_borrow(),
                );
                active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                if offer.slot_position() == old(self).mp_consumed() {
                    assert(active.mp.unwrap().cursor.visible_front(old(self).arc().mp_live_shared().constant(), before));
                }
            }
            let tracked mut reader_opt = Some(physical);
            let ghost base_pos = unified_front_ticket(&*self.core, active, reader_opt);
            let tracked raw_claim;
            let tracked raw_empty;
            let tracked raw_mp_rcpt;
            let tracked raw_mp_head;
        }
        // SAFETY: this is the only live single-consumer handle, and `&mut self` excludes concurrent use.
        let result = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader_opt), Tracked(&mut *view)
                => (Tracked(raw_claim), Tracked(raw_empty), Tracked(raw_mp_rcpt), Tracked(raw_mp_head))
            }
            self.core.sc_poll()
        };
        proof_decl! {
            let tracked read = if !is_spsc {
                let tracked (vacant, published) = if result.is_some() {
                    let tracked proto = self.core.borrow_mp_protocol();
                    let tracked actual = raw_mp_rcpt.tracked_borrow();
                    if let Some(offer) = front {
                        if offer.slot_position() == old(self).mp_consumed() {
                            authenticate_pub_unique(
                                proto.shared.borrow(), create_open_invariant_credit(), actual,
                                offer.pub_receipt.tracked_borrow(),
                            );
                        }
                    }
                    let tracked observed = clone_publication(
                        proto.shared.borrow(), create_open_invariant_credit(), actual,
                    );
                    (None, Some(observed))
                } else {
                    ThreadView::contains_refl(view@);
                    (Some(active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take()), None)
                };
                Some(MpRead::single(old(self), before, view@, old(self).mp_consumed(), vacant, published))
            } else {
                None
            };
            let tracked out_phys = reader_opt.tracked_unwrap();
            if !is_spsc {
                ThreadView::contains_trans(view@, before, out_phys@.seen);
            }
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, out_phys, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            let tracked UnifiedActiveFront { spsc: sa_out, mp: ma_out, bmp_held: _ } = active;
            *self.spsc_active.borrow_mut() = sa_out;
            *self.mp_active.borrow_mut() = ma_out;
            self.bind_arc();
            self.bind_custody();
            restore_consumer_single(self, old(self), view@, before);
            let tracked wrapped = if raw_claim.is_some() {
                Some(SpscDequeue::wrap(raw_claim.tracked_unwrap()))
            } else {
                None
            };
            let tracked wrapped_empty = if raw_empty.is_some() {
                Some(SpscEmptyFront::wrap(raw_empty.tracked_unwrap()))
            } else {
                None
            };
            let tracked wrapped_mp_deq = if raw_mp_rcpt.is_some() {
                Some(MpDequeue::from_pub_receipt(self, raw_mp_rcpt.tracked_unwrap()))
            } else {
                None
            };
            let tracked wrapped_mp_head = if raw_mp_head.is_some() {
                let tracked (hr, hb) = raw_mp_head.tracked_unwrap();
                Some(MpHeadObservation::from_head_release(self, hr, Some(hb)))
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(wrapped), Tracked(wrapped_empty), Tracked(wrapped_mp_deq), Tracked(wrapped_mp_head), Tracked(read)) }
        result
    }

    /// Borrows the first item if it has been published, leaving it queued.
    /// Returns `None` at an unpublished front even if a later item is ready.
    /// The borrow ends before the next poll or drain.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked view and peek receipt share the borrow lifetime"
    )]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&'a mut ViewSeen>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (Tracked<Option<SpscPeek<'a, T, S>>>, Tracked<Option<SpscEmptyFront>>, Tracked<Option<MpRead<T, S>>>)
        requires
            front matches Some(offer) ==> old(self).mp_attached_at(old(view)@)
                && offer.visible_to(old(self), old(view)@),
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
        ensures
            out.2@.is_some() == old(self).mp_attached_at(old(view)@),
            out.2@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.item() == final(self).mp_held_item()
                &&& !read.busy()
                &&& read.position() == Some(old(self).mp_consumed())
                &&& read.unavailable() == result.is_none()
            },
            front matches Some(offer) ==> offer.slot_position() == old(self).mp_consumed()
                ==> result.is_some() && final(self).mp_held_item() == offer.item(),
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket()
                &&& (old(self).spsc_held_peek() ==> result.is_some())
                &&& (old(self).spsc_held_item() is Some
                    ==> result.is_some() && final(self).spsc_held_item() == old(self).spsc_held_item())
                &&& (old(self).spsc_front_ready() ==> result.is_some())
                &&& final(self).spsc_held_peek() == result.is_some()
                &&& final(self).spsc_front_ready() == result.is_some()
                &&& result.is_some() == out.0@.is_some()
                &&& result.is_none() == out.1@.is_some()
                &&& (result matches Some(r) ==> {
                    &&& out.0@ matches Some(pk)
                    &&& pk.registry() == old(self).spsc_registry()
                    &&& pk.ticket() == old(self).spsc_ticket()
                    &&& *r == pk.item()
                    &&& pk.observation().registry() == pk.registry()
                    &&& pk.observation().ticket() == pk.ticket()
                    &&& pk.observation().item() == *r
                    &&& final(view)@.contains(pk.observation().published_view())
                    &&& final(self).spsc_held_item() == Some(*r)
                })
                &&& (result.is_none() ==> {
                    &&& out.1@ matches Some(e)
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket()
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                })
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed()
                &&& (old(self).mp_held_peek() ==> result.is_some())
                &&& (old(self).mp_held_item() is Some
                    ==> final(self).mp_held_item() == old(self).mp_held_item())
                &&& final(self).mp_held_peek() == result.is_some()
                &&& out.0@.is_none()
                &&& out.1@.is_none()
                &&& (result matches Some(r) ==> final(self).mp_held_item() == Some(*r))
                &&& (result.is_none() ==> final(self).mp_held_item().is_none())
            },
        opens_invariants any
    )]
    pub fn peek<'a>(&'a mut self) -> Option<&'a T> {
        proof_decl! {
            use_type_invariant(&*self);
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            let ghost before = view@;
            let ghost is_spsc = self.spsc_attached_at(before);
            self.expose_spsc_attached(before);
            self.expose_mp_attached(before);
            (&*self.core).expose_consumer_mode();
            if is_spsc {
                let ghost rid = self.arc().spsc_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            } else {
                let ghost rid = self.arc().mp_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            }
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked spsc_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked mp_opt = if self.mp_active@.is_some() {
                Some(self.mp_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head_cell), physical, receipt, mut active) = prepare_single_front(
                &*self.core, role_val, lease, spsc_opt, mp_opt, *view, c1, c2, c3, c4,
            );
            if let Some(offer) = front {
                offer.expose_visible(old(self), before);
                let tracked proto = self.core.borrow_mp_protocol();
                let tracked pr = clone_publication(
                    proto.shared.borrow(), create_open_invariant_credit(), offer.pub_receipt.tracked_borrow(),
                );
                active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                if offer.slot_position() == old(self).mp_consumed() {
                    assert(active.mp.unwrap().cursor.visible_front(old(self).arc().mp_live_shared().constant(), before));
                }
            }
            let tracked mut reader_opt = Some(physical);
            let tracked raw_empty;
        }
        // SAFETY: as for `poll`; the returned borrow keeps `&'a mut self` alive, so nothing can consume it.
        let selected = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader_opt), Tracked(&mut *view)
                => Tracked(raw_empty)
            }
            self.core.sc_slot_select_peek()
        };
        proof_decl! {
            let tracked read = if !is_spsc {
                let tracked (vacant, published) = if selected.is_some() {
                    let tracked proto = self.core.borrow_mp_protocol();
                    let tracked actual = &active.mp.tracked_borrow().held.tracked_borrow().meta.receipt;
                    if let Some(offer) = front {
                        if offer.slot_position() == old(self).mp_consumed() {
                            authenticate_pub_unique(
                                proto.shared.borrow(), create_open_invariant_credit(), actual,
                                offer.pub_receipt.tracked_borrow(),
                            );
                        }
                    }
                    let tracked observed = clone_publication(
                        proto.shared.borrow(), create_open_invariant_credit(), actual,
                    );
                    (None, Some(observed))
                } else {
                    ThreadView::contains_refl(view@);
                    (Some(active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take()), None)
                };
                Some(MpRead::single(old(self), before, view@, old(self).mp_consumed(), vacant, published))
            } else {
                None
            };
            let tracked out_phys = reader_opt.tracked_unwrap();
            if !is_spsc {
                ThreadView::contains_trans(view@, before, out_phys@.seen);
            }
            let tracked next_lease = ReaderLease::from_spsc(
                head_cell, flag_id, role_val.stamp(), parking_id, out_phys, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            let tracked UnifiedActiveFront { spsc: sa_out, mp: ma_out, bmp_held: _ } = active;
            *self.spsc_active.borrow_mut() = sa_out;
            *self.mp_active.borrow_mut() = ma_out;
            self.bind_arc();
            self.bind_custody();
            restore_consumer_single(self, old(self), view@, before);
        }
        proof_decl! {
            let tracked mut out_receipt: Option<SpscPeek<'a, T, S>> = None;
            let tracked wrapped_empty = if raw_empty.is_some() {
                Some(SpscEmptyFront::wrap(raw_empty.tracked_unwrap()))
            } else {
                None
            };
        }
        let result = if let Some((chunk_ptr, idx)) = selected {
            proof_decl! {
                let ghost mode = (&*self.core).consumer_mode();
                let tracked view_ref: &'a ViewSeen = &*view;
                let tracked spsc_share_ref: Option<&'a Frac<ChunkLease<T, S>>> =
                    if is_spsc && !(&*self.core).configuration().bounded_mode() {
                        let tracked c = self.spsc_active.borrow().tracked_borrow().cursor.tracked_borrow();
                        ThreadView::contains_trans(view_ref@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&'a ConsumerShare<T, S>> =
                    if !is_spsc && !(&*self.core).configuration().bounded_mode() {
                        Some(self.mp_active.borrow().tracked_borrow().cursor.share.tracked_borrow())
                    } else {
                        None
                    };
            }
            // SAFETY: `chunk_ptr` is the live current head chunk matched by active custody.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(view_ref) }
                self.core.borrow_unified_slot(chunk_ptr, idx)
            };
            proof_decl! {
                let tracked (readable_ref, word_loan_ref): (
                    &'a S::FrontReadable,
                    Option<&'a AtomicPointsTo<S::MarkerWord>>,
                ) = if is_spsc {
                    let tracked (_, registry) = (&*self.core).borrow_spsc_invariant();
                    let tracked active_ref: &'a SpscActiveFront<T, S> =
                        self.spsc_active.borrow().tracked_borrow();
                    let tracked held_ref = active_ref.held.tracked_borrow();
                    let ghost cur_slots = crate::queues::core::assembly::spsc_active_slots(
                        &*self.core, active_ref.cursor,
                    );
                    let ghost phys_val = self.reader@.unwrap().physical();
                    S::spsc_parked_front_claim_facts(
                        cur_slots, registry.id(), phys_val@.claim.unwrap(), view_ref@, held_ref.front,
                    );
                    S::spsc_parked_front_facts(
                        cur_slots, registry.id(), phys_val@.claim.unwrap(), view_ref@, held_ref.front,
                    );
                    ThreadView::contains_trans(
                        view_ref@, held_ref.front.message.message, held_ref.front.claim.record().message.message,
                    );
                    out_receipt = Some(SpscPeek::wrap(&held_ref.front.claim, registry));
                    let tracked wl: Option<&'a AtomicPointsTo<S::MarkerWord>> = match &held_ref.word_loan {
                        Some(w) => if w.bounded.is_some() {
                            Some(w.bounded.tracked_borrow().borrow_point())
                        } else {
                            Some(w.growing.tracked_borrow())
                        },
                        None => None,
                    };
                    S::front_readable_matches_implies_valid(
                        slot, held_ref.front.readable, held_ref.front.point, held_ref.front.message,
                        S::item(held_ref.front.claim.record().payload),
                        match wl { Some(pt) => Some(*pt), None => None },
                        view_ref@,
                    );
                    (&held_ref.front.readable, wl)
                } else {
                    assert(mode is LiveMp);
                    let tracked active_ref: &'a MpActiveFront<T, S> =
                        self.mp_active.borrow().tracked_borrow();
                    let tracked h = active_ref.held.tracked_borrow();
                    h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                    h.meta.point.covers_later(h.meta.msg.stamp, h.meta.seen, view_ref@);
                    ThreadView::contains_trans(view_ref@, h.meta.seen, h.meta.msg.message);
                    let tracked wl: Option<&'a AtomicPointsTo<S::MarkerWord>> = match &h.word_loan {
                        Some(pt) => Some(pt),
                        None => None,
                    };
                    S::front_readable_matches_implies_valid(
                        slot, h.readable, h.meta.point, h.meta.msg, h.meta.item,
                        match wl { Some(pt) => Some(*pt), None => None },
                        view_ref@,
                    );
                    (&h.readable, wl)
                };
            }
            // SAFETY: The consumer carries prior clears and acquired this
            // publication. The lease and word loan stay live for `'a`.
            let item = verus_exec_expr! { unsafe {
                slot.peek_front_readable(
                    Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                )
            } };
            Some(item)
        } else {
            None
        };
        proof_with! { |= (Tracked(out_receipt), Tracked(wrapped_empty), Tracked(read)) }
        result
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item.
    /// Publishes progress at chunk crossings and when each batch ends.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(prefix): Tracked<Option<&MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<SpscConsumeTrace<T, F>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
        ensures
            out.5@.is_some() == (old(self).mp_attached_at(old(view)@) && count < limit),
            out.5@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            count <= limit,
            out.1@.deliveries.len() == count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let c = #[trigger] out.1@.deliveries[i];
                &&& c.0 == if i == 0 { consume } else { out.1@.deliveries[i - 1].2 }
                &&& c.0 == consume
                &&& c.2 == consume
                &&& call_ensures(c.0, (c.1,), ())
            },
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& final(view)@.contains(d.published_view())
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.3@.dom().is_empty()
                &&& out.4@.is_none()
                &&& (out.2@.is_some() <==> count < limit)
                &&& (out.2@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& (limit == 0 ==> final(self).spsc_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).spsc_front_ready()) ==> count > 0)
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.2@.is_none()
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.3@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.4@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& (limit > 0 ==> !final(self).mp_held_peek() && final(self).mp_held_item().is_none())
                &&& (limit == 0 ==> final(self).mp_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).mp_held_peek()) ==> count > 0)
            },
        opens_invariants any
    )]
    pub fn drain<F: FnMut(T)>(&mut self, consume: F, limit: u64) -> u64 {
        proof_decl! {
            let tracked out_receipts;
            let ghost drain_trace;
            let tracked out_empty;
            let tracked out_mp_deqs;
            let tracked out_mp_head;
            let tracked miss;
        }
        let never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
        let count = {
            proof_with! {
                Tracked(view), Tracked(prefix) => (
                    Tracked(out_receipts),
                    Ghost(drain_trace),
                    Tracked(out_empty),
                    Tracked(out_mp_deqs),
                    Tracked(out_mp_head),
                    Tracked(miss),
                    _,
                )
            }
            self.drain_while(consume, never_stop, limit)
        };
        proof_decl! {
            if drain_trace.checked.len() == count as int + 1 {
                let c = drain_trace.checked[count as int];
                assert(c.2);
                let ghost v = choose |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2);
                assert(call_ensures(c.0, (v,), c.2));
                assert(false);
            }
            let ghost consume_trace = SpscConsumeTrace { deliveries: drain_trace.deliveries };
        }
        proof_with! {
            |= (Tracked(out_receipts), Ghost(consume_trace), Tracked(out_empty), Tracked(out_mp_deqs), Tracked(out_mp_head), Tracked(miss))
        }
        count
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(prefix): Tracked<Option<&MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<SpscConsumeTrace<T, F>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
        ensures
            out.5@.is_some() == (old(self).mp_attached_at(old(view)@) && count < u64::MAX),
            out.5@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            out.1@.deliveries.len() == count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let c = #[trigger] out.1@.deliveries[i];
                &&& c.0 == if i == 0 { consume } else { out.1@.deliveries[i - 1].2 }
                &&& c.0 == consume
                &&& c.2 == consume
                &&& call_ensures(c.0, (c.1,), ())
            },
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& final(view)@.contains(d.published_view())
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.3@.dom().is_empty()
                &&& out.4@.is_none()
                &&& (out.2@.is_some() <==> count < u64::MAX)
                &&& (out.2@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& (old(self).spsc_front_ready() ==> count > 0)
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.2@.is_none()
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.3@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.4@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& !final(self).mp_held_peek()
                &&& final(self).mp_held_item().is_none()
                &&& (old(self).mp_held_peek() ==> count > 0)
            },
        opens_invariants any
    )]
    pub fn drain_all<F: FnMut(T)>(&mut self, consume: F) -> u64 {
        proof_decl! {
            let tracked out_receipts;
            let ghost trace;
            let tracked out_empty;
            let tracked out_mp_deqs;
            let tracked out_mp_head;
            let tracked miss;
        }
        let count = {
            proof_with! {
                Tracked(view), Tracked(prefix) => (
                    Tracked(out_receipts),
                    Ghost(trace),
                    Tracked(out_empty),
                    Tracked(out_mp_deqs),
                    Tracked(out_mp_head),
                    Tracked(miss),
                )
            }
            self.drain(consume, u64::MAX)
        };
        proof_with! {
            |= (Tracked(out_receipts), Ghost(trace), Tracked(out_empty), Tracked(out_mp_deqs), Tracked(out_mp_head), Tracked(miss))
        }
        count
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(prefix): Tracked<Option<&MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<SpscDrainTrace<T, F, G>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(stop, (x,))),
        ensures
            out.6@.is_some() == (old(self).mp_attached_at(old(view)@) && out.1@.checked.len() > count as int),
            out.6@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.item() == Some(out.1@.checked[count as int].1)
                &&& !read.busy() && !read.unavailable()
            },
            out.5@.is_some() == (old(self).mp_attached_at(old(view)@) && count < limit && out.1@.checked.len() == count as int),
            out.5@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            count <= limit,
            out.1@.deliveries.len() == count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] out.1@.deliveries[i];
                &&& d.0 == if i == 0 { consume } else { out.1@.deliveries[i - 1].2 }
                &&& d.0 == consume
                &&& d.2 == consume
                &&& call_ensures(d.0, (d.1,), ())
            },
            count as int <= out.1@.checked.len() <= count as int + 1,
            limit == 0 ==> out.1@.checked.len() == 0,
            count == limit ==> out.1@.checked.len() == count as int,
            out.1@.checked_prefix(stop, count),
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& final(view)@.contains(d.published_view())
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.3@.dom().is_empty()
                &&& out.4@.is_none()
                &&& (out.1@.checked.len() == count as int + 1 ==> {
                    &&& count < limit
                    &&& out.1@.checked[count as int].2
                    &&& final(self).spsc_held_peek()
                    &&& final(self).spsc_front_ready()
                    &&& final(self).spsc_held_item() == Some(out.1@.checked[count as int].1)
                })
                &&& (out.2@.is_some() <==> (count < limit && out.1@.checked.len() == count as int))
                &&& (out.2@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& (limit == 0 ==> final(self).spsc_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).spsc_front_ready())
                    ==> (count > 0 || out.1@.checked.len() == 1))
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.2@.is_none()
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.3@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.4@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& (out.1@.checked.len() == count as int + 1 ==> {
                    &&& count < limit
                    &&& out.1@.checked[count as int].2
                    &&& final(self).mp_held_peek()
                    &&& final(self).mp_held_item() == Some(out.1@.checked[count as int].1)
                })
                &&& ((limit > 0 && out.1@.checked.len() == count as int) ==> {
                    &&& !final(self).mp_held_peek()
                    &&& final(self).mp_held_item().is_none()
                })
                &&& (limit == 0 ==> final(self).mp_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).mp_held_peek())
                    ==> (count > 0 || out.1@.checked.len() == 1))
            },
        opens_invariants any
    )]
    pub fn drain_while<F: FnMut(T), G: FnMut(&T) -> bool>(
        &mut self,
        mut consume: F,
        mut stop: G,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            let tracked out_receipts;
            let ghost drain_trace;
            let tracked out_empty;
            let tracked out_mp_deqs;
            let tracked out_mp_head;
            let tracked miss;
            let tracked stopped;
        }
        let count = {
            proof_with! {
                Tracked(view), Tracked(prefix), Tracked(&mut Payment { value: None }) => (
                    Tracked(out_receipts),
                    Ghost(drain_trace),
                    Tracked(out_empty),
                    Tracked(out_mp_deqs),
                    Tracked(out_mp_head),
                    Tracked(miss),
                    Tracked(stopped),
                )
            }
            self.drain_while_mut(&(), &mut consume, &mut stop, limit)
        };
        proof_with! {
            |= (Tracked(out_receipts), Ghost(drain_trace), Tracked(out_empty), Tracked(out_mp_deqs), Tracked(out_mp_head), Tracked(miss), Tracked(stopped))
        }
        count
    }

    /// Borrowed-callback implementation shared by [`Self::drain_while`] and partitioned drains.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(prefix): Tracked<Option<&MpPublications<T>>>,
            Tracked(payment): Tracked<&mut Payment>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<SpscDrainTrace<T, F, G>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            drain_guard::ready(guard, *old(payment), &*old(self).arc(), old(self).mp_consumed()),
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*old(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(stop), (x,))),
        ensures
            drain_guard::ready(guard, *final(payment), &*final(self).arc(), final(self).mp_consumed()),
            drain_guard::added(*old(payment), *final(payment), count as int),
            out.6@.is_some() == (old(self).mp_attached_at(old(view)@) && out.1@.checked.len() > count as int),
            out.6@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.item() == Some(out.1@.checked[count as int].1)
                &&& !read.busy() && !read.unavailable()
            },
            out.5@.is_some() == (old(self).mp_attached_at(old(view)@) && count < limit && out.1@.checked.len() == count as int),
            out.5@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            count <= limit,
            out.1@.deliveries.len() == count as int,
            forall |i: int| 0 <= i < count as int ==> {
                let d = #[trigger] out.1@.deliveries[i];
                &&& d.0 == if i == 0 { *old(consume) } else { out.1@.deliveries[i - 1].2 }
                &&& d.0 == *old(consume)
                &&& d.2 == *old(consume)
                &&& call_ensures(d.0, (d.1,), ())
            },
            count as int <= out.1@.checked.len() <= count as int + 1,
            limit == 0 ==> out.1@.checked.len() == 0,
            count == limit ==> out.1@.checked.len() == count as int,
            out.1@.checked_prefix(*old(stop), count),
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& final(view)@.contains(d.published_view())
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.3@.dom().is_empty()
                &&& out.4@.is_none()
                &&& (out.1@.checked.len() == count as int + 1 ==> {
                    &&& count < limit
                    &&& out.1@.checked[count as int].2
                    &&& final(self).spsc_held_peek()
                    &&& final(self).spsc_front_ready()
                    &&& final(self).spsc_held_item() == Some(out.1@.checked[count as int].1)
                })
                &&& (out.2@.is_some() <==> (count < limit && out.1@.checked.len() == count as int))
                &&& (out.2@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& (limit == 0 ==> final(self).spsc_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).spsc_front_ready())
                    ==> (count > 0 || out.1@.checked.len() == 1))
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.2@.is_none()
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.3@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                    &&& out.1@.deliveries[i].1 == d.item()
                })
                &&& out.4@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& (out.1@.checked.len() == count as int + 1 ==> {
                    &&& count < limit
                    &&& out.1@.checked[count as int].2
                    &&& final(self).mp_held_peek()
                    &&& final(self).mp_held_item() == Some(out.1@.checked[count as int].1)
                })
                &&& ((limit > 0 && out.1@.checked.len() == count as int) ==> {
                    &&& !final(self).mp_held_peek()
                    &&& final(self).mp_held_item().is_none()
                })
                &&& (limit == 0 ==> final(self).mp_front_preserved(old(self)))
                &&& ((limit > 0 && old(self).mp_held_peek())
                    ==> (count > 0 || out.1@.checked.len() == 1))
            },
        opens_invariants any
    )]
    pub(in crate::queues) fn drain_while_mut<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        &mut self,
        guard: &D,
        consume: &mut F,
        stop: &mut G,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            use_type_invariant(&*self);
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            let ghost before = view@;
            let ghost is_spsc = self.spsc_attached_at(before);
            self.expose_spsc_attached(before);
            self.expose_mp_attached(before);
            (&*self.core).expose_consumer_mode();
            let ghost reg = if is_spsc { self.arc().spsc_registry_id() } else { arbitrary() };
            if is_spsc {
                let ghost rid = self.arc().spsc_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            } else {
                let ghost rid = self.arc().mp_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            }
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked spsc_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked mp_opt = if self.mp_active@.is_some() {
                Some(self.mp_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), physical, receipt, mut active) = prepare_single_front(
                &*self.core, role_val, lease, spsc_opt, mp_opt, *view, c1, c2, c3, c4,
            );
            let tracked mut reader_opt = Some(physical);
            let ghost base_pos = unified_front_ticket(&*self.core, active, reader_opt);
            if limit == 0 {
                let ghost core = &*self.core;
                if is_spsc {
                    assert(unified_front_ready(core, active, reader_opt) == old(self).spsc_front_ready());
                    assert(unified_held_some(core, active) == old(self).spsc_held_peek());
                    assert(old(self).spsc_held_item().is_some() ==>
                        old(self).spsc_held_item() == Some(unified_held_item(core, active)));
                } else {
                    assert(unified_held_some(core, active) == old(self).mp_held_peek());
                    assert(old(self).mp_held_item().is_some() ==>
                        old(self).mp_held_item() == Some(unified_held_item(core, active)));
                }
            }
            let tracked raw_claims;
            let ghost drain_trace;
            let tracked raw_empty;
            let tracked raw_mp_rcpts;
            let tracked raw_mp_head;
            let tracked entries = if prefix.is_some() {
                Some(&prefix.tracked_borrow().entries)
            } else { None };
        }
        // SAFETY: as for `poll`.
        let count = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader_opt), Tracked(&mut *view), Tracked(entries), Tracked(&mut *payment)
                => (
                    Tracked(raw_claims),
                    Ghost(drain_trace),
                    Tracked(raw_empty),
                    Tracked(raw_mp_rcpts),
                    Tracked(raw_mp_head),
                )
            }
            self.core.sc_drain(guard, consume, stop, limit)
        };
        proof_decl! {
            let tracked stopped = if !is_spsc && drain_trace.checked.len() > count as int {
                let pos = base_pos + count as int;
                let tracked held = active.mp.tracked_borrow().held.tracked_borrow();
                let tracked proto = self.core.borrow_mp_protocol();
                let tracked receipt = clone_publication(
                    proto.shared.borrow(), create_open_invariant_credit(), &held.meta.receipt,
                );
                Some(MpRead::single(old(self), before, view@, pos, None, Some(receipt)))
            } else { None };
            let tracked miss = if !is_spsc && count < limit && drain_trace.checked.len() == count as int {
                let pos = base_pos + count as int;
                if prefix.is_some() {
                    let tracked pubs = prefix.tracked_borrow();
                    pubs.expose_visibility(old(self), pos, before);
                    assert(!pubs.visible(old(self), pos, before));
                }
                let tracked read = active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take();
                Some(MpRead::single(old(self), before, view@, pos, Some(read), None))
            } else { None };
            let tracked out_phys = reader_opt.tracked_unwrap();
            if !is_spsc {
                ThreadView::contains_trans(view@, before, out_phys@.seen);
            }
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, out_phys, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            let tracked UnifiedActiveFront { spsc: sa_out, mp: ma_out, bmp_held: _ } = active;
            *self.spsc_active.borrow_mut() = sa_out;
            *self.mp_active.borrow_mut() = ma_out;
            self.bind_arc();
            self.bind_custody();
            restore_consumer_single(self, old(self), view@, before);
            if limit == 0 {
                if is_spsc {
                    assert(self.spsc_front_preserved(old(self)));
                } else {
                    assert(self.mp_front_preserved(old(self)));
                }
            }
            let tracked wrapped = if is_spsc {
                super::role_types::single_consumer::wrap_dequeue_map(
                    raw_claims, count as int, reg, base_pos,
                )
            } else {
                Map::tracked_empty()
            };
            let tracked wrapped_empty = if raw_empty.is_some() {
                Some(SpscEmptyFront::wrap(raw_empty.tracked_unwrap()))
            } else {
                None
            };
            let tracked wrapped_mp_deqs = if !is_spsc {
                super::role_types::wrap_mp_dequeue_map(
                    self, raw_mp_rcpts, count as int, base_pos,
                )
            } else {
                Map::tracked_empty()
            };
            let tracked wrapped_mp_head = if raw_mp_head.is_some() {
                let tracked (hr, hb) = raw_mp_head.tracked_unwrap();
                Some(MpHeadObservation::from_head_release(self, hr, Some(hb)))
            } else {
                None
            };
        }
        proof_with! {
            |= (Tracked(wrapped), Ghost(drain_trace), Tracked(wrapped_empty), Tracked(wrapped_mp_deqs), Tracked(wrapped_mp_head), Tracked(miss), Tracked(stopped))
        }
        count
    }

    /// Removes items in FIFO order until a drain makes no progress.
    /// An unpublished front item can leave later items queued.
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the cleared dequeue receipts and empty witness"
    )]
    #[verus_verify(spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(known): Tracked<Option<&MpPublications<T>>>
            -> cleared: Tracked<SingleClear<T, S>>
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            cleared@.before == old(view)@, cleared@.after == final(view)@,
            cleared@.observed(old(self), final(self), known),
        opens_invariants any
    )]
    pub fn clear(&mut self) {
        proof_decl! {
            self.bind_arc();
            let ghost orig_view = view@;
            let ghost is_spsc = self.spsc_attached_at(orig_view);
            self.expose_spsc_attached(orig_view);
            self.expose_mp_attached(orig_view);
            (&*self.core).expose_consumer_mode();
            let ghost base_pos = if is_spsc { self.spsc_ticket() } else { self.mp_consumed() };
            let ghost reg = if is_spsc { self.spsc_registry() } else { arbitrary() };
            let ghost cap = self.requested_bounded_capacity();
            let ghost mut total_cleared: int = 0;
            let tracked mut all_receipts = Map::<int, SpscDequeue<T, S>>::tracked_empty();
            let tracked mut all_mp_receipts = Map::<int, MpDequeue<T, S>>::tracked_empty();
            let tracked mut final_empty: Option<SpscEmptyFront> = None;
            let tracked mut combined_mp_head: Option<MpHeadObservation> = None;
            let tracked mut final_vacancy: Option<MpRead<T, S>> = None;
            let ghost mut finished = false;
            self.same_handle_refl();
        }
        verus_exec_expr! {
            loop
                invariant_except_break
                    !finished,
                    final_empty.is_none(),
                    final_vacancy.is_none(),
                    total_cleared == 0 ==> *self == *old(self),
                invariant
                    self.same_handle_as(old(self)),
                    self.requested_bounded_capacity() == cap,
                    view@.contains(orig_view),
                    0 <= total_cleared,
                    is_spsc ==> {
                        &&& self.spsc_registry() == reg
                        &&& self.spsc_attached_at(view@)
                        &&& self.spsc_ticket() == base_pos + total_cleared
                        &&& (forall |i: int| #[trigger] all_receipts.contains_key(i) <==> 0 <= i < total_cleared)
                        &&& (forall |i: int| 0 <= i < total_cleared ==> {
                            let d = #[trigger] all_receipts[i];
                            &&& view@.contains(d.published_view())
                            &&& d.registry() == reg
                            &&& d.ticket() == base_pos + i
                        })
                        &&& all_mp_receipts.dom().is_empty()
                        &&& combined_mp_head.is_none()
                        &&& final_vacancy.is_none()
                        &&& (finished ==> final_empty.is_some())
                        &&& (finished && old(self).spsc_front_ready() ==> total_cleared > 0)
                        &&& (final_empty matches Some(e) ==> {
                            &&& !self.spsc_held_peek()
                            &&& !self.spsc_front_ready()
                            &&& e.registry() == reg
                            &&& e.ticket() == base_pos + total_cleared
                            &&& e.observed_from().contains(orig_view)
                            &&& view@.contains(e.observed_from())
                        })
                    },
                    !is_spsc ==> {
                        &&& self.mp_attached_at(view@)
                        &&& self.mp_consumed() == base_pos + total_cleared
                        &&& (finished ==> self.mp_cursor_active())
                        &&& (finished && old(self).mp_held_peek() ==> total_cleared > 0)
                        &&& (finished ==> {
                            &&& final_vacancy matches Some(miss)
                                && miss.issued_for(old(self), orig_view, view@)
                                && miss.position() == Some(self.mp_consumed())
                                && miss.unavailable() && !miss.busy() && miss.item().is_none()
                            &&& (known matches Some(pubs) ==> !pubs.visible(old(self), self.mp_consumed(), orig_view))
                        })
                        &&& all_receipts.dom().is_empty()
                        &&& final_empty.is_none()
                        &&& (forall |i: int| #[trigger] all_mp_receipts.contains_key(i) <==> 0 <= i < total_cleared)
                        &&& (forall |i: int| 0 <= i < total_cleared ==> {
                            let d = #[trigger] all_mp_receipts[i];
                            &&& d.matches_consumer(self)
                            &&& view@.contains(d.published_view())
                            &&& d.position() == base_pos + i
                        })
                        &&& (combined_mp_head.is_none() ==> (view@ == orig_view && total_cleared == 0))
                        &&& (finished ==> combined_mp_head.is_some() && !self.mp_held_peek() && self.mp_held_item().is_none())
                        &&& (combined_mp_head matches Some(ho) ==> {
                            &&& ho.matches_consumer(self)
                            &&& ho.position() == 2 * (base_pos + total_cleared)
                            &&& ho.seen_at() == view@
                            &&& ho.release_before() == Some(orig_view)
                            &&& ho.prior_position() == Some(2 * base_pos)
                        })
                    },
                ensures
                    finished,
            {
                let ghost iter_view = view@;
                let ghost prior_self = *self;
                let (drained, _pass_empty, _pass_mp_head, _pass_vacancy) = Self::clear_pass(
                    self,
                    Tracked(&mut *view),
                    Tracked(known),
                    Tracked(&mut all_receipts),
                    Tracked(&mut all_mp_receipts),
                    Ghost(total_cleared),
                    Ghost(is_spsc),
                    Ghost(reg),
                    Ghost(base_pos),
                );
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    self.same_handle_trans(&prior_self, old(self));
                    total_cleared = total_cleared + drained as int;
                    if !is_spsc {
                        let tracked pass_ho = _pass_mp_head.get().tracked_unwrap();
                        if combined_mp_head.is_some() {
                            let tracked prev_ho = combined_mp_head.tracked_take();
                            prev_ho.same_handle_matches(&prior_self, self);
                            combined_mp_head = Some(
                                MpHeadObservation::combine_passes(self, prev_ho, pass_ho),
                            );
                        } else {
                            combined_mp_head = Some(pass_ho);
                        }
                    }
                }
                if drained == 0 {
                    proof {
                        if is_spsc {
                            let tracked e = _pass_empty.get().tracked_unwrap();
                            ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                            final_empty = Some(e);
                        } else {
                            let tracked miss = _pass_vacancy.get().tracked_unwrap();
                            miss.vacancy_during(&prior_self, orig_view, iter_view, view@);
                            prior_self.same_handle_sym(old(self));
                            miss.same_consumer(&prior_self, old(self), orig_view, view@);
                            if known.is_some() {
                                let tracked pubs = known.tracked_borrow();
                                let pos = self.mp_consumed();
                                prior_self.bind_same_handle(old(self));
                                pubs.carry_visibility(&prior_self, pos, orig_view, iter_view);
                                pubs.expose_visibility(&prior_self, pos, orig_view);
                                pubs.expose_visibility(old(self), pos, orig_view);
                                assert(!pubs.visible(old(self), pos, orig_view));
                            }
                            final_vacancy = Some(miss);
                        }
                        finished = true;
                    }
                    break;
                }
            }
        }
        proof! {
            if is_spsc {
                self.spsc_attached_later(view@, view@);
            } else {
                self.mp_attached_later(view@, view@);
            }
        }
        proof_decl! {
            let tracked result = SingleClear {
                before: orig_view, after: view@, count: total_cleared,
                single: all_receipts, empty: final_empty, multi: all_mp_receipts,
                head: combined_mp_head, vacant: final_vacancy,
            };
        }
        proof_with! { |= Tracked(result) }
        ()
    }

    /// Moves up to `limit` elements in FIFO order into `sink` and returns how many moved.
    /// Stops at an unavailable front item or a sink refusal. A refused item stays at the front.
    #[inline]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(bound): Tracked<Option<&TransferBound<T, S>>>,
            Tracked(prefix): Tracked<Option<&MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<TransferTrace<T, K>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<SpscRollback<T, S>>>,
            )
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            old(sink).sink_ready(old(view)@),
            bound matches Some(b) ==> b.matches_source(old(self)),
            super::sink::sink_has_budget(old(sink), TransferBound::steps(bound, limit)),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(sink).sink_ready(final(view)@),
            out.1@.refused.is_some() ==> count < TransferBound::steps(bound, limit),
            out.7@.is_some() == (old(self).spsc_attached_at(old(view)@) && out.1@.refused.is_some()),
            out.7@ matches Some(r) ==> {
                &&& r.registry() == old(self).spsc_registry()
                &&& r.ticket() == old(self).spsc_ticket() + count as int
                &&& out.1@.refused matches Some((item, push, _))
                    && r.item() == item && push.contains(r.published_view())
            },
            old(self).spsc_attached_at(old(view)@) && bound.is_some() ==> (
                out.1@.refused matches Some((item, _, _)) ==> (
                    bound.unwrap().recorded_item(count as int) matches Some(recorded)
                    ==> item == recorded)
            ),
            forall |i: int| 0 <= i < count as int ==> (#[trigger] out.1@.step_views[i]).0.contains(old(view)@),
            out.1@.refused matches Some((_, push, _)) ==> push.contains(old(view)@),
            out.6@.is_some() == (old(self).mp_attached_at(old(view)@) && count < limit && out.1@.refused.is_none()),
            out.6@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            out.5@.is_some() == (old(self).mp_attached_at(old(view)@) && out.1@.refused.is_some()),
            out.5@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.item() == Some(out.1@.refused.unwrap().0)
                &&& !read.busy() && !read.unavailable()
                &&& read.published_view() matches Some(release)
                &&& out.1@.refused.unwrap().1.contains(release)
            },
            count <= TransferBound::steps(bound, limit),
            super::sink::sink_has_budget(final(sink), (TransferBound::steps(bound, limit) - count) as nat),
            count <= limit,
            forall |i: int| 0 <= i < count as int ==>
                final(view)@.contains((#[trigger] out.1@.step_views[i]).1),
            out.1@.refused matches Some((_, _, rv1)) ==> final(view)@.contains(rv1),
            out.1@.refused.is_some() ==> count < limit,
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.step_views[i].0.contains(d.published_view())
                })
                &&& out.3@.dom().is_empty()
                &&& out.4@.is_none()
                &&& sink_transferred(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.0@[i].item()),
                    out.1@,
                )
                &&& sink_transferred_from(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.0@[i].item()),
                )
                &&& (out.1@.refused.is_some() ==> final(self).spsc_front_ready())
                &&& (out.2@.is_some() <==> (count < limit && out.1@.refused.is_none()))
                &&& (out.2@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& ((limit > 0 && old(self).spsc_front_ready())
                    ==> (count > 0 || out.1@.refused.is_some()))
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.2@.is_none()
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.3@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& out.1@.step_views[i].0.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                })
                &&& out.4@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& sink_transferred(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.3@[i].item()),
                    out.1@,
                )
                &&& sink_transferred_from(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.3@[i].item()),
                )
                &&& ((limit > 0 && old(self).mp_held_peek())
                    ==> (count > 0 || out.1@.refused.is_some()))
            },
        opens_invariants any
    )]
    pub fn drain_to<K: Sink<T>>(&mut self, sink: &mut K, limit: u64) -> u64 {
        proof_decl! {
            let tracked out_receipts;
            let ghost out_trace;
            let ghost _ins_trace;
            let tracked out_empty;
            let tracked out_mp_deqs;
            let tracked out_mp_head;
            let tracked rollback;
            let tracked spsc_rollback;
            let tracked miss;
        }
        let count = {
            proof_with! {
                Tracked(view), Tracked(bound), Tracked(prefix) => (
                    Tracked(out_receipts),
                    Ghost(out_trace),
                    Ghost(_ins_trace),
                    Tracked(out_empty),
                    Tracked(out_mp_deqs),
                    Tracked(out_mp_head),
                    Tracked(rollback),
                    Tracked(miss),
                    Tracked(spsc_rollback),
                )
            }
            self.drain_to_inspect(sink, |_| {}, limit)
        };
        proof_with! {
            |= (Tracked(out_receipts), Ghost(out_trace), Tracked(out_empty), Tracked(out_mp_deqs), Tracked(out_mp_head), Tracked(rollback), Tracked(miss), Tracked(spsc_rollback))
        }
        count
    }

    /// Like [`drain_to`](Self::drain_to), calling `inspect` on each element just before it is pushed.
    /// An element the sink rejects has been inspected already and is inspected again on the next call.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(count =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(bound): Tracked<Option<&TransferBound<T, S>>>,
            Tracked(prefix): Tracked<Option<&MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Ghost<TransferTrace<T, K>>,
                Ghost<SpscInspectTrace<T, I>>,
                Tracked<Option<SpscEmptyFront>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<SpscRollback<T, S>>>,
            )
        requires
            old(self).spsc_attached_at(old(view)@) || old(self).mp_attached_at(old(view)@),
            old(sink).sink_ready(old(view)@),
            bound matches Some(b) ==> b.matches_source(old(self)),
            super::sink::sink_has_budget(old(sink), TransferBound::steps(bound, limit)),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(inspect, (x,))),
        ensures
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).carries_enrolled_reader(),
            final(view)@.contains(old(view)@),
            final(sink).sink_ready(final(view)@),
            out.1@.refused.is_some() ==> count < TransferBound::steps(bound, limit),
            out.8@.is_some() == (old(self).spsc_attached_at(old(view)@) && out.1@.refused.is_some()),
            out.8@ matches Some(r) ==> {
                &&& r.registry() == old(self).spsc_registry()
                &&& r.ticket() == old(self).spsc_ticket() + count as int
                &&& out.1@.refused matches Some((item, push, _))
                    && r.item() == item && push.contains(r.published_view())
            },
            old(self).spsc_attached_at(old(view)@) && bound.is_some() ==> (
                out.1@.refused matches Some((item, _, _)) ==> (
                    bound.unwrap().recorded_item(count as int) matches Some(recorded)
                    ==> item == recorded)
            ),
            forall |i: int| 0 <= i < count as int ==> (#[trigger] out.1@.step_views[i]).0.contains(old(view)@),
            out.1@.refused matches Some((_, push, _)) ==> push.contains(old(view)@),
            out.7@.is_some() == (old(self).mp_attached_at(old(view)@) && count < limit && out.1@.refused.is_none()),
            out.7@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& (prefix matches Some(pubs) ==>
                    !pubs.visible(old(self), old(self).mp_consumed() + count as int, old(view)@))
            },
            out.6@.is_some() == (old(self).mp_attached_at(old(view)@) && out.1@.refused.is_some()),
            out.6@ matches Some(read) ==> {
                &&& read.issued_for(old(self), old(view)@, final(view)@)
                &&& read.position() == Some(old(self).mp_consumed() + count as int)
                &&& read.item() == Some(out.1@.refused.unwrap().0)
                &&& !read.busy() && !read.unavailable()
                &&& read.published_view() matches Some(release)
                &&& out.1@.refused.unwrap().1.contains(release)
            },
            count <= TransferBound::steps(bound, limit),
            super::sink::sink_has_budget(final(sink), (TransferBound::steps(bound, limit) - count) as nat),
            count <= limit,
            forall |i: int| 0 <= i < count as int ==>
                final(view)@.contains((#[trigger] out.1@.step_views[i]).1),
            out.1@.refused matches Some((_, _, rv1)) ==> final(view)@.contains(rv1),
            out.1@.refused.is_some() ==> count < limit,
            out.2@.inspected.len() == count as int + (if out.1@.refused.is_some() { 1int } else { 0int }),
            forall |i: int| 0 <= i < out.2@.inspected.len() ==> {
                let ins = #[trigger] out.2@.inspected[i];
                &&& ins.0 == if i == 0 { inspect } else { out.2@.inspected[i - 1].2 }
                &&& ins.0 == inspect
                &&& ins.2 == inspect
                &&& call_ensures(ins.0, (&ins.1,), ())
                &&& (i < count as int ==> ins.1 == if old(self).spsc_attached_at(old(view)@) {
                    out.0@[i].item()
                } else {
                    out.4@[i].item()
                })
                &&& (i == count as int ==> (out.1@.refused matches Some((ri, _, _)) && ins.1 == ri))
            },
            old(self).spsc_attached_at(old(view)@) ==> {
                &&& final(self).spsc_registry() == old(self).spsc_registry()
                &&& final(self).spsc_attached_at(final(view)@)
                &&& final(self).spsc_ticket() == old(self).spsc_ticket() + count as int
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == old(self).spsc_registry()
                    &&& d.ticket() == old(self).spsc_ticket() + i
                    &&& out.1@.step_views[i].0.contains(d.published_view())
                    &&& out.2@.inspected[i].1 == d.item()
                })
                &&& out.4@.dom().is_empty()
                &&& out.5@.is_none()
                &&& sink_transferred(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.0@[i].item()),
                    out.1@,
                )
                &&& sink_transferred_from(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.0@[i].item()),
                )
                &&& (out.1@.refused.is_some() ==> final(self).spsc_front_ready())
                &&& (out.3@.is_some() <==> (count < limit && out.1@.refused.is_none()))
                &&& (out.3@ matches Some(e) ==> {
                    &&& e.registry() == old(self).spsc_registry()
                    &&& e.ticket() == old(self).spsc_ticket() + count as int
                    &&& e.observed_from().contains(old(view)@)
                    &&& final(view)@.contains(e.observed_from())
                    &&& !final(self).spsc_held_peek()
                    &&& !final(self).spsc_front_ready()
                })
                &&& ((limit > 0 && old(self).spsc_front_ready())
                    ==> (count > 0 || out.1@.refused.is_some()))
            },
            old(self).mp_attached_at(old(view)@) ==> {
                &&& final(self).mp_attached_at(final(view)@)
                &&& final(self).mp_cursor_active()
                &&& final(self).mp_consumed() == old(self).mp_consumed() + count as int
                &&& out.0@.dom().is_empty()
                &&& out.3@.is_none()
                &&& (forall |i: int| #[trigger] out.4@.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let d = #[trigger] out.4@[i];
                    &&& d.matches_consumer(final(self))
                    &&& final(view)@.contains(d.published_view())
                    &&& out.1@.step_views[i].0.contains(d.published_view())
                    &&& d.position() == old(self).mp_consumed() + i
                    &&& out.2@.inspected[i].1 == d.item()
                })
                &&& out.5@ matches Some(ho)
                    && ho.matches_consumer(final(self))
                    && ho.position() == 2 * (old(self).mp_consumed() + count as int)
                    && ho.seen_at() == final(view)@
                    && ho.release_before() == Some(old(view)@)
                    && ho.prior_position() == Some(2 * old(self).mp_consumed())
                &&& sink_transferred(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.4@[i].item()),
                    out.1@,
                )
                &&& sink_transferred_from(
                    *old(sink),
                    *final(sink),
                    Seq::new(count as nat, |i: int| out.4@[i].item()),
                )
                &&& ((limit > 0 && old(self).mp_held_peek())
                    ==> (count > 0 || out.1@.refused.is_some()))
            },
        opens_invariants any
    )]
    pub fn drain_to_inspect<K: Sink<T>, I: FnMut(&T)>(
        &mut self,
        sink: &mut K,
        mut inspect: I,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            if bound.is_some() {
                let tracked b = bound.tracked_unwrap();
                b.expose_source(self);
            }
            use_type_invariant(&*self);
            self.bind_arc();
            self.bind_custody();
            self.bind_reader_enrollment();
            let ghost before = view@;
            let ghost is_spsc = self.spsc_attached_at(before);
            self.expose_spsc_attached(before);
            self.expose_mp_attached(before);
            (&*self.core).expose_consumer_mode();
            let ghost reg = if is_spsc { self.arc().spsc_registry_id() } else { arbitrary() };
            if is_spsc {
                let ghost rid = self.arc().spsc_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            } else {
                let ghost rid = self.arc().mp_reader_id();
                self.arc().without_mc_excludes_mc_enrolled(rid);
                assert(self.arc().reader_enrolled(rid));
            }
            let ghost flag_id = self.arc().role_fields().consumer_flag().id();
            let ghost role_val = self.custody@.unwrap();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost parking_id = lease.parking_id();
            let tracked spsc_opt = if self.spsc_active@.is_some() {
                Some(self.spsc_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked mp_opt = if self.mp_active@.is_some() {
                Some(self.mp_active.borrow_mut().tracked_take())
            } else {
                None
            };
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (Ghost(head), physical, receipt, mut active) = prepare_single_front(
                &*self.core, role_val, lease, spsc_opt, mp_opt, *view, c1, c2, c3, c4,
            );
            let tracked mut reader_opt = Some(physical);
            let ghost base_pos = unified_front_ticket(&*self.core, active, reader_opt);
            let tracked raw_claims;
            let ghost trace;
            let ghost ins_trace;
            let tracked raw_empty;
            let tracked raw_mp_rcpts;
            let tracked raw_mp_head;
            let tracked raw_rollback;
            let tracked spsc_rollback;
            let tracked entries = if prefix.is_some() {
                Some(&prefix.tracked_unwrap().entries)
            } else { None };
        }
        // SAFETY: as for `poll`.
        let count = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader_opt), Tracked(&mut *view), Tracked(bound), Tracked(entries)
                => (
                    Tracked(raw_claims),
                    Ghost(trace),
                    Ghost(ins_trace),
                    Tracked(raw_empty),
                    Tracked(raw_mp_rcpts),
                    Tracked(raw_mp_head),
                    Tracked(raw_rollback),
                    Tracked(spsc_rollback),
                )
            }
            self.core.sc_transfer(sink, &mut inspect, limit)
        };
        proof_decl! {
            let tracked miss = if !is_spsc && count < limit && trace.refused.is_none() {
                let pos = base_pos + count as int;
                if prefix.is_some() {
                    let tracked pubs = prefix.tracked_unwrap();
                    pubs.expose_visibility(old(self), pos, before);
                    assert(!pubs.visible(old(self), pos, before));
                }
                let tracked read = active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take();
                Some(MpRead::single(old(self), before, view@, pos, Some(read), None))
            } else { None };
            let tracked rollback = if raw_rollback.is_some() {
                Some(MpRead::single(old(self), before, view@, base_pos + count as int, None, raw_rollback))
            } else { None };
            let tracked out_phys = reader_opt.tracked_unwrap();
            if !is_spsc {
                ThreadView::contains_trans(view@, before, out_phys@.seen);
            }
            let tracked next_lease = ReaderLease::from_spsc(
                head, flag_id, role_val.stamp(), parking_id, out_phys, receipt,
            );
            *self.reader.borrow_mut() = Some(next_lease);
            let tracked UnifiedActiveFront { spsc: sa_out, mp: ma_out, bmp_held: _ } = active;
            *self.spsc_active.borrow_mut() = sa_out;
            *self.mp_active.borrow_mut() = ma_out;
            self.bind_arc();
            self.bind_custody();
            restore_consumer_single(self, old(self), view@, before);
            let ghost raw_items = Seq::new(count as nat, |i: int|
                if is_spsc {
                    S::item(raw_claims[i].record().payload)
                } else {
                    raw_mp_rcpts[i].1@.3
                }
            );
            let tracked wrapped = if is_spsc {
                super::role_types::single_consumer::wrap_dequeue_map(
                    raw_claims, count as int, reg, base_pos,
                )
            } else {
                Map::tracked_empty()
            };
            let tracked wrapped_mp_deqs = if !is_spsc {
                super::role_types::wrap_mp_dequeue_map(
                    self, raw_mp_rcpts, count as int, base_pos,
                )
            } else {
                Map::tracked_empty()
            };
            if is_spsc {
                let ghost wrapped_items = Seq::new(count as nat, |i: int| wrapped[i].item());
                assert(wrapped_items =~= raw_items);
                assert(sink_transferred(*old(sink), *sink, wrapped_items, trace));
            } else {
                let ghost wrapped_items = Seq::new(count as nat, |i: int| wrapped_mp_deqs[i].item());
                assert(wrapped_items =~= raw_items);
                assert(sink_transferred(*old(sink), *sink, wrapped_items, trace));
            }
            let tracked wrapped_empty = if raw_empty.is_some() {
                Some(SpscEmptyFront::wrap(raw_empty.tracked_unwrap()))
            } else {
                None
            };
            let tracked wrapped_mp_head = if raw_mp_head.is_some() {
                let tracked (hr, hb) = raw_mp_head.tracked_unwrap();
                Some(MpHeadObservation::from_head_release(self, hr, Some(hb)))
            } else {
                None
            };
        }
        proof_with! {
            |= (
                Tracked(wrapped),
                Ghost(trace),
                Ghost(ins_trace),
                Tracked(wrapped_empty),
                Tracked(wrapped_mp_deqs),
                Tracked(wrapped_mp_head),
                Tracked(rollback),
                Tracked(miss),
                Tracked(spsc_rollback),
            )
        }
        count
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ClearStep<T, S> for Consumer<T, Single, S> {
    #[inline(always)]
    fn clear_pass(
        consumer: &mut Consumer<T, Single, S>,
        _view: Tracked<&mut ViewSeen>,
        _known: Tracked<super::consumer_claims::Known<'_, T>>,
        _all_receipts: Tracked<&mut Map<int, SpscDequeue<T, S>>>,
        _all_mp_receipts: Tracked<&mut ErasedMpDequeueMap<T, S>>,
        _total_cleared: Ghost<int>,
        _is_spsc: Ghost<bool>,
        _reg: Ghost<vstd::tokens::InstanceId>,
        _base_pos: Ghost<int>,
    ) -> ClearPass<T, S> {
        proof_decl! {
            let tracked view = _view.get();
            let tracked all_receipts = _all_receipts.get();
            let tracked all_mp_receipts = _all_mp_receipts.get();
            let ghost prior_c = *consumer;
            let ghost prior_view = view@;
            let tracked pass_receipts;
            let ghost _pass_trace;
            let tracked pass_empty;
            let tracked pass_mp_receipts;
            let tracked pass_mp_head;
            let tracked pass_vacancy;
        }
        let drained = {
            proof_with! {
                Tracked(&mut *view), _known => (
                    Tracked(pass_receipts),
                    Ghost(_pass_trace),
                    Tracked(pass_empty),
                    Tracked(pass_mp_receipts),
                    Tracked(pass_mp_head),
                    Tracked(pass_vacancy),
                )
            }
            consumer.drain_all(|_| {})
        };
        proof! {
            if _is_spsc@ {
                let ghost prior_sp = *all_receipts;
                super::role_types::single_consumer::append_dequeue_map(
                    all_receipts, _total_cleared@, pass_receipts, drained as int, _reg@, _base_pos@,
                );
                assert forall |i: int| 0 <= i < _total_cleared@ + drained as int implies
                    view@.contains((#[trigger] all_receipts[i]).published_view()) by {
                    if i < _total_cleared@ {
                        assert(all_receipts[i] == prior_sp[i]);
                        ThreadView::contains_trans(view@, prior_view, prior_sp[i].published_view());
                    } else {
                        let j = i - _total_cleared@;
                        assert(all_receipts[_total_cleared@ + j] == pass_receipts[j]);
                    }
                };
            } else {
                assert forall |i: int| 0 <= i < _total_cleared@ implies
                    (#[trigger] all_mp_receipts[i]).matches_consumer(consumer) by {
                    all_mp_receipts[i].same_handle_matches(&prior_c, consumer);
                };
                let ghost prior_mp = *all_mp_receipts;
                super::role_types::append_mp_dequeue_map(
                    consumer,
                    all_mp_receipts,
                    _total_cleared@,
                    pass_mp_receipts,
                    drained as int,
                    _base_pos@ + _total_cleared@,
                );
                assert forall |i: int| 0 <= i < _total_cleared@ + drained as int implies
                    (#[trigger] all_mp_receipts[i]).position() == _base_pos@ + i
                        && view@.contains(all_mp_receipts[i].published_view()) by {
                    if i < _total_cleared@ {
                        assert(all_mp_receipts[i] == prior_mp[i]);
                        ThreadView::contains_trans(view@, prior_view, prior_mp[i].published_view());
                    } else {
                        let j = i - _total_cleared@;
                        assert(all_mp_receipts[_total_cleared@ + j] == pass_mp_receipts[j]);
                    }
                };
            }
        }
        (
            drained,
            verus_exec_expr! { Tracked(pass_empty) },
            verus_exec_expr! { Tracked(pass_mp_head) },
            verus_exec_expr! { Tracked(pass_vacancy) },
        )
    }
}
