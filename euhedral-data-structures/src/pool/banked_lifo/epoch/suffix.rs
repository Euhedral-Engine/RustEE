// verus: proven
//! Atomic observations and publication of the detached suffix.

#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
use super::Epoch;
#[cfg(verus_keep_ghost)]
use super::FieldsPred;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{
    BackingInvariant, BackingPred, MemberId, MemberKey, ReleasedBacking, released_for,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::{OwnedChain, top};
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::{
    CursorObservation, EpochAccess, EpochRegion, SuffixWalk, advance_epoch_word, epoch_last,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::link_model::describes_links;
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::{BackedDrain, PendingSuffix};
#[cfg(verus_keep_ghost)]
use super::super::word::INIT;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl Epoch {
    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Tracked(invalid): Tracked<Option<SuffixWalk>>, Ghost(links): Ghost<Seq<NextLink>>,
            Ghost(read_view): Ghost<ThreadView>, Tracked(backing): Tracked<&BackingInvariant>
            -> output: Tracked<(Option<PendingSuffix>, Option<OwnedChain>, Option<BackedDrain>,
                Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@),
            matches!(*access, EpochAccess::DrainRecord { .. }) ==>
                drain.is_some() && access.drain_handle() == Some(drain.unwrap().1),
            observed.ready(self, *access, read_view), old(vs)@.contains(read_view),
            (observed.word >> 32) as u32 > 0,
            order == Ordering::Acquire || order == Ordering::AcqRel,
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == self.access_identity(*access)
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == backing.constant().1
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == self.access_domain(*access)
            },
            invalid.is_some() ==> {
                let walk = invalid.unwrap();
                &&& walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view)
                &&& walk.slot() >= links.len()
            },
        ensures
            final(vs)@.contains(old(vs)@),
            {
                let (before, after, event) = output@.3@;
                &&& before.loc() == self.suffix_loc() && after.loc() == self.suffix_loc()
                &&& event.success_order == order && event.failure_order.is_none() && event.weak.is_none()
                &&& before.hist().is_max_timestamp(event.load_timestamp)
                &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& update_success(before, after, old(vs)@, final(vs)@, result, result | 0, order, event)
            },
            invalid.is_some() ==> result != INIT,
            output@.0.is_some() == (result != INIT),
            output@.0.is_some() ==> {
                let notice = output@.0.unwrap();
                &&& notice.value().1 == result
                &&& self.access_reset(*access).suffix.last < notice.value().0 <= output@.3@.2.load_timestamp
                &&& result < observed.binding.value().limit
                &&& output@.3@.1.hist().contains_timestamp(notice.value().0)
                &&& output@.3@.1.hist().value(notice.value().0) == result
                &&& notice.instance_id() == observed.binding.instance_id()
            },
            output@.1.is_some() == (result != INIT && drain.is_some()),
            output@.4.is_some() == output@.1.is_some(),
            output@.4.is_some() ==> released_for(output@.4.unwrap(), drain.unwrap().1),
            output@.1.is_some() ==> {
                let chain = output@.1.unwrap();
                &&& top(chain.order) == result
                &&& chain.order == drain.unwrap().0.order()
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.order.len() == observed.binding.value().cut
                &&& chain.valid(observed.binding.value().directory, final(vs)@)
                &&& chain.attached(observed.binding.value().attachment, observed.binding.value().ordinal, final(vs)@)
            },
            output@.2 == if result == INIT { drain } else { None },
        opens_invariants iset![self.namespace(), self.ref_count().namespace(), backing.namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn sample_suffix(&self, order: Ordering) -> u32 {
        proof_decl! { let tracked output; }
        let value = verus_exec_expr! {{
            let value;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked member = match &drain {
                    Some(d) => Some(&d.1),
                    None => None,
                };
                let tracked writer = self.live_writer_for_drain(&refs, access, member, caller, backing_credit, record_credit);
                open_atomic_invariant!(backing.inner() => registered => {
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let ghost prior = fields.0.1;
                        let (word, Ghost(event)) =
                            self.suffix.fetch_or(0, order, Tracked(vs), Tracked(&mut fields.0.1));
                        value = word;
                        proof {
                            let reset = writer@;
                            let first = reset.suffix;
                            let region = EpochRegion { first: first.last, last: epoch_last(prior) };
                            first.point.get_timestamp_loc(prior, caller);
                            assert(prior.hist().contains_timestamp(event.load_timestamp));
                            assert(word | 0 == word) by (bit_vector);
                            advance_epoch_word(prior, fields.0.1, region, word, event);
                            let after = fields.0.1;
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked (witness, chain, entitlement, released) = FieldsPred::sample_suffix_effect(
                                field_inv.constant(), &mut fields, prior, word, event, &mut registered, observed, drain, invalid,
                                links, read_view, vs@,
                            );
                            output = (witness, chain, entitlement, Ghost((prior, after, event)), released);
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(output) }
        value
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Tracked(walk): Tracked<SuffixWalk>, Ghost(links): Ghost<Seq<NextLink>>, Ghost(read_view): Ghost<ThreadView>, Tracked(backing): Tracked<&BackingInvariant>
            -> output: Tracked<(PendingSuffix, Option<OwnedChain>, Ghost<(AtomicPointsTo<u32>, AtomicPointsTo<u32>, UpdateData)>, Option<ReleasedBacking>)>
        requires
            self.ref_count().owns_backing(*backing), backing.namespace() != self.namespace(),
            self.wf(), self.can_access(*access, old(vs)@),
            matches!(*access, EpochAccess::DrainRecord { .. }) ==>
                drain.is_some() && access.drain_handle() == Some(drain.unwrap().1),
            observed.ready(self, *access, read_view), old(vs)@.contains(read_view),
            (observed.word >> 32) as u32 > 0,
            describes_links(observed.binding.value().directory, links), observed.binding.value().limit == links.len(),
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == self.access_identity(*access)
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == backing.constant().1
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == self.access_domain(*access)
            },
            expected == INIT, walk.slot() == next,
            walk.valid(links, observed.word as u32, observed.binding.value().cut, read_view),
        ensures
            final(vs)@.contains(old(vs)@),
            {
                let (before, after, event) = output@.2@;
                let (installed_at, slot) = output@.0.value();
                &&& self.access_reset(*access).suffix.last < installed_at
                &&& slot < observed.binding.value().limit
                &&& after.hist().contains_timestamp(installed_at) && after.hist().value(installed_at) == slot
                &&& before.loc() == self.suffix_loc() && after.loc() == self.suffix_loc()
                &&& event.success_order == Ordering::AcqRel && event.failure_order == Some(Ordering::Acquire)
                &&& event.weak == Some(false)
                &&& match result {
                    Ok(value) => {
                        &&& value == expected
                        &&& before.hist().is_max_timestamp(event.load_timestamp)
                        &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
                        &&& update_success(before, after, old(vs)@, final(vs)@, expected, next, Ordering::AcqRel, event)
                        &&& installed_at == event.load_timestamp + 1 && slot == next
                    },
                    Err(actual) => {
                        &&& actual != expected && before == after
                        &&& update_fail(before, after, old(vs)@, final(vs)@, actual, Ordering::Acquire, event)
                        &&& installed_at <= event.load_timestamp && slot == actual
                    },
                }
            },
            output@.0.instance_id() == observed.binding.instance_id(),
            output@.1.is_some() == drain.is_some(),
            output@.3.is_some() == output@.1.is_some(),
            output@.3.is_some() ==> released_for(output@.3.unwrap(), drain.unwrap().1),
            output@.1.is_some() ==> {
                let chain = output@.1.unwrap();
                &&& top(chain.order) == output@.0.value().1
                &&& chain.order == drain.unwrap().0.order()
                &&& chain.order.len() == drain.unwrap().0.cut()
                &&& chain.order.len() == observed.binding.value().cut
                &&& chain.valid(observed.binding.value().directory, final(vs)@)
                &&& chain.attached(observed.binding.value().attachment, observed.binding.value().ordinal, final(vs)@)
            },
        opens_invariants iset![self.namespace(), self.ref_count().namespace(), backing.namespace()].union(access.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn compare_suffix(
        &self,
        expected: u32,
        next: u32,
    ) -> Result<u32, u32> {
        proof_decl! { let tracked output; }
        let value = verus_exec_expr! {{
            let value;
            let tracked backing_credit = create_open_invariant_credit();
            let tracked record_credit = create_open_invariant_credit();
            let tracked count = self.refs.proof_invariant();
            open_atomic_invariant!(count.inner() => refs => {
                let ghost caller = vs@;
                let tracked member = match &drain {
                    Some(d) => Some(&d.1),
                    None => None,
                };
                let tracked writer = self.live_writer_for_drain(&refs, access, member, caller, backing_credit, record_credit);
                open_atomic_invariant!(backing.inner() => registered => {
                    let tracked field_inv = self.fields_invariant();
                    open_atomic_invariant!(field_inv.inner() => fields => {
                        proof {
                            fields.1.0.agree(writer);
                            FieldsPred::present(field_inv.constant(), &fields, &observed.present);
                        }
                        let ghost before = fields.0.1;
                        let (result, Ghost(event)) = self.suffix.compare_exchange(
                            expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut fields.0.1),
                        );
                        value = result;
                        proof {
                            let after = fields.0.1;
                            let reset = writer@;
                            let first = reset.suffix;
                            let region = EpochRegion { first: first.last, last: epoch_last(before) };
                            first.point.get_timestamp_loc(before, caller);
                            assert(before.hist().contains_timestamp(event.load_timestamp));
                            let known = if result.is_ok() {
                                advance_epoch_word(before, fields.0.1, region, next, event);
                                FieldsPred::publish_suffix(
                                    field_inv.constant(), &mut fields, before, next, event,
                                    observed, walk, links, read_view,
                                );
                                next
                            } else {
                                let actual = result.unwrap_err();
                                FieldsPred::observe_suffix(
                                    field_inv.constant(), &fields, observed, event.load_timestamp, actual,
                                );
                                actual
                            };
                            BackingPred::opened(backing.constant(), &registered);
                            let tracked (witness, chain, released) = FieldsPred::checkout_suffix(
                                field_inv.constant(), &mut fields, observed, &mut registered, drain, known, vs@,
                            );
                            output = (witness, chain, Ghost((before, after, event)), released);
                        }
                    });
                });
            });
            value
        }};
        proof_with! { |= Tracked(output) }
        value
    }
}
