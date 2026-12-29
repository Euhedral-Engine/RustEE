// verus: proven
//! Publishing a reserved slot over the revalidated nonempty predecessor.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::free_ids::{CandidateLoan, FreeIds, ceil_words};
use super::super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::super::tagged::census::CensusSource;
#[cfg(verus_keep_ghost)]
use super::super::tagged::tag;
#[cfg(verus_keep_ghost)]
use super::super::trusted::active_chain::{EpochRegistration, RootEdit, root_epoch};
#[cfg(verus_keep_ghost)]
use super::super::trusted::cohort_actors::CohortActorEdit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_refs::{EpochLifetime, RetainOrigin};
#[cfg(verus_keep_ghost)]
use super::super::trusted::inventory::bitmap_inventory;
#[cfg(verus_keep_ghost)]
use super::super::trusted::refs_model::carries_raw_single;
#[cfg(verus_keep_ghost)]
use super::super::trusted::rejected_records::covers_handoff;
#[cfg(verus_keep_ghost)]
use super::super::trusted::root_records::{CohortPin, registered_epoch};
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::RosterAccess;
#[cfg(verus_keep_ghost)]
use super::super::trusted::{
    ActorPhase, BankedReady, LinkOwner, MarkObservation, RosterInvariant, SlotActor,
};
#[cfg(verus_keep_ghost)]
use super::super::word::{COHORT, UNINITIALIZED};
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::Acquire;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, update_fail};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(in crate::pool::banked_lifo) use proof::ExtendedPush;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};

impl BankedLifo {
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn extended_push_result(
        &self, head: &LifoHead, node: &NextLink, slot: u32, expected: u64, available: u32, id: usize,
        pin: CohortPin, owner: LinkOwner, actor: SlotActor, floor: &bitmap_inventory::samples,
        entered: ThreadView, finished: ThreadView, pushed: bool, receipt: ExtendedPush,
    ) -> bool {
        &&& finished.contains(entered)
        &&& receipt.retry.is_some() == !pushed
        &&& !pushed ==> self.holds_slot(slot, receipt.retry.unwrap(), ActorPhase::Reserved(slot), finished)
            && receipt.retry.unwrap().0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), finished)
            && receipt.retry.unwrap().1 == actor
        &&& receipt.paid.contains(entered) && receipt.reserved.contains(receipt.paid)
        &&& receipt.compared_from.contains(receipt.reserved)
        &&& receipt.released_from.contains(receipt.compared_from) && finished.contains(receipt.released_from)
        &&& ({
            let observed = pin.sample.unwrap();
            let root = observed.message.value();
            let subject = if root.publication.is_some() {
                Some((root.identity.unwrap(), root.publication.unwrap()))
            } else { None };
            let commit = if observed.debt.is_some() { Some(&observed.debt.unwrap()) } else { None };
            &&& receipt.payment.for_head(self, id, subject, commit, entered, receipt.paid)
            &&& receipt.payment.finished() == receipt.paid
            &&& receipt.payment.discharged().is_some()
                ==> receipt.payment.discharged().unwrap().value().actor() == Some(actor)
            &&& receipt.decrement.is_some() == (!pushed && id != FIRST_EPOCH)
            &&& receipt.predecessor_revision.is_some() == receipt.returned.is_some()
            &&& if receipt.decrement.is_some() {
                let dec = receipt.decrement.unwrap();
                &&& Some(dec.subject) == subject
                &&& dec.witnessed(self.records@[id as int].ref_count(), 1, receipt.released_from)
                &&& receipt.returned.is_some() == (dec.before == 1)
                &&& finished.contains(dec.view)
                &&& if receipt.returned.is_some() {
                    let (bit, released) = receipt.returned.unwrap();
                    &&& released.contains(dec.view) && bit.occupation == dec.subject.1.binding.occupation
                    &&& self.free_records.released_at_revision(id, bit, receipt.predecessor_revision.unwrap(), released, finished)
                } else { finished == dec.view }
            } else { receipt.returned.is_none() && finished == receipt.released_from }
        })
        &&& receipt.settlement.is_some() == receipt.allocation.claim.is_some()
        &&& receipt.link.is_some() == receipt.settlement.is_some()
        &&& receipt.miss.is_some() == receipt.settlement.is_none()
        &&& receipt.failed.is_some() == (receipt.settlement.is_some() && !pushed)
        &&& if receipt.settlement.is_none() {
            let bound = self.encoding.physical_bound((available + 1) as u32) as usize;
            let scan = receipt.allocation;
            &&& receipt.handoff.is_none() && receipt.revision.is_none()
            &&& !pushed && scan.sweep.is_some() && receipt.released_from == receipt.reserved
            &&& floor.key() <= receipt.miss.unwrap().1.key()
            &&& receipt.census.captured(receipt.miss.unwrap(), scan.sweep.unwrap())
            &&& receipt.census.retry_cause(&self.free_records, pin.sample.unwrap().message, scan.sweep.unwrap())
            &&& receipt.retry.unwrap().0 == owner
            &&& self.free_records.missed(bound, ceil_words(bound as nat), scan.inspected)
            &&& self.free_records.completed(bound, scan.inspected, scan.sweep.unwrap())
            &&& FreeIds::scanned_in(scan.inspected, receipt.paid, receipt.reserved)
            &&& scan.sweep.unwrap().witnessed(self.free_records.inventory_id(), bound as nat)
            &&& FreeIds::follows_floor(*floor, scan.sweep.unwrap().first)
        } else {
            let result = receipt.settlement.unwrap();
            let claim = receipt.allocation.claim.unwrap();
            let cas = result.comparison;
            let link = receipt.link.unwrap();
            &&& link.id == owner.write.instance_id() && link.point.loc() == node.loc()
            &&& link.witnessed() && link.write.successor == pin.sample.unwrap().message.value().tip.0 && link.write.at > owner.write.value().at
            &&& claim.revision.value().change.unwrap().record_sponsor == Some((actor.instance_id(), actor.key()))
            &&& self.witnessed_record_claim(claim.key.index, self.encoding.physical_bound((available + 1) as u32) as usize,
                claim, receipt.paid, receipt.reserved)
            &&& cas.before.loc() == head.fast.tagged.cohort_loc() && cas.after.loc() == cas.before.loc()
            &&& result.compared.contains(receipt.compared_from) && finished.contains(result.compared)
            &&& cas.roots.is_some() == pushed && cas.failed.is_some() == !pushed
            &&& result.counted(self)
            &&& result.release.is_some() == !pushed
            &&& result.handoff == receipt.handoff && result.revision == receipt.revision
            &&& if pushed {
                let installed = cas.roots.unwrap().1.value();
                &&& CandidateLoan::installation_witness(claim.bit.occupation_id(), &head.fast.tagged,
                    cas, receipt.compared_from, finished)
                &&& result.handoff.is_none() && result.revision.is_none()
                &&& result.debt.is_some() && Some(result.debt.unwrap().value()) == installed.debt
                &&& Some(result.debt.unwrap().key()) == installed.identity && result.debt.unwrap().instance_id() == self.debt_id()
                &&& ({
                    let observed = pin.sample.unwrap().message.value();
                    let prior = cas.roots.unwrap().0;
                    &&& prior.value().describes(self.encoding, self.free_records.start_id(), (available, id))
                    &&& prior.instance_id() == head.fast.tagged.record_log_id() && prior.key() == cas.event.load_timestamp
                    &&& prior.value().identity == observed.identity && prior.value().publication == observed.publication
                    &&& prior.value().tip == observed.tip
                    &&& result.debt.unwrap().value().install.previous_origin == if observed.identity.is_some() {
                        Some((observed.identity.unwrap(), observed.publication.unwrap()))
                    } else { None }
                    &&& EpochRegistration::from_record(installed.publication.unwrap())
                        == root_epoch(head.fast.tagged.inline_registration(), observed.publication)
                })
                &&& installed.describes(self.encoding, self.free_records.start_id(), ((available + 1) as u32, claim.key.index))
                &&& installed.tip == (slot, receipt.link) && link.seen(installed.view)
                &&& installed.publication.is_some()
                &&& installed.publication.unwrap().binding.occupation == claim.bit.occupation_id()
                &&& installed.publication.unwrap().fields.slot.point.hist()
                    .get_value(installed.publication.unwrap().fields.slot.last) == Some(slot)
            } else {
                let (dec, returned) = result.release.unwrap();
                &&& receipt.failed == cas.failed
                &&& cas.failed.unwrap().key() == cas.event.load_timestamp
                &&& cas.failed.unwrap().value().word != expected
                &&& cas.failed.unwrap().instance_id() == head.fast.tagged.record_log_id()
                &&& update_fail(cas.before, cas.after, receipt.compared_from, result.compared,
                    cas.failed.unwrap().value().word, Acquire, cas.event)
                &&& dec.subject.1.binding.occupation == claim.bit.occupation_id()
                &&& dec.witnessed(self.records@[claim.key.index as int].ref_count(), (available as u64 + 2) as u64, result.compared)
                &&& receipt.released_from.contains(dec.view)
                &&& returned.is_some() == (dec.before == available as u64 + 2)
                &&& returned.is_some() == dec.zero.is_some()
                &&& result.retainer.is_some() == returned.is_none()
                &&& receipt.revision.is_some() == returned.is_some()
                &&& receipt.handoff.is_some() == returned.is_none()
                &&& if returned.is_some() {
                    let (bit, released) = returned.unwrap();
                    &&& released.contains(dec.view)
                    &&& bit.occupation == claim.bit.occupation_id()
                    &&& self.free_records.released_at_revision(claim.key.index, bit, receipt.revision.unwrap(), released, receipt.released_from)
                } else {
                    &&& receipt.released_from == dec.view
                    &&& result.retainer.unwrap().witnessed(dec, (self.slot_actor_id(), self.capacity()), (available as u64 + 2) as u64)
                    &&& covers_handoff(receipt.handoff.unwrap(), self.backing_id(), dec, result.retainer.unwrap())
                }
                &&& receipt.retry.unwrap().0.publication() == link
                &&& receipt.retry.unwrap().0.write.value().successor == pin.sample.unwrap().message.value().tip.0
            }
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline(always)]
    #[verus_spec(pushed =>
        with Tracked(rise): Tracked<crate::pool::banked_lifo::trusted::slot_actors::RiseGrant>,
            Tracked(grant): Tracked<&mut crate::pool::banked_lifo::trusted::slot_actors::RecordGrant>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(mark): Tracked<&MarkObservation>, Tracked(authority): Tracked<&RosterInvariant>,
            Tracked(pin): Tracked<CohortPin<'a>>, Tracked(owner): Tracked<LinkOwner>, Tracked(actor): Tracked<SlotActor>,
            Tracked(floor): Tracked<&bitmap_inventory::samples>, Ghost(link_ns): Ghost<int>,
            Tracked(access): Tracked<&mut RosterAccess>
            -> receipt: Tracked<ExtendedPush>
        requires
            rise.instance_id() == self.slot_actor_id(), rise.count() == 1,
            old(grant).instance_id() == self.slot_actor_id(), old(grant).count() == 1,
            head.uses(self, link_ns), head.record_operations_ready(self, *ready), head.census_ready(self, *authority),
            old(access).valid(), old(access).id() == self.slot_actor_id(),
            self.quota_layout(self.capacity()),
            self.extension_settlement_input(id, ready, pin, actor, slot, available, old(view)@),
            tag(mark.element().1.word) == COHORT, head.fast.tagged.observes(mark.element().1.word, *mark, old(view)@),
            head.initial_epoch.initial_seen(old(view)@),
            expected == self.encoding.word(available, id), expected != UNINITIALIZED,
            slot < self.capacity(), slot < self.links@.len(), *node == self.links@[slot as int],
            node.current_write_seen(owner, old(view)@),
            owner.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), old(view)@),
            floor.instance_id() == self.free_records.inventory_id(),
            ({
                let observed = pin.sample.unwrap().message;
                &&& observed.instance_id() == head.fast.tagged.record_log_id()
                &&& old(view)@.contains(observed.value().view)
                &&& observed.value().tip_describes(self.encoding, (self.link_directory(), self.capacity()), (available, id))
                &&& observed.value().publication.is_some() ==> {
                    let publication = observed.value().publication.unwrap();
                    &&& registered_epoch(publication, self.free_epochs.keys(), head.fast.tagged.inline_registration())
                    &&& EpochRegistration::described_by(publication)
                }
            }),
        ensures
            final(grant).instance_id() == self.slot_actor_id(),
            final(grant).count() == if receipt@.miss.is_some() { 1nat } else { 0nat },
            final(view)@.contains(old(view)@),
            if pushed {
                &&& old(access).advanced(*final(access), head.fast.tagged.actor_registration().1, 1int)
                &&& old(access).installed(*final(access), head.fast.tagged.actor_registration().1, slot)
            } else {
                *final(access) == *old(access)
            },
            receipt@.retry.is_some() == !pushed,
            !pushed ==> self.holds_slot(slot, receipt@.retry.unwrap(), ActorPhase::Reserved(slot), final(view)@)
                && receipt@.retry.unwrap().0.attached_to(self.attachment(), slot as nat, head.actor_ordinal(), final(view)@)
                && receipt@.retry.unwrap().1 == actor,
            self.extended_push_result(head, node, slot, expected, available, id, pin, owner, actor, floor,
                old(view)@, final(view)@, pushed, receipt@),
    )]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the validated pin borrows a record in this pool"
    )]
    pub(in crate::pool::banked_lifo) fn try_extend_push<'a>(
        &'a self,
        head: &LifoHead,
        node: &NextLink,
        slot: u32,
        expected: u64,
        available: u32,
        id: usize,
    ) -> bool {
        proof_decl! {
            reveal(BankedLifo::extended_push_result);
            head.project_cohort(self, link_ns);
            head.project_cohort_namespace();
            head.project_record_operations(self, *ready);
            head.project_inline_backing(self, link_ns);
            head.project_link(self, slot, link_ns);
            self.project_record_storage(*ready);
            self.epoch_allocation_range(*ready);
            let ghost entered = view@;
            let tracked paid;
        }
        proof_with! { Tracked(&mut *view), Tracked(ready), Tracked(pin), Tracked(actor),
        Ghost(slot), Ghost(available) => Tracked(paid) }
        self.settle_extension_debt(id);
        proof_decl! {
            let ghost before = view@;
            mark.element().1.preserve_links(entered, before);
            head.initial_epoch.forward_initial(entered, before);
            owner.point.get_timestamp_monotonic(before, entered);
            owner.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), entered, before);
            let tracked mut current = owner;
            let ghost root = paid.observed.message.value();
            let ghost epoch = root_epoch(head.fast.tagged.inline_registration(), root.publication).identity;
            if id != FIRST_EPOCH {
                self.project_record_at(id);
                self.record_startup_namespaces(*ready, id);
                carries_raw_single(paid.support.raw.unwrap().token.multiset(), Some(paid.actor.key()));
            }
            let tracked inline = if epoch.index() == FIRST_EPOCH {
                self.permanent_epoch_at(epoch);
                Some(EpochLifetime::inline(&head.initial_epoch, before))
            } else {
                self.confirm_counted_epoch_at(*ready, epoch);
                self.project_counted_epoch(epoch.index(), epoch);
                self.epoch_allocation_entry(*ready, epoch.index());
                None
            };
            let tracked origin = if inline.is_some() {
                RetainOrigin::Lifetime(inline.tracked_borrow())
            } else {
                RetainOrigin::Record(paid.count.tracked_unwrap(), &paid.support, 1)
            };
            let tracked source = self.push_source(head, *ready, authority, None, link_ns, before);
            let tracked idle = if id == FIRST_EPOCH { Some(paid.idle.tracked_borrow()) } else { None };
            let tracked source = CensusSource { winner: paid.payment.borrow_acknowledgment(), floor: Some(floor), raw: idle, ..source };
            let tracked validating = if id != FIRST_EPOCH {
                Some((paid.count.tracked_unwrap(), paid.support.raw.tracked_borrow(), Ghost(before), create_open_invariant_credit()))
            } else { None };
            let tracked snapshot = head.fast.tagged.allocation_census(
                source, &paid.observed.message, paid.actor, validating,
                create_open_invariant_credit(), create_open_invariant_credit(),
                create_open_invariant_credit(), create_open_invariant_credit(),
                create_open_invariant_credit(), create_open_invariant_credit(),
            );
            let ghost key = (self.slot_actor_id(), head.fast.tagged.actor_registration().1, head.fast.tagged.history_id());
            let ghost pair = choose|pair: (u32, usize)| self.encoding.valid(pair.0, pair.1)
                && #[trigger] self.encoding.word(pair.0, pair.1) == snapshot.0.value().word
                && snapshot.1.at(source, key, self.capacity(), pair.0, snapshot.0);
            if snapshot.0.value().identity == paid.observed.message.value().identity
                && snapshot.0.value().publication == paid.observed.message.value().publication
            {
                assert(snapshot.1.predecessors().root_outstanding(snapshot.0.value()).is_none());
            }
            let tracked current_floor = snapshot.1.record_snapshot();
            let tracked attempt;
        }
        let proposed = {
            proof_with! { Tracked(rise), Tracked(&mut *grant), Tracked(&mut *view), Tracked(ready), Tracked(mark), Tracked(&paid.observed.message),
            Tracked(&paid.support), Tracked(paid.count), Tracked(&origin), Tracked(&mut current),
            Tracked(snapshot.2), Tracked(Some(current_floor)), Ghost(link_ns) => Tracked(attempt) }
            self.propose_extension(head, node, slot, available, id)
        };
        proof_decl! {
            let ghost compared_from = view@;
            let ghost allocation = attempt.0@;
            let ghost reserved = attempt.3@;
        }
        let Some(proposed) = proposed else {
            proof_decl! {
                if snapshot.1.unchanged_since(paid.observed.message) {
                    snapshot.1.predecessors().project(snapshot.0, snapshot.1.records(), source.debts.constant());
                    assert(snapshot.1.ready_to_allocate());
                    assert(snapshot.1.charge((paid.actor.key(), 1nat)).is_some() ==>
                        snapshot.1.charge((paid.actor.key(), 1nat)) == snapshot.1.structural());
                }
                self.explain_record_miss(&snapshot.1, source, paid.observed.message, pair,
                    (available, id), (available + 1) as u32, Some(paid.actor.key()), allocation);
                FreeIds::compose_floors(*floor, *current_floor, allocation.sweep.unwrap().first);
                let ghost active = if id == FIRST_EPOCH { None } else { Some(paid.actor.key()) };
                let tracked released;
            }
            proof_with! { Tracked(&mut *view), Tracked(paid.support.raw), Tracked(ready.borrow_records()), Tracked(ready.borrow_epochs()),
            Ghost(active), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released) }
            self.release_record(id, 1);
            proof_decl! {
                let tracked raw = if paid.idle.is_some() { paid.idle.tracked_unwrap() } else { released.1.tracked_unwrap() };
                current.point.get_timestamp_monotonic(view@, compared_from);
                current.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), before, view@);
                let tracked miss = self.free_records.retain_miss(&snapshot.1, &snapshot.0,
                    self.encoding.physical_bound((available + 1) as u32) as usize, allocation.sweep.unwrap(), attempt.4.tracked_borrow());
                let tracked missed = ExtendedPush {
                    miss: Some(miss), failed: None,
                    census: snapshot.1,
                    payment: paid.payment, paid: before, allocation, reserved, link: None, compared_from, settlement: None,
                    retry: Some((current, attempt.2.tracked_unwrap(), raw)), revision: None, handoff: None, released_from: compared_from,
                    decrement: released.0@.0, returned: released.0@.1, predecessor_revision: released.2,
                };
            }
            return {
                proof_with! { |= Tracked(missed) }
                false
            };
        };
        proof_decl! {
            let tracked (loan, proposal, counter) = attempt.1.tracked_unwrap();
            self.project_record_at(proposed);
            let ghost link = Some(current.publication());
            current.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), before, compared_from);
            let tracked edit = RootEdit { owner: Some(current), fresh: None,
                ticket: None, observed: Some(paid.observed.message), link: None, adopted: None, read_view: before };
            let tracked token = access.take_out();
            let tracked actors = CohortActorEdit { actor: None, idle: paid.idle, authority: Some(authority), access: Some(token) };
            let tracked guarded = if paid.count.is_some() {
                Some((paid.count.tracked_unwrap(), paid.support.raw.tracked_unwrap()))
            } else { None };
            let tracked catalog = if guarded.is_some() { Some(self.slot_actor_catalog()) } else { None };
            let tracked settled;
            let tracked winner = paid.payment.borrow_acknowledgment();
        }
        let pushed = {
            proof_with! { Tracked(&mut *view), Ghost(link_ns), Ghost((available, id)), Tracked(proposal), Tracked(edit),
            Tracked(guarded), Tracked(catalog), Tracked(actors), Tracked(loan), Tracked(ready), Tracked(counter), Tracked(winner) => Tracked(settled) }
            self.settle_push(head, expected, available + 1, proposed)
        };
        proof_decl! {
            let ghost settlement = Some(settled);
            access.put_back(settled.access.tracked_unwrap());
        }
        if pushed {
            proof_decl! {
                let tracked receipt = ExtendedPush {
                    miss: None, failed: None,
                    census: snapshot.1,
                    payment: paid.payment, paid: before, allocation, reserved, link, compared_from, settlement,
                    retry: None, revision: None, handoff: None, released_from: view@,
                    decrement: None, returned: None, predecessor_revision: None,
                };
            }
            return {
                proof_with! { |= Tracked(receipt) }
                true
            };
        }
        proof_decl! {
            let tracked retry = settled.retry.tracked_unwrap().owner.tracked_unwrap();
            let tracked returned_actor = settled.actor.tracked_unwrap();
            let ghost released_from = view@;
            let ghost active = if id == FIRST_EPOCH { None } else { Some(returned_actor.key()) };
            let tracked released;
        }
        proof_with! { Tracked(&mut *view), Tracked(settled.raw), Tracked(ready.borrow_records()), Tracked(ready.borrow_epochs()),
        Ghost(active), Tracked(None), Tracked(None), Tracked(None), Tracked(None) => Tracked(released) }
        self.release_record(id, 1);
        proof_decl! {
            let tracked raw = if settled.idle.is_some() { settled.idle.tracked_unwrap() } else { released.1.tracked_unwrap() };
            retry.point.get_timestamp_monotonic(view@, compared_from);
            retry.preserve_attachment(self.attachment(), slot as nat, head.actor_ordinal(), compared_from, view@);
            let tracked receipt = ExtendedPush {
                miss: None, failed: settled.comparison.failed,
                    census: snapshot.1,
                payment: paid.payment, paid: before, allocation, reserved, link, compared_from, settlement,
                retry: Some((retry, returned_actor, raw)), revision: settled.revision, handoff: settled.handoff, released_from,
                decrement: released.0@.0, returned: released.0@.1, predecessor_revision: released.2,
            };
        }
        proof_with! { |= Tracked(receipt) }
        false
    }
}
