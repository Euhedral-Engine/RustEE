// verus: proven
//! Tracks calls until their handoffs and invocations have returned normally.

#[cfg(verus_keep_ghost)]
use super::CallState;
#[cfg(verus_keep_ghost)]
use super::Ran;
#[cfg(verus_keep_ghost)]
use super::progress_journal::{CompletedCalls, TraceJournal, copy_call, save_call, saved_contents};
#[cfg(verus_keep_ghost)]
use super::progress_machine::{CompletionProgress, advances};
pub(super) use super::{
    Call, FirstClaim, FirstFireReceipt, FirstGate, Invoked, MaybeRan, Offer, Pending, Placed,
    Publication, PublishPermit, RecordedCall, RegistrationDecision, RegistrationStart, Runs,
    SharedMode, Submission, UnsharedMode,
};
use super::{Phase, ProgressInstance, ProgressInvariant, ProgressSeed, ProtocolKey};
#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::release_site::ReleaseSites;
#[cfg(verus_keep_ghost)]
use crate::sync::claim_cell::slot_occupancy::{SlotOccupancy, SlotSide};
use crate::sync::claim_cell::{
    RecordedSite, ReleaseRegistry, ReleaseSite, SlotRegistry, SlotToken,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{Event, EventKind, execution};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac::FracGhost;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;
#[cfg(verus_keep_ghost)]
use vstd::tokens::UniqueElementToken;

verus! {

pub(super) type StartedRegistration<T> = (Tracked<Pending>, Tracked<Submission>, Tracked<Offer<T>>, Tracked<ReleaseSite>, Tracked<RegistrationStart>);
type ReturningRegistration = (RegistrationStart, Option<Submission>);
type FinishedOperation = (Tracked<Option<RegistrationDecision>>, Tracked<Option<FirstFireReceipt>>, Tracked<Runs>);

pub(super) struct Progress {
    #[allow(dead_code, reason = "operation identities and phases are erased")]
    instance: Tracked<ProgressInstance>,
    #[allow(dead_code, reason = "release sites are erased proof state")]
    sites: Tracked<ReleaseRegistry>,
    #[allow(dead_code, reason = "the slot tracker is erased proof state")]
    occupancy: Tracked<SlotRegistry>,
    #[allow(dead_code, reason = "the operation ledger is erased")]
    inv: Tracked<ProgressInvariant>,
    #[allow(dead_code, reason = "the shared mode token is erased proof state")]
    shared: Tracked<Option<SharedMode>>,
}

#[verifier::reject_recursive_types(T)]
pub(super) struct Entry<T> {
    pub(super) value: T,
    pub(super) permit: Tracked<Submission>,
    pub(super) offer: Tracked<Offer<T>>,
}

impl<T> Entry<T> {
    pub(super) open spec fn value(&self) -> T {
        self.value
    }

    pub(super) open spec fn permit(&self) -> Submission {
        self.permit@
    }

    pub(super) open spec fn offer(&self) -> Offer<T> {
        self.offer@
    }

    #[inline]
    pub(super) fn new(value: T, permit: Tracked<Submission>, offer: Tracked<Offer<T>>) -> (entry: Self)
        ensures entry.value() == value, entry.permit() == permit@, entry.offer() == offer@,
        opens_invariants none
        no_unwind
    {
        Self { value, permit, offer }
    }

    #[inline]
    pub(super) fn into_parts(self) -> (parts: (T, Tracked<Submission>, Tracked<Offer<T>>))
        ensures parts.0 == self.value(), parts.1@ == self.permit(), parts.2@ == self.offer(),
        opens_invariants none
        no_unwind
    {
        (self.value, self.permit, self.offer)
    }
}

pub(super) open spec fn identity<T>(entry: Option<Entry<T>>) -> Option<(T, nat)> {
    match entry {
        Some(item) => Some((item.value(), item.permit().element())),
        None => None,
    }
}

pub(super) open spec fn callback_id<T>(item: Option<Entry<T>>) -> Option<nat> {
    if item.is_some() { Some(item.unwrap().permit().element()) } else { None }
}

pub(super) open spec fn callback_set<T>(item: Option<Entry<T>>) -> Set<nat> {
    if item.is_some() { Set::empty().insert(item.unwrap().permit().element()) } else { Set::empty() }
}

pub(super) open spec fn valid_callback<T>(owner: InstanceId, item: Option<Entry<T>>) -> bool {
    item.is_some() ==> {
        let entry = item.unwrap();
        &&& entry.permit().instance_id() == owner
        &&& entry.offer().names(owner, entry.permit().element(), entry.value())
    }
}

type Delivered<R, T> = (R, Ghost<Option<(T, nat)>>, Tracked<Pending>, Tracked<MaybeRan<T>>);

impl Progress {
    pub closed spec fn base_wf(&self) -> bool {
        &&& self.inv@.constant().0 == self.instance@.id()
        &&& self.inv@.constant().2 == self.sites@.id()
        &&& self.inv@.constant().3 == self.occupancy@.id()
    }

    pub closed spec fn is_shared(&self) -> bool {
        self.shared@.is_some() && self.shared@.unwrap().instance_id() == self.instance@.id()
    }

    pub open spec fn wf(&self) -> bool {
        self.base_wf() && self.is_shared()
    }

    pub closed spec fn registry(&self) -> InstanceId {
        self.inv@.constant().2
    }

    pub closed spec fn occupant_owner(&self) -> InstanceId {
        self.inv@.constant().3
    }

    pub closed spec fn key(&self) -> ProtocolKey {
        self.inv@.constant().1
    }

    pub open spec fn published(&self, write: Publication, operation: nat, first: bool) -> bool {
        &&& write.instance_id() == self.id()
        &&& write.key() == operation
        &&& write.value().occurred()
        &&& write.value().execution() == execution()
        &&& match write.value().kind() {
            EventKind::Write { location, timestamp, seq_cst } => {
                &&& location == self.key().publication.loc()
                &&& seq_cst
                &&& if first { timestamp == self.key().initial + 1 } else { self.key().initial + 1 < timestamp }
            },
            _ => false,
        }
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn owns(&self, ticket: Pending) -> bool {
        &&& ticket.wf() && ticket.instance_id() == self.instance@.id()
        &&& ticket.visit@.is_some() ==> ticket.visit@.unwrap().holds_visit(self.occupancy@.id())
    }

    pub closed spec fn owns_submission(&self, submission: Submission) -> bool {
        submission.instance_id() == self.instance@.id()
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    pub closed spec fn call_is(&self, call: Call, state: CallState) -> bool {
        call.instance_id() == self.instance@.id() && call.element() == state
    }

    /// An operation's visit is one for this hook's slot, and any such visit may replace it.
    pub(super) proof fn visit_custody(&self, ticket: Pending, visit: Tracked<Option<SlotToken>>)
        requires self.base_wf(), self.owns(ticket),
        ensures
            ticket.visit@.is_some() ==> ticket.visit@.unwrap().holds_visit(self.occupant_owner()),
            (visit@.is_some() ==> visit@.unwrap().holds_visit(self.occupant_owner())) ==> self.owns(Pending { visit, ..ticket }),
    {}

    pub proof fn submission_owner_agrees(&self, submission: Submission)
        ensures self.owns_submission(submission) == (submission.instance_id() == self.id()),
    {}

    #[inline]
    pub(super) const fn seed() -> ((seed, slot): (Tracked<ProgressSeed>, Tracked<SlotToken>))
        ensures
            forall|key: ProtocolKey| #[trigger] seed@.wf(key),
            slot@.holds_slot(seed@.occupancy.id()),
            slot@.value().is_none(),
        opens_invariants none
        no_unwind
    {
        let tracked (
            Tracked(instance), Tracked(next), Tracked(active), Tracked(active_ids), Tracked(completed), _, _,
            _, Tracked(hands), Tracked(stored), _, Tracked(awaiting), Tracked(outcomes), _, _, _,
            _, Tracked(gate), _, _, _, _, _, _, _, Tracked(unshared), _,
        ) = CompletionProgress::Instance::empty();
        let tracked journal: TraceJournal = Map::tracked_empty();
        let tracked (Tracked(sites), Tracked(issued), _, _) = ReleaseSites::Instance::initialize();
        let tracked (Tracked(occupancy), Tracked(slot), Tracked(mirror), _) = SlotOccupancy::Instance::empty();
        let tracked state = (
            ((next, active), (active_ids, completed)),
            ((((awaiting, outcomes), journal), issued), ((hands, stored), mirror)),
        );
        let tracked gate = gate.tracked_unwrap();
        let tracked unshared = unshared.tracked_unwrap();
        (Tracked(ProgressSeed { instance, sites, occupancy, state, gate, unshared }), Tracked((Some(slot), None)))
    }

    #[inline]
    pub(super) const fn new_unshared(
        Tracked(seed): Tracked<ProgressSeed>,
        Ghost(namespace): Ghost<int>,
        Ghost(key): Ghost<ProtocolKey>,
    ) -> ((ledger, gate, unshared): (Self, Tracked<FirstGate>, Tracked<UnsharedMode>))
        requires seed.wf(key),
        ensures
            ledger.base_wf(),
            !ledger.is_shared(),
            gate@.instance_id() == ledger.id(),
            unshared@.instance_id() == ledger.id(),
            ledger.namespace() == namespace,
            ledger.key() == key,
            ledger.id() == seed.id(),
            ledger.registry() == seed.sites.id(),
            ledger.occupant_owner() == seed.occupancy.id(),
        opens_invariants none
        no_unwind
    {
        let tracked ProgressSeed { instance, sites, occupancy, state, gate, unshared } = seed;
        let tracked inv = ProgressInvariant::new((instance.id(), key, sites.id(), occupancy.id()), state, namespace);
        (
            Self {
                instance: Tracked(instance),
                sites: Tracked(sites),
                occupancy: Tracked(occupancy),
                inv: Tracked(inv),
                shared: Tracked(None),
            },
            Tracked(gate),
            Tracked(unshared),
        )
    }

    #[inline(always)]
    pub(super) const fn share(self, Tracked(unshared): Tracked<UnsharedMode>) -> (ledger: Self)
        requires self.base_wf(), unshared.instance_id() == self.id(),
        ensures
            ledger.wf(),
            ledger.id() == self.id(),
            ledger.namespace() == self.namespace(),
            ledger.key() == self.key(),
            ledger.registry() == self.registry(),
            ledger.occupant_owner() == self.occupant_owner(),
            forall|ticket: Pending| #[trigger] ledger.owns(ticket) == self.owns(ticket),
            forall|submission: Submission| #[trigger] ledger.owns_submission(submission) == self.owns_submission(submission),
            forall|call: Call, state: CallState| #[trigger] ledger.call_is(call, state) == self.call_is(call, state),
        opens_invariants none
        no_unwind
    {
        let tracked shared = self.instance.borrow().share_hook(unshared);
        Self {
            instance: self.instance,
            sites: self.sites,
            occupancy: self.occupancy,
            inv: self.inv,
            shared: Tracked(Some(shared)),
        }
    }

    #[inline(always)]
    #[allow(dead_code, reason = "used by UnsharedHook in Verus builds")]
    pub(super) fn install_shared(&mut self, Tracked(shared): Tracked<SharedMode>)
        requires old(self).base_wf(), shared.instance_id() == old(self).id(),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).namespace() == old(self).namespace(),
            final(self).key() == old(self).key(),
            final(self).registry() == old(self).registry(),
            final(self).occupant_owner() == old(self).occupant_owner(),
            forall|ticket: Pending| #[trigger] final(self).owns(ticket) == old(self).owns(ticket),
            forall|submission: Submission| #[trigger] final(self).owns_submission(submission) == old(self).owns_submission(submission),
            forall|call: Call, state: CallState| #[trigger] final(self).call_is(call, state) == old(self).call_is(call, state),
        opens_invariants none
        no_unwind
    {
        self.shared = Tracked(Some(shared));
    }

    pub(super) proof fn unshared_excludes_first_claim(
        tracked &self,
        tracked unshared: &UnsharedMode,
        tracked claim: &FirstClaim,
    )
        requires
            self.base_wf(),
            unshared.instance_id() == self.id(),
            claim.instance_id() == self.id(),
        ensures false,
    {
        self.instance.borrow().unshared_excludes_first_claim(claim.value(), claim, unshared);
    }

    /// The exclusive unshared first publisher transitions the hook to shared mode and claims the first write.
    pub(super) proof fn record_first_publication(
        tracked &self,
        tracked ticket: &Pending,
        tracked permit: PublishPermit,
        write: Event,
        tracked gate: FirstGate,
        tracked unshared: UnsharedMode,
    ) -> (tracked recorded: (FirstClaim, Publication, SharedMode))
        requires
            self.base_wf(),
            self.owns(*ticket),
            ticket.element().1 == Phase::Publishing,
            permit.instance_id() == self.id(),
            permit.element() == ticket.element().0,
            gate.instance_id() == self.id(),
            unshared.instance_id() == self.id(),
        ensures
            recorded.0.instance_id() == self.id(),
            recorded.0.value() == ticket.element().0,
            recorded.1.instance_id() == self.id(),
            recorded.1.key() == ticket.element().0,
            recorded.1.value() == write,
            recorded.2.instance_id() == self.id(),
    {
        let tracked (Tracked(claim), Tracked(publication), Tracked(shared)) =
            self.instance.borrow().claim_first_unshared(
                ticket.element().0, write, &ticket.phase, gate, permit, unshared,
            );
        (claim, publication, shared)
    }

    /// A firing operation spends its only permit on the write returned by its swap.
    pub(super) proof fn record_publication(
        tracked &self,
        tracked ticket: &Pending,
        tracked permit: PublishPermit,
        write: Event,
        tracked gate: Option<FirstGate>,
        tracked previous: Option<FirstClaim>,
    ) -> (tracked recorded: (FirstClaim, Publication))
        requires
            self.wf(), self.owns(*ticket), ticket.element().1 == Phase::Publishing,
            permit.instance_id() == self.id(), permit.element() == ticket.element().0,
            gate.is_some() != previous.is_some(),
            gate.is_some() ==> gate.unwrap().instance_id() == self.id(),
            previous.is_some() ==> previous.unwrap().instance_id() == self.id(),
        ensures
            recorded.0.instance_id() == self.id(),
            (recorded.0.value() == ticket.element().0) == gate.is_some(),
            recorded.1.instance_id() == self.id(),
            recorded.1.key() == ticket.element().0,
            recorded.1.value() == write,
    {
        if gate.is_some() {
            let tracked (Tracked(claim), Tracked(publication)) = self.instance.borrow().claim_first(
                ticket.element().0, write, &ticket.phase, gate.tracked_unwrap(), permit,
                self.shared.borrow().tracked_borrow(),
            );
            (claim, publication)
        } else {
            let tracked claim = previous.tracked_unwrap();
            let tracked publication = self.instance.borrow().publish_later(
                ticket.element().0, write, claim.value(), &ticket.phase, &claim, permit,
            );
            (claim, publication)
        }
    }

    /// Two first-fire receipts of one hook cannot both exist: they name the same operation, and a
    /// receipt is unique per operation.
    pub(super) proof fn one_first_fire(tracked &self, tracked first: &mut FirstFireReceipt, tracked second: &FirstFireReceipt)
        requires
            self.wf(), old(first).instance_id() == self.id(), second.instance_id() == self.id(),
        ensures false,
    {
        self.instance.borrow().first_receipts_agree(first.element(), second.element(), &*first, second);
        first.unique(second);
    }

    pub(super) proof fn first_receipt_matches_claim(
        tracked &self, tracked first: &FirstFireReceipt, tracked claim: &FirstClaim,
    )
        requires self.wf(), first.instance_id() == self.id(), claim.instance_id() == self.id(),
        ensures first.element() == claim.value(),
    {
        self.instance.borrow().first_receipt_matches_claim(first.element(), claim.value(), first, claim);
    }

    /// No finished operation ran the callback of a refused registration.
    pub(super) proof fn refused_was_not_run(tracked &self, tracked decision: &RegistrationDecision, tracked runs: &Runs)
        requires
            self.wf(), decision.instance_id() == self.id(), runs.instance_id() == self.id(),
            !decision.element().1,
        ensures !runs.value().contains(decision.element().0),
    {
        self.instance.borrow().refused_never_ran(decision.element().0, runs.key(), runs.value(), decision, runs);
    }

    /// Two finished operations that ran the same callback are the same operation.
    pub(super) proof fn ran_once(tracked &self, id: nat, tracked a: &Runs, tracked b: &Runs)
        requires
            self.wf(), a.instance_id() == self.id(), b.instance_id() == self.id(),
            a.value().contains(id),
        ensures b.value().contains(id) <==> b.key() == a.key(),
    {
        if a.key() == b.key() {
            a.agree(b);
        } else if b.value().contains(id) {
            self.instance.borrow().ran_in_one_operation(id, a.key(), a.value(), b.key(), b.value(), a, b);
        }
    }

    #[inline]
    pub(super) fn observe_occupied(
        &self,
        Tracked(ticket): Tracked<&Pending>,
        Tracked(slot): Tracked<&mut SlotToken>,
    ) -> (placed: Tracked<Placed>)
        requires
            self.base_wf(), self.owns(*ticket),
            old(slot).holds_slot(self.occupant_owner()), old(slot).value().is_some(),
        ensures
            final(slot).holds_slot(self.occupant_owner()),
            final(slot).value() == old(slot).value(),
            placed@.instance_id() == self.id(),
            placed@.element() == old(slot).value().unwrap(),
            !ticket.callbacks().contains(placed@.element()),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked placed;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                self.occupancy.borrow().agrees(slot.0.tracked_borrow(), &state.1.1.1);
                placed = self.instance.borrow().witness_placed(
                    ticket.element().0, ticket.callbacks(), slot.value().unwrap(), &ticket.held, &state.1.1.0.1,
                );
            }
        });
        Tracked(placed)
    }

    /// Opens the right of one `register` or `fire`. Beginning an operation makes it busy, and only
    /// finishing that operation releases it.
    #[inline]
    pub(super) fn open_call(&self) -> (call: Tracked<Call>)
        requires self.base_wf(),
        ensures self.call_is(call@, CallState::idle()),
        opens_invariants none
        no_unwind
    {
        Tracked(self.instance.borrow().open_call())
    }

    proof fn take_call(tracked &self, tracked call: &mut Call) -> (tracked taken: Call)
        ensures taken == *old(call),
    {
        let tracked mut taken = self.instance.borrow().open_call();
        tracked_swap(call, &mut taken);
        taken
    }

    /// Counts the operation that is about to begin among those that may claim the slot.
    proof fn enter(
        tracked &self,
        tracked next: &CompletionProgress::next,
        tracked active: &CompletionProgress::active_ids,
        tracked completed: &CompletionProgress::completed,
        tracked mirror: &mut SlotOccupancy::mirror,
    ) -> (tracked visit: Option<SlotToken>)
        requires
            next.instance_id() == self.id(), active.instance_id() == self.id(), completed.instance_id() == self.id(),
            old(mirror).instance_id() == self.occupant_owner(), self.base_wf(),
            old(mirror).value().1 == active.value().len(),
        ensures
            visit.is_some(), visit.unwrap().holds_visit(self.occupant_owner()),
            final(mirror).instance_id() == self.occupant_owner(),
            final(mirror).value() == (old(mirror).value().0, active.value().insert(next.value()).len()),
    {
        self.instance.borrow().tracked_operations(next, active, completed);
        let tracked visit = self.occupancy.borrow().enter(mirror);
        Some((None, Some(visit)))
    }

    /// Takes the visit of the finishing operation back.
    proof fn leave(
        tracked &self,
        id: nat,
        tracked phase: &CompletionProgress::pending,
        tracked visit: SlotToken,
        tracked active: &CompletionProgress::active_ids,
        tracked mirror: &mut SlotOccupancy::mirror,
    )
        requires
            phase.instance_id() == self.id(), phase.element() == (id, Phase::Returning),
            active.instance_id() == self.id(), visit.holds_visit(self.occupant_owner()),
            old(mirror).instance_id() == self.occupant_owner(), self.base_wf(),
            old(mirror).value().1 == active.value().len(),
        ensures
            final(mirror).instance_id() == self.occupant_owner(),
            final(mirror).value() == (old(mirror).value().0, active.value().remove(id).len()),
    {
        self.instance.borrow().returning_is_active(id, active, phase);
        self.occupancy.borrow().leave(mirror, visit.1.tracked_unwrap());
    }

    #[inline]
    pub(super) fn begin_registration<T>(&self, Tracked(call): Tracked<&mut Call>, Ghost(offered): Ghost<T>)
        -> ((operation, submission, offer, site, started): StartedRegistration<T>)
        requires self.base_wf(), self.call_is(*old(call), CallState::idle()),
        ensures
            self.call_is(*final(call), CallState::busy(operation@.element().0)),
            self.owns(operation@),
            operation@.element().1 == Phase::Registering,
            operation@.callbacks() == Set::empty().insert(operation@.element().0),
            operation@.ran().is_empty(),
            operation@.visit@.is_some(),
            self.owns_submission(submission@),
            submission@.element() == operation@.element().0,
            offer@.names(self.id(), operation@.element().0, offered),
            site@.wf(),
            site@.instance.id() == self.registry(),
            site@.site.element() == operation@.element().0,
            started@.instance_id() == self.id(),
            started@.element() == operation@.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked operation;
        let tracked submission;
        let tracked offer;
        let tracked site;
        let tracked started;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked idle = self.take_call(call);
                let tracked visit = self.enter(&state.0.0.0, &state.0.1.0, &state.0.1.1, &mut state.1.1.1);
                let tracked value = Shared::new(FracGhost::new(offered));
                let tracked (Tracked(busy), Tracked(op), Tracked(hand), Tracked(item), Tracked(registration), Tracked(name), Tracked(ran)) = self.instance.borrow().begin_registration(
                    value@.id(), &mut state.0.0.0, &mut state.0.0.1, &mut state.0.1.0, idle, &mut state.1.1.0.0, &mut state.1.0.0.0.0,
                );
                let tracked permit = self.sites.borrow().open(&mut state.1.0.1);
                site = ReleaseSite { instance: self.sites.borrow().clone(), site: permit };
                *call = busy;
                operation = Pending { phase: op, held: hand, ran, visit: Tracked(visit) };
                submission = item;
                offer = Offer { name, value };
                started = registration;
            }
        });
        (Tracked(operation), Tracked(submission), Tracked(offer), Tracked(site), Tracked(started))
    }

    #[inline]
    pub(super) fn begin_fire(&self, Tracked(call): Tracked<&mut Call>) -> ((operation, site, permit): (Tracked<Pending>, Tracked<RecordedSite>, Tracked<PublishPermit>))
        requires self.wf(), self.call_is(*old(call), CallState::idle()),
        ensures
            self.call_is(*final(call), CallState::busy(operation@.element().0)),
            self.owns(operation@), operation@.element().1 == Phase::Publishing, operation@.callbacks().is_empty(),
            operation@.ran().is_empty(),
            operation@.visit@.is_some(),
            site@.instance_id() == self.registry(), site@.element() == (operation@.element().0, None),
            permit@.instance_id() == self.id(), permit@.element() == operation@.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked operation;
        let tracked unused;
        let tracked permit;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked idle = self.take_call(call);
                let tracked visit = self.enter(&state.0.0.0, &state.0.1.0, &state.0.1.1, &mut state.1.1.1);
                let tracked (Tracked(busy), Tracked(phase), Tracked(held), Tracked(ran), Tracked(right)) = self.instance.borrow().begin_fire(
                    &mut state.0.0.0, &mut state.0.0.1, &mut state.0.1.0, idle, &mut state.1.1.0.0,
                    self.shared.borrow().tracked_borrow(),
                );
                *call = busy;
                operation = Pending { phase, held, ran, visit: Tracked(visit) };
                permit = right;
                let tracked site = self.sites.borrow().open(&mut state.1.0.1);
                unused = self.sites.borrow().record(site.element(), None, site);
            }
        });
        (Tracked(operation), Tracked(unused), Tracked(permit))
    }

    #[inline]
    #[allow(dead_code, reason = "used by UnsharedHook in Verus builds")]
    pub(super) fn begin_first_fire(
        &self,
        Tracked(call): Tracked<&mut Call>,
        Tracked(unshared): Tracked<&UnsharedMode>,
    ) -> ((operation, site, permit): (Tracked<Pending>, Tracked<RecordedSite>, Tracked<PublishPermit>))
        requires
            self.base_wf(),
            self.call_is(*old(call), CallState::idle()),
            unshared.instance_id() == self.id(),
        ensures
            self.call_is(*final(call), CallState::busy(operation@.element().0)),
            self.owns(operation@), operation@.element().1 == Phase::Publishing, operation@.callbacks().is_empty(),
            operation@.ran().is_empty(),
            operation@.visit@.is_some(),
            site@.instance_id() == self.registry(), site@.element() == (operation@.element().0, None),
            permit@.instance_id() == self.id(), permit@.element() == operation@.element().0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked operation;
        let tracked unused;
        let tracked permit;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked idle = self.take_call(call);
                let tracked visit = self.enter(&state.0.0.0, &state.0.1.0, &state.0.1.1, &mut state.1.1.1);
                let tracked (Tracked(busy), Tracked(phase), Tracked(held), Tracked(ran), Tracked(right)) = self.instance.borrow().begin_first_fire(
                    &mut state.0.0.0, &mut state.0.0.1, &mut state.0.1.0, idle, &mut state.1.1.0.0,
                    unshared,
                );
                *call = busy;
                operation = Pending { phase, held, ran, visit: Tracked(visit) };
                permit = right;
                let tracked site = self.sites.borrow().open(&mut state.1.0.1);
                unused = self.sites.borrow().record(site.element(), None, site);
            }
        });
        (Tracked(operation), Tracked(unused), Tracked(permit))
    }

    #[inline]
    fn invoked<T, C: FnOnce(T)>(
        &self,
        Tracked(ticket): Tracked<Pending>,
        Tracked(submission): Tracked<Submission>,
        Tracked(claim): Tracked<&FirstClaim>,
        Ghost(runner): Ghost<C>,
        Ghost(entry): Ghost<Entry<T>>,
    ) -> ((remaining, receipt): (Tracked<Pending>, Tracked<Invoked>))
        requires
            call_ensures(runner, (entry.value(),), ()),
            entry.permit() == submission,
            claim.instance_id() == self.id(),
            self.base_wf(),
            self.owns(ticket),
            ticket.element().1 == Phase::Invoking,
            self.owns_submission(submission),
            ticket.callbacks().contains(submission.element()),
        ensures
            self.owns(remaining@), remaining@.element() == ticket.element(),
            remaining@.callbacks() == ticket.callbacks().remove(submission.element()),
            remaining@.ran() == ticket.ran().insert(submission.element()),
            remaining@.visit == ticket.visit,
            receipt@.instance_id() == self.id(), receipt@.element() == submission.element(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked remaining;
        let tracked receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked (Tracked(held), Tracked(invoked), Tracked(ran)) = self.instance.borrow().invoke_callback(
                    ticket.element().0, submission.element(), ticket.callbacks(), claim.value(), ticket.ran(),
                    ticket.held, &mut state.1.1.0.0,
                    submission, &mut state.1.0.0.0.0, &mut state.1.0.0.0.1, claim, ticket.ran,
                );
                remaining = Pending { phase: ticket.phase, held, ran, visit: ticket.visit };
                receipt = invoked;
            }
        });
        (Tracked(remaining), Tracked(receipt))
    }

    #[inline]
    pub(super) fn place(
        &self,
        Tracked(ticket): Tracked<Pending>,
        Tracked(slot): Tracked<&mut SlotToken>,
        Ghost(occupant): Ghost<Option<nat>>,
    ) -> (remaining: Tracked<Pending>)
        requires
            self.base_wf(),
            self.owns(ticket),
            old(slot).holds_slot(self.occupant_owner()),
            occupant.is_some() ==> old(slot).value().is_none() && ticket.callbacks().contains(occupant.unwrap()),
        ensures
            self.owns(remaining@), remaining@.element() == ticket.element(),
            final(slot).holds_slot(self.occupant_owner()),
            final(slot).value() == if occupant.is_some() { occupant } else { old(slot).value() },
            remaining@.callbacks() == if occupant.is_some() { ticket.callbacks().remove(occupant.unwrap()) } else { ticket.callbacks() },
            remaining@.ran() == ticket.ran(),
            remaining@.visit == ticket.visit,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked remaining;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                if occupant.is_some() {
                    self.occupancy.borrow().agrees(slot.0.tracked_borrow(), &state.1.1.1);
                    let tracked held = self.instance.borrow().deposit(
                        ticket.element().0, occupant.unwrap(), ticket.callbacks(),
                        ticket.held, &mut state.1.1.0.0, &mut state.1.1.0.1,
                    );
                    self.occupancy.borrow().set(occupant, slot.0.tracked_borrow_mut(), &mut state.1.1.1);
                    remaining = Pending { phase: ticket.phase, held, ran: ticket.ran, visit: ticket.visit };
                } else {
                    remaining = ticket;
                }
            }
        });
        Tracked(remaining)
    }

    #[inline]
    pub(super) fn take(
        &self,
        Tracked(ticket): Tracked<Pending>,
        Tracked(slot): Tracked<&mut SlotToken>,
    ) -> (remaining: Tracked<Pending>)
        requires self.base_wf(), self.owns(ticket), old(slot).holds_slot(self.occupant_owner()),
        ensures
            self.owns(remaining@), remaining@.element() == ticket.element(),
            final(slot).holds_slot(self.occupant_owner()), final(slot).value().is_none(),
            old(slot).value().is_some() ==> !ticket.callbacks().contains(old(slot).value().unwrap()),
            remaining@.callbacks() == if old(slot).value().is_some() {
                ticket.callbacks().insert(old(slot).value().unwrap())
            } else { ticket.callbacks() },
            remaining@.ran() == ticket.ran(),
            remaining@.visit == ticket.visit,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked remaining;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                if slot.value().is_some() {
                    self.occupancy.borrow().agrees(slot.0.tracked_borrow(), &state.1.1.1);
                    let tracked held = self.instance.borrow().withdraw(
                        ticket.element().0, slot.value().unwrap(), ticket.callbacks(),
                        ticket.held, &mut state.1.1.0.0, &mut state.1.1.0.1,
                    );
                    self.occupancy.borrow().set(None, slot.0.tracked_borrow_mut(), &mut state.1.1.1);
                    remaining = Pending { phase: ticket.phase, held, ran: ticket.ran, visit: ticket.visit };
                } else {
                    remaining = ticket;
                }
            }
        });
        Tracked(remaining)
    }

    #[inline]
    pub(super) fn advance(
        &self,
        Tracked(ticket): Tracked<Pending>,
        Ghost(phase): Ghost<Phase>,
    ) -> (advanced: Tracked<Pending>)
        requires self.base_wf(), self.owns(ticket), advances(ticket.element().1, phase),
        ensures self.owns(advanced@), advanced@.element() == (ticket.element().0, phase), advanced@.callbacks() == ticket.callbacks(), advanced@.ran() == ticket.ran(), advanced@.visit == ticket.visit,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked advanced;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let tracked next = self.instance.borrow().advance(
                    ticket.element().0, ticket.element().1, phase, &mut state.0.0.1, ticket.phase,
                );
                advanced = Pending { phase: next, held: ticket.held, ran: ticket.ran, visit: ticket.visit };
            }
        });
        Tracked(advanced)
    }

    pub(super) proof fn completed_at_cut(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        operation: nat,
        tracked latest: Option<&RecordedSite>,
        tracked occupant: Option<&SlotToken>,
        tracked decision: Option<&RegistrationDecision>,
        tracked first: Option<&FirstFireReceipt>,
    ) -> (tracked cut: CompletedCalls)
        requires self.wf(),
            occupant.is_some() ==> occupant.unwrap().holds_slot(self.occupant_owner())
                || occupant.unwrap().holds_visit(self.occupant_owner()),
            decision.is_some() ==> decision.unwrap().instance_id() == self.id(),
            first.is_some() ==> first.unwrap().instance_id() == self.id(),
            latest.is_some() ==> {
                &&& latest.unwrap().instance_id() == self.registry()
                &&& latest.unwrap().element().0 == operation
            },
        ensures
            forall|id: nat| #![trigger cut.active.contains(id)] #![trigger cut.completed.contains(id)] {
                &&& (id < cut.issued) == (cut.active.contains(id) || cut.completed.contains(id))
                &&& !(cut.active.contains(id) && cut.completed.contains(id))
            },
            occupant.is_some() && occupant.unwrap().1.is_some() ==> !cut.active.is_empty(),
            occupant.is_some() && cut.active.is_empty() ==> cut.callbacks == match occupant.unwrap().value() {
                Some(callback) => Set::empty().insert(callback),
                None => Set::empty(),
            },
            decision.is_some() ==> {
                &&& cut.completed.contains(decision.unwrap().element().0)
                &&& !cut.active.contains(decision.unwrap().element().0)
            },
            first.is_some() ==> {
                &&& cut.completed.contains(first.unwrap().element())
                &&& !cut.active.contains(first.unwrap().element())
            },
            decision.is_some() && !cut.callbacks.contains(decision.unwrap().element().0) ==> {
                let (id, accepted) = decision.unwrap().element();
                &&& cut.outcomes.dom().contains(id)
                &&& cut.outcomes[id] == accepted
            },
            decision.is_some() && decision.unwrap().element().1 && cut.active.is_empty()
                && !cut.callbacks.contains(decision.unwrap().element().0) ==> cut.run.is_some(),
            cut.run.is_some() ==> {
                &&& decision.is_some()
                &&& cut.run.unwrap().instance_id() == self.id()
                &&& cut.run.unwrap().value().contains(decision.unwrap().element().0)
                &&& cut.completed.contains(cut.run.unwrap().key())
            },
            cut.active.is_empty() && operation < cut.issued ==> cut.matched_operation,
            cut.active.is_empty() && latest.is_some() && latest.unwrap().element().1.is_some() ==> {
                &&& cut.registrar.is_some()
                &&& latest.unwrap().element().1 == Some(cut.registrar.unwrap().unlocked.element())
            },
            cut.fired.is_some() ==> cut.fired.unwrap().first && cut.fired.unwrap().valid(self.key()),
            cut.fired.is_some() == first.is_some(),
            cut.first_operation.is_some() == first.is_some(),
            first.is_some() ==> cut.first_operation == Some(first.unwrap().element()),
            cut.registrar.is_some() ==> {
                &&& cut.registrar.unwrap().valid(self.key())
                &&& cut.registrar.unwrap().unlocked.element().owner.operation == operation
            },
        opens_invariants [self.namespace()]
    {
        let tracked cut;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            let tracked next = &state.0.0.0;
            let tracked active = &state.0.1.0;
            let tracked completed = &state.0.1.1;
            let tracked awaiting = &state.1.0.0.0.0;
            if occupant.is_some() {
                let tracked current = *occupant.tracked_borrow();
                if current.1.is_some() {
                    self.occupancy.borrow().visited(&state.1.1.1, current.1.tracked_borrow());
                } else {
                    self.occupancy.borrow().agrees(current.0.tracked_borrow(), &state.1.1.1);
                    self.instance.borrow().terminal_occupant(active, &state.1.1.0.1, awaiting);
                }
            }
            let tracked outcomes = &state.1.0.0.0.1;
            self.instance.borrow().tracked_operations(next, active, completed);
            if decision.is_some() {
                let tracked finished = *decision.tracked_borrow();
                let (id, accepted) = finished.element();
                self.instance.borrow().completed_registration(id, accepted, completed, awaiting, outcomes, finished);
            }
            let tracked run = if decision.is_some() && decision.unwrap().element().1
                && active.value().is_empty() && !awaiting.value().contains(decision.unwrap().element().0)
            {
                let id = decision.unwrap().element().0;
                let tracked (_, Tracked(runs), _) = self.instance.borrow().witness_run(id, active, completed, outcomes);
                Some(runs)
            } else {
                None
            };
            self.instance.borrow().has_finished(operation, next, active, completed);
            let tracked sites = self.sites.borrow();
            if latest.is_some() {
                let tracked physical = *latest.tracked_borrow();
                sites.recorded_site_was_issued(physical.element(), &state.1.0.1, physical);
            }
            let tracked journal = &state.1.0.0.1;
            let matched = journal.dom().contains(operation);
            let tracked registrar = if matched {
                let tracked receipt = copy_call(journal.tracked_borrow(operation));
                if latest.is_some() {
                    let tracked physical = *latest.tracked_borrow();
                    sites.agrees(physical.element(), receipt.site.element(), physical, &receipt.site);
                }
                if receipt.recheck.is_some() {
                    Some(receipt.recheck.tracked_unwrap())
                } else {
                    None
                }
            } else {
                None
            };
            let first_operation;
            let tracked fired = if first.is_some() {
                let tracked first = *first.tracked_borrow();
                let id = first.element();
                self.instance.borrow().finished_first_fire(id, completed, first);
                let tracked receipt = copy_call(journal.tracked_borrow(id));
                first_operation = Some(receipt.id);
                Some(receipt.fire.tracked_unwrap())
            } else {
                first_operation = None;
                None
            };
            cut = CompletedCalls {
                issued: next.value(), active: active.value(), completed: completed.value().dom(), callbacks: awaiting.value(), outcomes: outcomes.value(),
                matched_operation: matched, fired, registrar, first_operation, run,
            };
        });
        cut
    }

    #[inline]
    pub(super) fn finish(
        &self,
        Tracked(call): Tracked<&mut Call>,
        Tracked(ticket): Tracked<Pending>,
        Tracked(receipt): Tracked<RecordedCall>,
        Tracked(publication): Tracked<Option<&Publication>>,
        Tracked(registration): Tracked<Option<ReturningRegistration>>,
        Tracked(claim): Tracked<Option<FirstClaim>>,
    ) -> ((decision, fire, runs): FinishedOperation)
        requires self.base_wf(), self.owns(ticket), ticket.element().1 == Phase::Returning,
            ticket.visit@.is_some(),
            self.call_is(*old(call), CallState::busy(ticket.element().0)),
            receipt.valid(self.key(), self.registry(), ticket.element().0),
            receipt.fire.is_some() == publication.is_some(),
            publication.is_some() ==> {
                &&& self.published(*publication.unwrap(), ticket.element().0, receipt.first_fire())
                &&& publication.unwrap().value() == receipt.fire.unwrap().publication
            },
            receipt.first_fire() ==> {
                &&& claim.is_some()
                &&& claim.unwrap().instance_id() == self.id()
                &&& claim.unwrap().value() == ticket.element().0
            },
            registration.is_some() ==> !receipt.first_fire(),
            if registration.is_some() {
                let (started, refused) = registration.unwrap();
                &&& started.instance_id() == self.id() && started.element() == ticket.element().0
                &&& if refused.is_some() {
                    &&& self.owns_submission(refused.unwrap())
                    &&& refused.unwrap().element() == ticket.element().0
                    &&& ticket.callbacks() =~= Set::empty().insert(ticket.element().0)
                } else { ticket.callbacks().is_empty() }
            } else { ticket.callbacks().is_empty() },
        ensures
            self.call_is(*final(call), CallState::done(ticket.element().0)),
            decision@.is_some() == registration.is_some(),
            decision@.is_some() ==> {
                &&& decision@.unwrap().instance_id() == self.id()
                &&& decision@.unwrap().element() == (ticket.element().0, registration.unwrap().1.is_none())
            },
            fire@.is_some() == receipt.first_fire(),
            fire@.is_some() ==> {
                &&& fire@.unwrap().instance_id() == self.id()
                &&& fire@.unwrap().element() == ticket.element().0
            },
            runs@.instance_id() == self.id(),
            runs@.key() == ticket.element().0, runs@.value() == ticket.ran(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked decision;
        let tracked fire;
        let tracked runs;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            proof {
                let id = ticket.element().0;
                let old_entries = state.1.0.0.1;
                let old_completed = state.0.1.1.value();
                let first_fire = receipt.first_fire();
                let recorded = receipt;
                let tracked busy = self.take_call(call);
                self.leave(id, &ticket.phase, ticket.visit.get().tracked_unwrap(), &state.0.1.0, &mut state.1.1.1);
                if registration.is_some() {
                    fire = None;
                    let tracked (started, refused) = registration.tracked_unwrap();
                    if refused.is_some() {
                        let tracked refused = refused.tracked_unwrap();
                        let tracked rejected = self.instance.borrow().finish_refusal(
                            id, ticket.ran(), &mut state.0.0.1, &mut state.0.1.0, &mut state.0.1.1, busy,
                            ticket.phase, ticket.held, &mut state.1.1.0.0, refused,
                            &mut state.1.0.0.0.0, &mut state.1.0.0.0.1, &started, ticket.ran,
                        );
                        let tracked (Tracked(done), Tracked(d), Tracked(r)) = rejected;
                        decision = Some(d);
                        runs = r;
                        *call = done;
                    } else {
                        let tracked accepted = self.instance.borrow().finish_acceptance(
                            id, ticket.ran(), &mut state.0.0.1, &mut state.0.1.0, &mut state.0.1.1, busy,
                            ticket.phase, ticket.held, &mut state.1.1.0.0, &started, ticket.ran,
                        );
                        let tracked (Tracked(done), Tracked(d), Tracked(r)) = accepted;
                        decision = Some(d);
                        runs = r;
                        *call = done;
                    }
                } else if first_fire {
                    let tracked completed = self.instance.borrow().finish_first_fire(
                        id, ticket.ran(), &mut state.0.0.1, &mut state.0.1.0, &mut state.0.1.1, busy, ticket.phase, ticket.held, &mut state.1.1.0.0,
                        claim.tracked_borrow(), ticket.ran,
                    );
                    let tracked (Tracked(done), Tracked(d), Tracked(r)) = completed;
                    fire = Some(d);
                    runs = r;
                    *call = done;
                    decision = None;
                } else {
                    let tracked (Tracked(done), Tracked(r)) = self.instance.borrow().finish(
                        id, ticket.ran(), &mut state.0.0.1, &mut state.0.1.0, &mut state.0.1.1, busy, ticket.phase, ticket.held, &mut state.1.1.0.0,
                        ticket.ran,
                    );
                    runs = r;
                    *call = done;
                    decision = None;
                    fire = None;
                }
                let tracked journal = &mut state.1.0.0.1;
                journal.tracked_insert(id, save_call(receipt));
                assert(journal.dom() =~= state.0.1.1.value().dom());
                assert(saved_contents(journal[id]) == recorded);
                assert(publication.is_some() ==> saved_contents(journal[id]).fire.unwrap().publication == publication.unwrap().value());
                assert forall|operation: nat| #[trigger] journal.dom().contains(operation)
                    implies {
                        let call = saved_contents(journal[operation]);
                        &&& call.valid(self.key(), self.registry(), operation)
                        &&& call.first_fire() == state.0.1.1.value()[operation]
                    } by {
                    if operation != id {
                        assert(old_entries.dom().contains(operation));
                        assert(journal[operation] == old_entries[operation]);
                        assert(state.0.1.1.value()[operation] == old_completed[operation]);
                    }
                }
            }
        });
        (Tracked(decision), Tracked(fire), Tracked(runs))
    }

    #[inline]
    #[allow(clippy::unnecessary_unwrap, reason = "a match on the option would move the enum, which the VIR audit scopes by function")]
    pub(super) fn deliver<R, T, C: FnOnce(T)>(
        &self,
        ticket: Tracked<Pending>,
        result: R,
        pending: Option<Entry<T>>,
        Tracked(claim): Tracked<&Option<FirstClaim>>,
        runner: C,
    ) -> ((returned, called, completed, receipt): Delivered<R, T>)
        requires
            self.base_wf(),
            self.owns(ticket@),
            pending.is_some() ==> (*claim).is_some() && (*claim).unwrap().instance_id() == self.id(),
            ticket@.element().1 == if pending.is_some() { Phase::Invoking } else { Phase::Returning },
            valid_callback(self.id(), pending),
            pending.is_some() ==> {
                &&& self.owns_submission(pending.unwrap().permit())
                &&& ticket@.callbacks().contains(pending.unwrap().permit().element())
                &&& call_requires(runner, (pending.unwrap().value(),))
            },
        ensures
            returned == result,
            self.owns(completed@),
            completed@.element() == (ticket@.element().0, Phase::Returning),
            completed@.callbacks() =~= ticket@.callbacks().difference(callback_set(pending)),
            completed@.ran() == ticket@.ran().union(callback_set(pending)),
            completed@.visit == ticket@.visit,
            called@ == identity(pending),
            called@.is_some() ==> call_ensures(runner, (called@.unwrap().0,), ()),
            receipt@.is_some() == pending.is_some(),
            receipt@.is_some() ==> {
                &&& receipt@.unwrap().instance_id() == self.id()
                &&& receipt@.unwrap().element() == pending.unwrap().permit().element()
                &&& receipt@.unwrap().offer.names(self.id(), called@.unwrap().1, called@.unwrap().0)
            },
        opens_invariants any
    {
        if pending.is_some() {
            let entry = pending.unwrap();
            let ghost id = entry.permit().element();
            let ghost whole = entry;
            let (value, permit, Tracked(offer)) = entry.into_parts();
            let ghost invoked = value;
            let ghost witness = runner;
            runner(value);
            let (ticket, Tracked(receipt)) = self.invoked::<T, C>(
                ticket, permit, Tracked(claim.tracked_borrow()), Ghost(witness), Ghost(whole),
            );
            let ticket = self.advance(ticket, Ghost(Phase::Returning));
            (result, Ghost(Some((invoked, id))), ticket, Tracked(Some(Ran { receipt, offer })))
        } else {
            (result, Ghost(None), ticket, Tracked(None))
        }
    }
}

} // verus!
