// verus: proven
//! Authenticates the typed publication at each logical queue ticket.

use super::front_history::FrontMessage;
use crate::queues::chunk::compact_payload::ParkingMark;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

tokenized_state_machine! { publication_tickets {
    fields {
        #[sharding(variable)]
        pub next: int,

        #[sharding(persistent_set)]
        pub issued: Set<(int, Ghost<Loc>)>,
    }

    init! {
        initialize() {
            init next = 0;
            init issued = Set::empty();
        }
    }

    transition! {
        append(ticket: int, identity: Ghost<Loc>) {
            require ticket == pre.next;
            add issued (union)= set { (ticket, identity) };
            update next = ticket + 1;
        }
    }

    property! {
        agrees(a: (int, Ghost<Loc>), b: (int, Ghost<Loc>)) {
            have issued >= set { a };
            have issued >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    #[invariant]
    pub fn issued_in_range(&self) -> bool {
        &&& 0 <= self.next
        &&& forall |entry: (int, Ghost<Loc>)| #[trigger] self.issued.contains(entry) ==>
            0 <= entry.0 < self.next
    }

    #[invariant]
    pub fn unique_ticket(&self) -> bool {
        forall |a: (int, Ghost<Loc>), b: (int, Ghost<Loc>)|
            #![trigger self.issued.contains(a), self.issued.contains(b)]
            self.issued.contains(a) && self.issued.contains(b) && a.0 == b.0 ==> a == b
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(append)]
    fn append_inductive(pre: Self, post: Self, ticket: int, identity: Ghost<Loc>) {}
}}

objective_tokens!(publication_tickets { next, issued });

/// The identity and contents of one real slot publication.
pub ghost struct Publication<R, V> {
    pub ticket: int,
    pub cell: CellId,
    pub message: FrontMessage<V>,
    pub payload: R,
}

pub(in crate::queues) type PublicationInstance = publication_tickets::Instance;
pub(in crate::queues) type PublicationRegistry = publication_tickets::next;

/// Authenticated in-flight storage. Only the shared queue owns this packet.
pub(in crate::queues) type StoredPublication<R, V> = (
    publication_tickets::issued, GhostVarAuth<Publication<R, V>>,
);

pub tracked struct EnqueuedPublication<R, V> {
    instance: PublicationInstance,
    ticket: publication_tickets::issued,
    snapshot: GhostVar<Publication<R, V>>,
}

pub(in crate::queues) tracked struct ClaimedPublication<R, V> {
    ticket: publication_tickets::issued,
    snapshot: GhostVarAuth<Publication<R, V>>,
}

pub(in crate::queues) open spec fn registry_matches(
    registry: PublicationRegistry, instance: InstanceId, next: int,
) -> bool {
    registry.instance_id() == instance && registry.value() == next
}

pub(in crate::queues) open spec fn stored_matches<R, V>(
    stored: StoredPublication<R, V>, registry: InstanceId, record: Publication<R, V>,
) -> bool {
    &&& stored.0.instance_id() == registry
    &&& stored.0.element().0 == record.ticket
    &&& stored.0.element().1@ == stored.1.id()
    &&& stored.1@ == record
}

pub(in crate::queues) open spec fn stored_matches_item<R, V>(
    stored: StoredPublication<R, V>,
    registry: InstanceId,
    ticket: int,
    cell: CellId,
    payload: R,
    same_item: spec_fn(R, R) -> bool,
) -> bool {
    &&& stored.0.instance_id() == registry
    &&& stored.0.element().0 == ticket
    &&& stored.0.element().1@ == stored.1.id()
    &&& stored.1@.ticket == ticket
    &&& stored.1@.cell == cell
    &&& same_item(stored.1@.payload, payload)
}

impl<R, V> EnqueuedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.instance.id() == self.ticket.instance_id()
            && self.ticket.element().0 == self.snapshot@.ticket && self.ticket.element().1@ == self.snapshot.id()
    }
}

impl<R, V> ClaimedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.ticket.element().0 == self.snapshot@.ticket && self.ticket.element().1@ == self.snapshot.id()
    }

    pub(in crate::queues) proof fn agrees_with(tracked &self, tracked other: &EnqueuedPublication<R, V>)
        requires
            self.registry() == other.registry(),
            self.record().ticket == other.record().ticket,
        ensures self.record() == other.record(),
    {
        use_type_invariant(self);
        use_type_invariant(other);
        other.instance.agrees(self.ticket.element(), other.ticket.element(), &self.ticket, &other.ticket);
        self.snapshot.agree(&other.snapshot);
    }
}

/// The record kept in the registry for a ticket is the one its offer carries.
pub(in crate::queues) proof fn stored_agrees_with<R, V>(
    tracked stored: &StoredPublication<R, V>, tracked other: &EnqueuedPublication<R, V>,
)
    requires
        stored.0.instance_id() == other.registry(),
        stored.1@.ticket == other.record().ticket,
        stored.0.element().0 == stored.1@.ticket,
        stored.0.element().1@ == stored.1.id(),
    ensures stored.1@ == other.record(),
{
    use_type_invariant(other);
    other.instance.agrees(stored.0.element(), other.ticket.element(), &stored.0, &other.ticket);
    stored.1.agree(&other.snapshot);
}

pub(in crate::queues) proof fn empty_registry()
    -> (tracked registry: (PublicationInstance, PublicationRegistry))
    ensures registry_matches(registry.1, registry.0.id(), 0),
{
    let tracked (Tracked(instance), Tracked(next), _) = publication_tickets::Instance::initialize();
    (instance, next)
}

pub(in crate::queues) proof fn record_publication<R, V>(
    tracked instance: &PublicationInstance, tracked registry: &mut PublicationRegistry,
    record: Publication<R, V>,
) -> (tracked result: (StoredPublication<R, V>, EnqueuedPublication<R, V>))
    requires registry_matches(*old(registry), instance.id(), record.ticket),
    ensures
        registry_matches(*final(registry), instance.id(), record.ticket + 1),
        stored_matches(result.0, instance.id(), record),
        result.1.record() == record, result.1.registry() == instance.id(),
{
    let tracked (auth, snapshot) = GhostVarAuth::new(record);
    let tracked ticket = instance.append(record.ticket, Ghost(auth.id()), registry);
    ((ticket, auth), EnqueuedPublication { instance: instance.clone(), ticket, snapshot })
}

pub(in crate::queues) proof fn claim_publication<R, V>(
    tracked stored: StoredPublication<R, V>, registry: InstanceId, record: Publication<R, V>,
) -> (tracked claim: ClaimedPublication<R, V>)
    requires stored_matches(stored, registry, record),
    ensures claim.registry() == registry, claim.record() == record,
{
    let tracked (ticket, snapshot) = stored;
    ClaimedPublication { ticket, snapshot }
}

pub(in crate::queues) proof fn claim_publication_item<R, V>(
    tracked stored: StoredPublication<R, V>,
    registry: InstanceId,
    ticket: int,
    cell: CellId,
    payload: R,
    same_item: spec_fn(R, R) -> bool,
) -> (tracked claim: ClaimedPublication<R, V>)
    requires stored_matches_item(stored, registry, ticket, cell, payload, same_item),
    ensures
        claim.registry() == registry,
        claim.record() == stored.1@,
        claim.record().ticket == ticket,
        claim.record().cell == cell,
        same_item(claim.record().payload, payload),
{
    let tracked (ticket_tok, snapshot) = stored;
    ClaimedPublication { ticket: ticket_tok, snapshot }
}

pub(in crate::queues) proof fn unclaim_publication<R, V>(
    tracked claim: ClaimedPublication<R, V>,
) -> (tracked stored: StoredPublication<R, V>)
    ensures
        stored.0.instance_id() == claim.registry(),
        stored.0.element().0 == claim.record().ticket,
        stored.0.element().1@ == stored.1.id(),
        stored.1@ == claim.record(),
{
    use_type_invariant(&claim);
    let tracked ClaimedPublication { ticket, snapshot } = claim;
    (ticket, snapshot)
}

// A free flag may be read many times, but each release stamp has only one parking mark.
tokenized_state_machine! { release_marks {
    fields {
        #[sharding(variable)]
        pub latest: (nat, Ghost<Option<ParkingMark>>),

        #[sharding(persistent_set)]
        pub observed: Set<(nat, Ghost<Option<ParkingMark>>)>,
    }

    init! {
        initialize(stamp: nat) {
            init latest = (stamp, Ghost(None));
            init observed = Set::empty();
        }
    }

    transition! {
        publish(entry: (nat, Ghost<Option<ParkingMark>>)) {
            require entry.0 > pre.latest.0;
            update latest = entry;
            add observed (union)= set { entry };
        }
    }

    transition! {
        acquire(entry: (nat, Ghost<Option<ParkingMark>>)) {
            require entry == pre.latest;
            add observed (union)= set { entry };
        }
    }

    property! {
        agrees(a: (nat, Ghost<Option<ParkingMark>>), b: (nat, Ghost<Option<ParkingMark>>)) {
            have observed >= set { a };
            have observed >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    #[invariant]
    pub fn current(&self) -> bool {
        forall |entry: (nat, Ghost<Option<ParkingMark>>)| #[trigger] self.observed.contains(entry)
            ==> entry.0 < self.latest.0 || entry == self.latest
    }

    #[invariant]
    pub fn unique_mark(&self) -> bool {
        forall |a: (nat, Ghost<Option<ParkingMark>>), b: (nat, Ghost<Option<ParkingMark>>)|
            #![trigger self.observed.contains(a), self.observed.contains(b)]
            self.observed.contains(a) && self.observed.contains(b) && a.0 == b.0 ==> a == b
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, stamp: nat) {}

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, entry: (nat, Ghost<Option<ParkingMark>>)) {}

    #[inductive(acquire)]
    fn acquire_inductive(pre: Self, post: Self, entry: (nat, Ghost<Option<ParkingMark>>)) {}
}}

} // verus!

mod release_mark_tokens {
    use super::release_marks;

    euhedral_weak_memory::objective_tokens!(release_marks {
        Instance,
        latest,
        observed
    });
}
