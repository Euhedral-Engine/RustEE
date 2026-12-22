// verus: proven
//! Authenticates the typed publication at each logical queue ticket.

use super::front_history::FrontMessage;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};

verus! {

tokenized_state_machine! { publication_tickets {
    fields {
        #[sharding(variable)]
        pub next: int,

        #[sharding(persistent_map)]
        pub issued: Map<int, Ghost<Loc>>,
    }

    init! {
        initialize() {
            init next = 0;
            init issued = Map::empty();
        }
    }

    transition! {
        append(ticket: int, identity: Ghost<Loc>) {
            require ticket == pre.next;
            add issued (union)= [ticket => identity] by {
                assert(!pre.issued.contains_key(ticket));
            };
            update next = ticket + 1;
        }
    }

    #[invariant]
    pub fn issued_prefix(&self) -> bool {
        &&& 0 <= self.next
        &&& forall |ticket: int| #[trigger] self.issued.contains_key(ticket) <==> 0 <= ticket < self.next
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(append)]
    fn append_inductive(pre: Self, post: Self, ticket: int, identity: Ghost<Loc>) {
        assert forall |prior: int| #[trigger] post.issued.contains_key(prior)
            <==> 0 <= prior < post.next by {
            if prior != ticket {
                assert(pre.issued.contains_key(prior) <==> 0 <= prior < pre.next);
            }
        }
    }
}}

objective_tokens!(publication_tickets { next, issued });

/// The identity and contents of one real slot publication.
pub(in crate::queues) ghost struct Publication<R, V> {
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

pub(in crate::queues) tracked struct EnqueuedPublication<R, V> {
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
    &&& stored.0.key() == record.ticket
    &&& stored.0.value()@ == stored.1.id()
    &&& stored.1@ == record
}

impl<R, V> EnqueuedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.ticket.key() == self.snapshot@.ticket && self.ticket.value()@ == self.snapshot.id()
    }
}

impl<R, V> ClaimedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.ticket.key() == self.snapshot@.ticket && self.ticket.value()@ == self.snapshot.id()
    }

    pub(in crate::queues) proof fn agrees_with(tracked &self, tracked other: &EnqueuedPublication<R, V>)
        requires
            self.registry() == other.registry(),
            self.record().ticket == other.record().ticket,
        ensures self.record() == other.record(),
    {
        use_type_invariant(self);
        use_type_invariant(other);
        self.ticket.agree(&other.ticket);
        self.snapshot.agree(&other.snapshot);
    }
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
    ((ticket, auth), EnqueuedPublication { ticket, snapshot })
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

} // verus!
