// verus: proven
//! Authenticates the right to each position of a life: one shared record of which variable was
//! issued for which position.

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

tokenized_state_machine! { slot_tickets {
    fields {
        #[sharding(constant)]
        pub first: int,

        #[sharding(variable)]
        pub next: int,

        #[sharding(persistent_set)]
        pub issued: Set<(int, Ghost<Loc>)>,
    }

    init! {
        initialize(first: int) {
            init first = first;
            init next = first;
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

    transition! {
        observe(entry: (int, Ghost<Loc>)) {
            have issued >= set { entry };
            assert pre.first <= entry.0 < pre.next;
            update next = pre.next;
        }
    }

    property! {
        agrees(a: (int, Ghost<Loc>), b: (int, Ghost<Loc>)) {
            have issued >= set { a };
            have issued >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    property! {
        in_range(entry: (int, Ghost<Loc>)) {
            have issued >= set { entry };
            assert pre.first <= entry.0 < pre.next;
        }
    }

    #[invariant]
    pub fn issued_in_range(&self) -> bool {
        &&& self.first <= self.next
        &&& forall |entry: (int, Ghost<Loc>)| #[trigger] self.issued.contains(entry) ==>
            self.first <= entry.0 < self.next
    }

    #[invariant]
    pub fn unique_ticket(&self) -> bool {
        forall |a: (int, Ghost<Loc>), b: (int, Ghost<Loc>)|
            #![trigger self.issued.contains(a), self.issued.contains(b)]
            self.issued.contains(a) && self.issued.contains(b) && a.0 == b.0 ==> a == b
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, first: int) {}

    #[inductive(append)]
    fn append_inductive(pre: Self, post: Self, ticket: int, identity: Ghost<Loc>) {}

    #[inductive(observe)]
    fn observe_inductive(pre: Self, post: Self, entry: (int, Ghost<Loc>)) {}
}}

objective_tokens!(slot_tickets { Instance, next, issued });

pub(in crate::queues) type TicketInstance = slot_tickets::Instance;
pub(in crate::queues) type TicketNext = slot_tickets::next;
pub(in crate::queues) type Ticket = slot_tickets::issued;

/// A fresh record of tickets whose first position is `first`.
pub(in crate::queues) proof fn empty_tickets(first: int) -> (tracked tickets: (TicketInstance, TicketNext))
    ensures
        tickets.1.instance_id() == tickets.0.id(), tickets.1.value() == first,
        tickets.0.first() == first,
{
    let tracked (Tracked(instance), Tracked(next), _) = slot_tickets::Instance::initialize(first);
    (instance, next)
}

} // verus!
