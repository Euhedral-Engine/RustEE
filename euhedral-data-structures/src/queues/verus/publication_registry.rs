// verus: proven
//! Authenticates the typed publication at each logical queue ticket.

use super::front_history::FrontMessage;
use crate::queues::chunk::compact_payload::ParkingMark;
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::shared::Shared;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

// Every release fixes one typed record. The untyped ticket log pins its
// instance id, so a reader can carry a copy even after returning a peek loan.
tokenized_state_machine! { fixed_publication<T> {
    fields {
        #[sharding(persistent_option)]
        pub frozen: Option<Ghost<T>>,
    }
    init! {
        publish(data: T) {
            init frozen = Some(Ghost(data));
        }
    }
}}

type Fixed<T> = fixed_publication::frozen<T>;
type Sealed<R, V> = ViewAt<Fixed<Publication<R, V>>>;

// Agreement is checked inside the joined view. It yields only equality of
// the two immutable records, never a permission or a memory observation.
proof fn agree_fixed<T>(tracked a: &ViewAt<Fixed<T>>, tracked b: &ViewAt<Fixed<T>>)
    requires a.value().instance_id() == b.value().instance_id(),
    ensures a.value().value() == b.value().value(),
{
    let tracked pair = ViewAt::join_tup(*a, *b);
    let tracked compare = proof_fn[Once] |tracked q: (Fixed<T>, Fixed<T>)| -> tracked ()
        requires q.0.instance_id() == q.1.instance_id(),
        ensures q.0.value() == q.1.value(),
    {
        q.0.agree(&q.1);
    };
    let tracked _eq = pair.apply_fn(compare);
}

proof fn new_fixed<T>(x: T) -> (tracked out: ViewAt<Fixed<T>>)
    ensures out.value().value()@ == x,
{
    let tracked (_, Tracked(token)) = fixed_publication::Instance::publish(x);
    let tracked (w, _) = ViewAt::new(token.tracked_unwrap());
    w
}

tokenized_state_machine! { publication_tickets {
    fields {
        #[sharding(variable)]
        pub next: int,

        #[sharding(persistent_set)]
        pub issued: Set<(int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)>,

        #[sharding(variable)]
        pub recorded_empties: Set<(int, ThreadView)>,

        #[sharding(persistent_set)]
        pub empty_views: Set<(int, ThreadView)>,
    }

    init! {
        initialize() {
            init next = 0;
            init issued = Set::empty();
            init recorded_empties = Set::empty();
            init empty_views = Set::empty();
        }
    }

    transition! {
        append(ticket: int, identity: Ghost<(Loc, Loc, Loc, InstanceId)>, pub_view: ThreadView) {
            require ticket == pre.next;
            require forall |v: ThreadView| #[trigger] pre.recorded_empties.contains((ticket, v)) ==>
                !v.contains(pub_view);
            add issued (union)= set { (ticket, identity, pub_view) };
            update next = ticket + 1;
        }
    }

    transition! {
        record_empty(ticket: int, obs_view: ThreadView) {
            require ticket >= pre.next;
            update recorded_empties = pre.recorded_empties.insert((ticket, obs_view));
            add empty_views (union)= set { (ticket, obs_view) };
        }
    }

    transition! {
        record_empty_published(ticket: int, identity: Ghost<(Loc, Loc, Loc, InstanceId)>, pub_view: ThreadView, obs_view: ThreadView) {
            have issued >= set { (ticket, identity, pub_view) };
            require !obs_view.contains(pub_view);
            update recorded_empties = pre.recorded_empties.insert((ticket, obs_view));
            add empty_views (union)= set { (ticket, obs_view) };
        }
    }

    property! {
        agrees(a: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView), b: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)) {
            have issued >= set { a };
            have issued >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    property! {
        before_next(entry: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)) {
            have issued >= set { entry };
            assert 0 <= entry.0 < pre.next;
        }
    }

    property! {
        empty_excludes_published(e: (int, ThreadView), p: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)) {
            have empty_views >= set { e };
            have issued >= set { p };
            assert e.0 == p.0 ==> !e.1.contains(p.2);
        }
    }

    #[invariant]
    pub fn issued_in_range(&self) -> bool {
        &&& 0 <= self.next
        &&& forall |entry: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)| #[trigger] self.issued.contains(entry) ==>
            0 <= entry.0 < self.next
    }

    #[invariant]
    pub fn unique_ticket(&self) -> bool {
        forall |a: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView), b: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)|
            #![trigger self.issued.contains(a), self.issued.contains(b)]
            self.issued.contains(a) && self.issued.contains(b) && a.0 == b.0 ==> a == b
    }

    #[invariant]
    pub fn empties_recorded(&self) -> bool {
        forall |e: (int, ThreadView)| #[trigger] self.empty_views.contains(e) ==>
            self.recorded_empties.contains(e)
    }

    #[invariant]
    pub fn empty_before_publication(&self) -> bool {
        forall |e: (int, ThreadView), p: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)|
            #![trigger self.recorded_empties.contains(e), self.issued.contains(p)]
            self.recorded_empties.contains(e) && self.issued.contains(p) && e.0 == p.0 ==>
                !e.1.contains(p.2)
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(append)]
    fn append_inductive(pre: Self, post: Self, ticket: int, identity: Ghost<(Loc, Loc, Loc, InstanceId)>, pub_view: ThreadView) {
        assert forall |e: (int, ThreadView), p: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)|
            #![trigger post.recorded_empties.contains(e), post.issued.contains(p)]
            post.recorded_empties.contains(e) && post.issued.contains(p) && e.0 == p.0 implies
            !e.1.contains(p.2) by {
            if p == (ticket, identity, pub_view) {
                assert(pre.recorded_empties.contains((ticket, e.1)));
            } else {
                assert(pre.issued.contains(p));
            }
        };
    }

    #[inductive(record_empty)]
    fn record_empty_inductive(pre: Self, post: Self, ticket: int, obs_view: ThreadView) {
        assert forall |e: (int, ThreadView), p: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)|
            #![trigger post.recorded_empties.contains(e), post.issued.contains(p)]
            post.recorded_empties.contains(e) && post.issued.contains(p) && e.0 == p.0 implies
            !e.1.contains(p.2) by {
            if e == (ticket, obs_view) {
                assert(pre.issued.contains(p));
                assert(p.0 < pre.next);
            }
        };
    }

    #[inductive(record_empty_published)]
    fn record_empty_published_inductive(
        pre: Self, post: Self, ticket: int, identity: Ghost<(Loc, Loc, Loc, InstanceId)>, pub_view: ThreadView, obs_view: ThreadView,
    ) {
        assert forall |e: (int, ThreadView), p: (int, Ghost<(Loc, Loc, Loc, InstanceId)>, ThreadView)|
            #![trigger post.recorded_empties.contains(e), post.issued.contains(p)]
            post.recorded_empties.contains(e) && post.issued.contains(p) && e.0 == p.0 implies
            !e.1.contains(p.2) by {
            if e == (ticket, obs_view) {
                assert(pre.issued.contains((ticket, identity, pub_view)));
                assert(pre.issued.contains(p));
                assert(p == (ticket, identity, pub_view));
            }
        };
    }
}}

objective_tokens!(publication_tickets { next, issued, recorded_empties, empty_views });

/// The identity and contents of one real slot publication.
pub ghost struct Publication<R, V> {
    pub ticket: int,
    pub cell: CellId,
    pub message: FrontMessage<V>,
    pub payload: R,
}

pub(in crate::queues) type PublicationInstance = publication_tickets::Instance;
pub(in crate::queues) type PublicationRegistry = (
    publication_tickets::next, publication_tickets::recorded_empties,
);

/// Authenticated in-flight storage. Only the shared queue owns this packet.
pub(in crate::queues) type StoredPublication<R, V> = (
    publication_tickets::issued, (GhostVarAuth<Publication<R, V>>, Companion<R, V>),
);

// The original agreement stays between the writer and the slot. Two further
// agreements let a retained witness match either endpoint independently.
type RecordPair<R, V> = (GhostVarAuth<Publication<R, V>>, GhostVar<Publication<R, V>>);
type Companion<R, V> = (
    (GhostVarAuth<Publication<R, V>>, Sealed<R, V>),
    (Option<RecordPair<R, V>>, Option<ViewAt<Shared<RecordPair<R, V>>>>),
);

pub tracked struct EnqueuedPublication<R, V> {
    instance: PublicationInstance,
    ticket: publication_tickets::issued,
    snapshot: GhostVar<Publication<R, V>>,
    retained: GhostVar<Publication<R, V>>,
    fixed: Sealed<R, V>,
}

pub(in crate::queues) tracked struct ClaimedPublication<R, V> {
    ticket: publication_tickets::issued,
    snapshot: GhostVarAuth<Publication<R, V>>,
    companion: Companion<R, V>,
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) tracked struct RetainedPublication<R, V> {
    instance: PublicationInstance,
    ticket: publication_tickets::issued,
    receipt: Option<Shared<RecordPair<R, V>>>,
    fixed: Sealed<R, V>,
}

/// Authenticated witness that the queue observed an unpublished front at `ticket` from `observed_from`.
pub(in crate::queues) tracked struct EmptyObservation {
    instance: PublicationInstance,
    witness: publication_tickets::empty_views,
}

pub(in crate::queues) open spec fn registry_empties(
    registry: PublicationRegistry,
) -> Set<(int, ThreadView)> {
    registry.1.value()
}

pub(in crate::queues) open spec fn registry_matches(
    registry: PublicationRegistry, instance: InstanceId, next: int,
) -> bool {
    registry.0.instance_id() == instance
        && registry.0.value() == next
        && registry.1.instance_id() == instance
}

pub(in crate::queues) open spec fn matches_companion<R, V>(
    c: Companion<R, V>, ids: (Loc, Loc, Loc, InstanceId), record: Publication<R, V>,
) -> bool {
    let pair = if c.1.0.is_some() { c.1.0.unwrap() } else { c.1.1.unwrap().value()@ };
    &&& c.1.0.is_some() != c.1.1.is_some()
    &&& c.0.0.id() == ids.1 && c.0.0@ == record
    &&& c.0.1.value().instance_id() == ids.3
    &&& c.0.1.value().value()@ == record
    &&& pair.1.id() == ids.1 && pair.1@ == record
    &&& pair.0.id() == ids.2 && pair.0@ == record
}

pub(in crate::queues) open spec fn stored_matches<R, V>(
    stored: StoredPublication<R, V>, registry: InstanceId, record: Publication<R, V>,
) -> bool {
    &&& stored.0.instance_id() == registry
    &&& stored.0.element().0 == record.ticket
    &&& stored.0.element().1@.0 == stored.1.0.id()
    &&& stored.0.element().2 == record.message.message
    &&& stored.1.0@ == record
    &&& matches_companion(stored.1.1, stored.0.element().1@, record)
    &&& (stored.1.1.1.1 matches Some(seal) ==> record.message.message.contains(seal.thread_view()))
}

pub(in crate::queues) open spec fn stored_matches_item<R, V>(
    stored: StoredPublication<R, V>,
    registry: InstanceId,
    ticket: int,
    cell: CellId,
    payload: R,
    same_item: spec_fn(R, R) -> bool,
    release: ThreadView,
) -> bool {
    &&& stored.0.instance_id() == registry
    &&& stored.0.element().0 == ticket
    &&& stored.0.element().1@.0 == stored.1.0.id()
    &&& stored.0.element().2 == stored.1.0@.message.message
    &&& stored.1.0@.ticket == ticket
    &&& stored.1.0@.cell == cell
    &&& same_item(stored.1.0@.payload, payload)
    &&& release.contains(stored.1.0@.message.message)
    &&& matches_companion(stored.1.1, stored.0.element().1@, stored.1.0@)
    &&& (stored.1.1.1.1 matches Some(seal) ==> release.contains(seal.thread_view()))
}

impl<R, V> EnqueuedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.instance.id() == self.ticket.instance_id()
            && self.ticket.element().0 == self.snapshot@.ticket
            && self.ticket.element().1@.0 == self.snapshot.id()
            && self.ticket.element().2 == self.snapshot@.message.message
            && self.ticket.element().1@.2 == self.retained.id()
            && self.retained@ == self.snapshot@
            && self.ticket.element().1@.3 == self.fixed.value().instance_id()
            && self.fixed.value().value()@ == self.snapshot@
    }
}

impl EmptyObservation {
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.witness.instance_id() }
    pub(in crate::queues) closed spec fn ticket(&self) -> int { self.witness.element().0 }
    pub(in crate::queues) closed spec fn observed_from(&self) -> ThreadView { self.witness.element().1 }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.instance.id() == self.witness.instance_id()
    }

    pub(in crate::queues) proof fn excludes_retained<R, V>(
        tracked &self, tracked hit: &RetainedPublication<R, V>,
    )
        requires self.registry() == hit.registry(), self.ticket() == hit.record().ticket,
        ensures !self.observed_from().contains(hit.record().message.message),
    {
        use_type_invariant(self);
        use_type_invariant(hit);
        hit.instance.empty_excludes_published(
            self.witness.element(), hit.ticket.element(), &hit.ticket, &self.witness,
        );
    }

    pub(in crate::queues) proof fn excludes_published<R, V>(
        tracked &self, tracked enq: &EnqueuedPublication<R, V>,
    )
        requires
            self.registry() == enq.registry(),
            self.ticket() == enq.record().ticket,
        ensures
            !self.observed_from().contains(enq.record().message.message),
    {
        use_type_invariant(self);
        use_type_invariant(enq);
        enq.instance.empty_excludes_published(
            self.witness.element(), enq.ticket.element(), &enq.ticket, &self.witness,
        );
    }
}

impl<R, V> ClaimedPublication<R, V> {
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.snapshot@ }
    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        self.ticket.element().0 == self.snapshot@.ticket
            && self.ticket.element().1@.0 == self.snapshot.id()
            && self.ticket.element().2 == self.snapshot@.message.message
            && matches_companion(self.companion, self.ticket.element().1@, self.record())
    }

    pub(in crate::queues) closed spec fn ready(&self, view: ThreadView) -> bool {
        self.companion.1.1 matches Some(seal) ==> view.contains(seal.thread_view())
    }

    pub(in crate::queues) proof fn ready_later(&self, before: ThreadView, after: ThreadView)
        requires self.ready(before), after.contains(before),
        ensures self.ready(after),
    {
        if let Some(seal) = self.companion.1.1 {
            ThreadView::contains_trans(after, before, seal.thread_view());
        }
    }

    /// A shared consumer can release its claim without publishing the slot again.
    pub(in crate::queues) proof fn observe(
        tracked &self, tracked instance: &PublicationInstance,
    ) -> (tracked out: RetainedPublication<R, V>)
        requires self.registry() == instance.id(),
        ensures out.record() == self.record(), out.registry() == self.registry(),
    {
        use_type_invariant(self);
        RetainedPublication {
            instance: instance.clone(), ticket: self.ticket, receipt: None, fixed: self.companion.0.1,
        }
    }

    /// Seal a read-only copy before the rollback release. A later refusal
    /// recovers that same agreement under the acquired republication.
    pub(in crate::queues) proof fn retain(
        tracked self, tracked instance: &PublicationInstance, tracked view: &mut ViewSeen,
    ) -> (tracked out: (Self, RetainedPublication<R, V>))
        requires
            self.registry() == instance.id(),
            self.ready(old(view)@),
        ensures
            out.0.record() == self.record(),
            out.0.registry() == self.registry(),
            out.1.record() == self.record(),
            out.1.registry() == self.registry(),
            final(view)@.contains(old(view)@),
            out.0.ready(final(view)@),
    {
        use_type_invariant(&self);
        let tracked ClaimedPublication { ticket, snapshot, companion } = self;
        let tracked (claimed, (fresh, prior)) = companion;
        let tracked pair = if fresh.is_some() {
            Shared::new(fresh.tracked_unwrap())
        } else {
            prior.tracked_unwrap().into_inner(*view)
        };
        let tracked (seal, later) = ViewAt::new_incl(pair.clone(), *view);
        *view = later;
        ThreadView::contains_refl(view@);
        let tracked companion = (claimed, (None, Some(seal)));
        let tracked fixed = companion.0.1;
        let tracked restored = ClaimedPublication { ticket, snapshot, companion };
        (restored, RetainedPublication {
            instance: instance.clone(), ticket, receipt: Some(pair), fixed,
        })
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

impl<R, V> RetainedPublication<R, V> {
    /// An observed publication must have been issued before the registry's next unassigned ticket.
    pub(in crate::queues) proof fn precedes(
        tracked &self, tracked instance: &PublicationInstance, tracked registry: &PublicationRegistry, end: int,
    )
        requires
            self.registry() == instance.id(),
            registry_matches(*registry, instance.id(), end),
        ensures 0 <= self.record().ticket < end,
    {
        use_type_invariant(self);
        instance.before_next(self.ticket.element(), &registry.0, &self.ticket);
    }

    pub(in crate::queues) closed spec fn registry(&self) -> InstanceId { self.ticket.instance_id() }
    pub(in crate::queues) closed spec fn record(&self) -> Publication<R, V> { self.fixed.value().value()@ }

    #[verifier::type_invariant]
    spec fn authentic(&self) -> bool {
        &&& self.instance.id() == self.registry()
        &&& self.ticket.element().0 == self.record().ticket
        &&& self.ticket.element().1@.3 == self.fixed.value().instance_id()
        &&& (self.receipt matches Some(r) ==> {
            &&& self.ticket.element().1@.2 == r@.0.id()
            &&& self.ticket.element().1@.1 == r@.1.id()
            &&& r@.0@ == self.record()
            &&& r@.1@ == self.record()
        })
        &&& self.ticket.element().2 == self.record().message.message
    }

    pub(in crate::queues) proof fn agrees_with(tracked &self, tracked other: &EnqueuedPublication<R, V>)
        requires self.registry() == other.registry(), self.record().ticket == other.record().ticket,
        ensures self.record() == other.record(),
    {
        use_type_invariant(self);
        use_type_invariant(other);
        self.instance.agrees(self.ticket.element(), other.ticket.element(), &self.ticket, &other.ticket);
        if self.receipt.is_some() {
            self.receipt.tracked_borrow().borrow().0.agree(&other.retained);
        } else {
            agree_fixed(&self.fixed, &other.fixed);
        }
    }

    pub(in crate::queues) proof fn agrees_with_claim(tracked &self, tracked other: &ClaimedPublication<R, V>)
        requires self.registry() == other.registry(), self.record().ticket == other.record().ticket,
        ensures self.record() == other.record(),
    {
        use_type_invariant(self);
        use_type_invariant(other);
        self.instance.agrees(self.ticket.element(), other.ticket.element(), &self.ticket, &other.ticket);
        if self.receipt.is_some() {
            other.companion.0.0.agree(&self.receipt.tracked_borrow().borrow().1);
        } else {
            agree_fixed(&self.fixed, &other.companion.0.1);
        }
    }
}

/// The record kept in the registry for a ticket is the one its offer carries.
pub(in crate::queues) proof fn stored_agrees_with<R, V>(
    tracked stored: &StoredPublication<R, V>, tracked other: &EnqueuedPublication<R, V>,
)
    requires
        stored.0.instance_id() == other.registry(),
        stored.1.0@.ticket == other.record().ticket,
        stored.0.element().0 == stored.1.0@.ticket,
        stored.0.element().1@.0 == stored.1.0.id(),
        stored.0.element().2 == stored.1.0@.message.message,
    ensures stored.1.0@ == other.record(),
{
    use_type_invariant(other);
    other.instance.agrees(stored.0.element(), other.ticket.element(), &stored.0, &other.ticket);
    stored.1.0.agree(&other.snapshot);
}

pub(in crate::queues) proof fn empty_registry()
    -> (tracked registry: (PublicationInstance, PublicationRegistry))
    ensures
        registry_matches(registry.1, registry.0.id(), 0),
        registry_empties(registry.1) == Set::<(int, ThreadView)>::empty(),
{
    let tracked (Tracked(instance), Tracked(next), _, Tracked(empties), _) =
        publication_tickets::Instance::initialize();
    (instance, (next, empties))
}

pub(in crate::queues) proof fn record_publication<R, V>(
    tracked instance: &PublicationInstance, tracked registry: &mut PublicationRegistry,
    record: Publication<R, V>,
) -> (tracked result: (StoredPublication<R, V>, EnqueuedPublication<R, V>))
    requires
        registry_matches(*old(registry), instance.id(), record.ticket),
        forall |v: ThreadView| #[trigger] registry_empties(*old(registry)).contains((record.ticket, v)) ==>
            !v.contains(record.message.message),
    ensures
        registry_matches(*final(registry), instance.id(), record.ticket + 1),
        registry_empties(*final(registry)) == registry_empties(*old(registry)),
        stored_matches(result.0, instance.id(), record),
        result.1.record() == record, result.1.registry() == instance.id(),
{
    let tracked (auth, snapshot) = GhostVarAuth::new(record);
    let tracked (claimed, retained_reader) = GhostVarAuth::new(record);
    let tracked (retained_writer, retained) = GhostVarAuth::new(record);
    let tracked fixed = new_fixed(record);
    let tracked ticket = instance.append(
        record.ticket, Ghost((auth.id(), claimed.id(), retained_writer.id(), fixed.value().instance_id())),
        record.message.message, &mut registry.0, &registry.1,
    );
    let tracked companion = ((claimed, fixed), (Some((retained_writer, retained_reader)), None));
    ((ticket, (auth, companion)), EnqueuedPublication { instance: instance.clone(), ticket, snapshot, retained, fixed })
}

pub(in crate::queues) proof fn record_empty_unpublished(
    tracked instance: &PublicationInstance,
    tracked registry: &mut PublicationRegistry,
    ticket: int,
    obs_view: ThreadView,
) -> (tracked obs: EmptyObservation)
    requires
        registry_matches(*old(registry), instance.id(), old(registry).0.value()),
        ticket >= old(registry).0.value(),
    ensures
        registry_matches(*final(registry), instance.id(), old(registry).0.value()),
        registry_empties(*final(registry)) == registry_empties(*old(registry)).insert((ticket, obs_view)),
        obs.registry() == instance.id(),
        obs.ticket() == ticket,
        obs.observed_from() == obs_view,
{
    let tracked witness = instance.record_empty(ticket, obs_view, &registry.0, &mut registry.1);
    EmptyObservation { instance: instance.clone(), witness }
}

pub(in crate::queues) proof fn record_empty_published<R, V>(
    tracked instance: &PublicationInstance,
    tracked registry: &mut PublicationRegistry,
    tracked stored: &StoredPublication<R, V>,
    obs_view: ThreadView,
) -> (tracked obs: EmptyObservation)
    requires
        registry_matches(*old(registry), instance.id(), old(registry).0.value()),
        stored.0.instance_id() == instance.id(),
        stored.0.element().0 == stored.1.0@.ticket,
        stored.0.element().1@.0 == stored.1.0.id(),
        stored.0.element().2 == stored.1.0@.message.message,
        !obs_view.contains(stored.1.0@.message.message),
    ensures
        registry_matches(*final(registry), instance.id(), old(registry).0.value()),
        registry_empties(*final(registry)) == registry_empties(*old(registry)).insert((stored.1.0@.ticket, obs_view)),
        obs.registry() == instance.id(),
        obs.ticket() == stored.1.0@.ticket,
        obs.observed_from() == obs_view,
{
    let tracked witness = instance.record_empty_published(
        stored.1.0@.ticket, stored.0.element().1, stored.1.0@.message.message, obs_view,
        &stored.0, &mut registry.1,
    );
    EmptyObservation { instance: instance.clone(), witness }
}

pub(in crate::queues) proof fn claim_publication<R, V>(
    tracked stored: StoredPublication<R, V>, registry: InstanceId, record: Publication<R, V>,
) -> (tracked claim: ClaimedPublication<R, V>)
    requires stored_matches(stored, registry, record),
    ensures claim.registry() == registry, claim.record() == record, claim.ready(record.message.message),
{
    let tracked (ticket, (snapshot, companion)) = stored;
    ClaimedPublication { ticket, snapshot, companion }
}

pub(in crate::queues) proof fn claim_publication_item<R, V>(
    tracked stored: StoredPublication<R, V>,
    registry: InstanceId,
    ticket: int,
    cell: CellId,
    payload: R,
    same_item: spec_fn(R, R) -> bool,
    release: ThreadView,
) -> (tracked claim: ClaimedPublication<R, V>)
    requires stored_matches_item(stored, registry, ticket, cell, payload, same_item, release),
    ensures
        claim.registry() == registry,
        claim.record() == stored.1.0@,
        claim.record().ticket == ticket,
        claim.record().cell == cell,
        same_item(claim.record().payload, payload),
        release.contains(claim.record().message.message),
        claim.ready(release),
{
    let tracked (ticket_tok, (snapshot, companion)) = stored;
    ClaimedPublication { ticket: ticket_tok, snapshot, companion }
}

pub(in crate::queues) proof fn unclaim_publication<R, V>(
    tracked claim: ClaimedPublication<R, V>,
) -> (tracked stored: StoredPublication<R, V>)
    ensures
        stored.0.instance_id() == claim.registry(),
        stored.0.element().0 == claim.record().ticket,
        stored.0.element().1@.0 == stored.1.0.id(),
        stored.0.element().2 == claim.record().message.message,
        stored.1.0@ == claim.record(),
        matches_companion(stored.1.1, stored.0.element().1@, claim.record()),
        forall |v: ThreadView| #[trigger] claim.ready(v) ==>
            (stored.1.1.1.1 matches Some(seal) ==> v.contains(seal.thread_view())),
{
    use_type_invariant(&claim);
    let tracked ClaimedPublication { ticket, snapshot, companion } = claim;
    (ticket, (snapshot, companion))
}

// A free flag may be read many times, but each release stamp has only one parking mark
// and one SPSC reader progress snapshot `(published, held_peek, front_ready)`.
tokenized_state_machine! { release_marks {
    fields {
        #[sharding(constant)]
        pub monotonic: bool,

        #[sharding(variable)]
        pub latest: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),

        #[sharding(persistent_set)]
        pub observed: Set<(nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)>,

        #[sharding(variable)]
        pub recorded_views: Map<nat, ThreadView>,

        #[sharding(persistent_set)]
        pub view_tokens: Set<(nat, ThreadView)>,

        // Only a releasing reader can advance the shared head. Each
        // position below it leaves the queue at most once.
        #[sharding(set)]
        pub passed: Set<int>,

        // The initial cursor and the Release store that passed each
        // position stay in this machine. A drain can span many stores.
        #[sharding(not_tokenized)]
        pub origin: int,

        #[sharding(not_tokenized)]
        pub released_at: Map<int, nat>,
    }

    init! {
        initialize(stamp: nat) {
            init monotonic = false;
            init origin = 0;
            init released_at = Map::empty();
            init latest = (stamp, Ghost((None, None)));
            init observed = Set::empty();
            init recorded_views = Map::empty();
            init view_tokens = Set::empty();
            init passed = Set::empty();
        }
    }

    init! {
        initialize_with(
            monotonic: bool,
            stamp: nat,
            payload: Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>,
        ) {
            require monotonic ==> payload@.1.is_some();
            init monotonic = monotonic;
            init origin = if monotonic { payload@.1.unwrap().0 } else { 0int };
            init released_at = Map::empty();
            init latest = (stamp, payload);
            init observed = Set::empty();
            init recorded_views = Map::empty();
            init view_tokens = Set::empty();
            init passed = Set::empty();
        }
    }

    transition! {
        publish(
            entry: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
            msg_view: ThreadView,
            positions: Set<int>,
        ) {
            require entry.0 > pre.latest.0;
            require pre.monotonic && pre.latest.1@.1.is_some() ==> entry.1@.1.is_some();
            require pre.monotonic ==> (
                pre.latest.1@.1 matches Some((p0, _, _)) ==> (
                    entry.1@.1 matches Some((p1, _, _)) ==> p0 <= p1
                )
            );
            require forall |p: int| #[trigger] positions.contains(p) <==> {
                &&& pre.monotonic
                &&& (if let Some((start, _, _)) = pre.latest.1@.1 { start <= p } else { 0 <= p })
                &&& entry.1@.1 matches Some((end, _, _)) && p < end
            };
            update latest = entry;
            add observed (union)= set { entry };
            update recorded_views = pre.recorded_views.insert(entry.0, msg_view);
            add view_tokens (union)= set { (entry.0, msg_view) };
            add passed += (positions);
            update released_at = pre.released_at.union_prefer_right(
                Map::new(positions, |_p: int| entry.0),
            );
        }
    }

    transition! {
        acquire(entry: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)) {
            require entry == pre.latest;
            add observed (union)= set { entry };
        }
    }

    property! {
        agrees(
            a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
            b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
        ) {
            have observed >= set { a };
            have observed >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    property! {
        ordered(
            a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
            b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
        ) {
            have observed >= set { a };
            have observed >= set { b };
            assert pre.monotonic && a.0 <= b.0 ==> (
                a.1@.1 matches Some((pa, _, _)) ==> (
                    b.1@.1 matches Some((pb, _, _)) ==> pa <= pb
                )
            );
        }
    }

    property! {
        has_view(entry: (nat, ThreadView)) {
            have view_tokens >= set { entry };
            assert pre.recorded_views.contains_key(entry.0)
                && pre.recorded_views[entry.0] == entry.1;
        }
    }

    #[invariant]
    pub fn current(&self) -> bool {
        forall |entry: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
            #[trigger] self.observed.contains(entry)
            ==> entry.0 < self.latest.0 || entry == self.latest
    }

    #[invariant]
    pub fn released_positions(&self) -> bool {
        &&& self.monotonic ==> (self.latest.1@.1 matches Some((end, _, _)) && self.origin <= end)
        &&& self.released_at.dom() == self.passed
        &&& forall |p: int| #[trigger] self.passed.contains(p) <==> {
            &&& self.monotonic
            &&& self.latest.1@.1 matches Some((end, _, _)) && self.origin <= p < end
        }
        &&& forall |p: int| #[trigger] self.passed.contains(p) ==>
            self.released_at[p] <= self.latest.0
    }

    // A later item can leave in the same batch as an earlier one, or
    // in a later batch. It can never leave in an earlier batch.
    #[invariant]
    pub fn fifo_releases(&self) -> bool {
        forall |p: int, q: int| p < q && #[trigger] self.passed.contains(p)
            && #[trigger] self.passed.contains(q) ==> self.released_at[p] <= self.released_at[q]
    }

    #[invariant]
    pub fn unique_mark(&self) -> bool {
        forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
                b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
            #![trigger self.observed.contains(a), self.observed.contains(b)]
            self.observed.contains(a) && self.observed.contains(b) && a.0 == b.0 ==> a == b
    }

    #[invariant]
    pub fn monotone_some(&self) -> bool {
        self.monotonic && self.latest.1@.1.is_none() ==>
            forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
                #[trigger] self.observed.contains(a) ==> a.1@.1.is_none()
    }

    #[invariant]
    pub fn monotone_latest(&self) -> bool {
        self.monotonic ==> forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
            #[trigger] self.observed.contains(a) ==> (
                a.1@.1 matches Some((pa, _, _)) ==> (
                    self.latest.1@.1 matches Some((pl, _, _)) ==> pa <= pl
                )
            )
    }

    #[invariant]
    pub fn monotone_observed(&self) -> bool {
        self.monotonic ==> forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
                b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
            #![trigger self.observed.contains(a), self.observed.contains(b)]
            self.observed.contains(a) && self.observed.contains(b) && a.0 <= b.0 ==> (
                a.1@.1 matches Some((pa, _, _)) ==> (
                    b.1@.1 matches Some((pb, _, _)) ==> pa <= pb
                )
            )
    }

    #[invariant]
    pub fn views_bounded(&self) -> bool {
        forall |ts: nat| #[trigger] self.recorded_views.contains_key(ts) ==> ts <= self.latest.0
    }

    #[invariant]
    pub fn views_recorded(&self) -> bool {
        forall |e: (nat, ThreadView)| #[trigger] self.view_tokens.contains(e) ==>
            self.recorded_views.contains_key(e.0) && self.recorded_views[e.0] == e.1
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, stamp: nat) {}

    #[inductive(initialize_with)]
    fn initialize_with_inductive(
        post: Self,
        monotonic: bool,
        stamp: nat,
        payload: Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>,
    ) {}

    #[inductive(publish)]
    fn publish_inductive(
        pre: Self,
        post: Self,
        entry: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
        msg_view: ThreadView,
        positions: Set<int>,
    ) {
        assert(post.released_at.dom() =~= post.passed);
        assert forall |p: int, q: int| p < q && #[trigger] post.passed.contains(p)
            && #[trigger] post.passed.contains(q) implies post.released_at[p] <= post.released_at[q] by {
            if positions.contains(p) {
                assert(positions.contains(q));
            } else {
                assert(pre.passed.contains(p));
                if !positions.contains(q) {
                    assert(pre.passed.contains(q));
                    assert(pre.released_at[p] <= pre.released_at[q]);
                }
            }
        }
        assert forall |e: (nat, ThreadView)| #[trigger] post.view_tokens.contains(e) implies
            post.recorded_views.contains_key(e.0) && post.recorded_views[e.0] == e.1 by {
            if e != (entry.0, msg_view) {
                assert(pre.view_tokens.contains(e));
                assert(pre.recorded_views.contains_key(e.0));
                assert(e.0 <= pre.latest.0 < entry.0);
            }
        };
        if post.monotonic {
            assert forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
                #[trigger] post.observed.contains(a) implies (
                    a.1@.1 matches Some((pa, _, _)) ==> (
                        post.latest.1@.1 matches Some((pl, _, _)) ==> pa <= pl
                    )
                ) by {
                if a != entry && a.1@.1.is_some() && post.latest.1@.1.is_some() {
                    assert(pre.observed.contains(a));
                    assert(pre.latest.1@.1.is_some());
                }
            };
            assert forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
                    b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
                #[trigger] post.observed.contains(a) && #[trigger] post.observed.contains(b) && a.0 <= b.0 implies (
                    a.1@.1 matches Some((pa, _, _)) ==> (
                        b.1@.1 matches Some((pb, _, _)) ==> pa <= pb
                    )
                ) by {
                if a.1@.1.is_some() && b.1@.1.is_some() {
                    if a == entry && b != entry {
                        assert(pre.observed.contains(b));
                        assert(b.0 <= pre.latest.0 < entry.0);
                    } else if b == entry && a != entry {
                        assert(pre.observed.contains(a));
                        assert(pre.latest.1@.1.is_some());
                    }
                }
            };
        }
    }

    #[inductive(acquire)]
    fn acquire_inductive(
        pre: Self, post: Self, entry: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
    ) {
        if post.monotonic {
            assert forall |a: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>),
                    b: (nat, Ghost<(Option<ParkingMark>, Option<(int, bool, bool)>)>)|
                #[trigger] post.observed.contains(a) && #[trigger] post.observed.contains(b) && a.0 <= b.0 implies (
                    a.1@.1 matches Some((pa, _, _)) ==> (
                        b.1@.1 matches Some((pb, _, _)) ==> pa <= pb
                    )
                ) by {
                if a.1@.1.is_some() && b.1@.1.is_some() {
                    if a == entry && b != entry {
                        assert(pre.observed.contains(b));
                        assert(b.0 < pre.latest.0 || b == pre.latest);
                    } else if b == entry && a != entry {
                        assert(pre.observed.contains(a));
                    }
                }
            };
        }
    }
}}

} // verus!

mod release_mark_tokens {
    use super::release_marks;

    euhedral_weak_memory::objective_tokens!(release_marks {
        Instance,
        latest,
        observed,
        recorded_views,
        view_tokens
    });
}
