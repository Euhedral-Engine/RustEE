// verus: proven
//! The slot ledger in the objective pairs accepted by a shared invariant.

use super::life::{Life, LifeKey, Mark, Reader, SlotRight};
use super::tickets::{Ticket, TicketInstance, TicketNext};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(in crate::queues) type LifeParts<R, E, V> = (
    (Ghost<Life<R, E, V>>, (TicketNext, Map<int, Ticket>)),
    (
        (GhostVarAuth<Reader<R, E>>, (Map<int, GhostVarAuth<Mark>>, Map<int, GhostVar<Mark>>)),
        ((Map<int, R>, Map<int, R>), (Map<usize, E>, Map<usize, AtomicPointsTo<V>>)),
    ),
);

/// The enclosing protocol ties its own state to the exact slot ledger.
pub(in crate::queues) type LifeContext<R, E, V, A> = (
    LifeKey<R, E, V>, TicketInstance, spec_fn(Life<R, E, V>, A) -> bool,
);

pub(in crate::queues) struct SharedLife;

impl<R, E, V, A> InvariantPredicate<LifeContext<R, E, V, A>, (LifeParts<R, E, V>, A)> for SharedLife {
    closed spec fn inv(context: LifeContext<R, E, V, A>, state: (LifeParts<R, E, V>, A)) -> bool {
        let life = Life::from_parts(state.0);
        &&& life.valid() && life.loaned_word.is_none() && life.key == context.0 && life.instance == context.1
        &&& (context.2)(life, state.1)
    }
}

impl<R, E, V> Life<R, E, V> {
    pub(in crate::queues) proof fn share<A>(
        tracked self, context: LifeContext<R, E, V, A>, tracked protocol: A,
    ) -> (tracked state: (LifeParts<R, E, V>, A))
        requires
            self.valid(), self.loaned_word.is_none(), self.key == context.0, self.instance == context.1,
            (context.2)(self, protocol),
        ensures SharedLife::inv(context, state), Self::from_parts(state.0) == self, state.1 == protocol,
    {
        (self.pack(), protocol)
    }

    pub(in crate::queues) proof fn open_shared<A>(
        context: LifeContext<R, E, V, A>, tracked state: (LifeParts<R, E, V>, A), tracked instance: TicketInstance,
    ) -> (tracked out: (Self, A))
        requires SharedLife::inv(context, state), context.1 == instance,
        ensures
            out.0.valid(), out.0.loaned_word.is_none(), out.0.key == context.0, out.0.instance == instance,
            (context.2)(out.0, out.1), out.0 == Self::from_parts(state.0), out.1 == state.1,
    {
        (Self::unpack(state.0, instance), state.1)
    }

    pub(in crate::queues) closed spec fn spec_pack(self) -> LifeParts<R, E, V> {
        ((Ghost(self), (self.next, self.tickets)),
            ((self.reader, (self.marks, self.shelved)), ((self.records, self.links), (self.vacant, self.points))))
    }

    pub(in crate::queues) closed spec fn from_parts(parts: LifeParts<R, E, V>) -> Self {
        let ((snapshot, (next, tickets)), ((reader, (marks, shelved)), ((records, links), (vacant, points)))) = parts;
        Self { next, tickets, reader, marks, shelved, records, links, vacant, points, ..snapshot@ }
    }

    /// A grant that is still held names a claimed slot in this generation.
    pub(in crate::queues) proof fn pending_in_parts(
        tracked parts: &LifeParts<R, E, V>,
        tracked instance: &TicketInstance,
        tracked right: &SlotRight,
        link: Option<AtomicPointsTo<V>>,
    )
        requires
            Self::from_parts(*parts).valid_with_link(link),
            Self::from_parts(*parts).instance == *instance,
            right.ticket.instance_id() == instance.id(),
        ensures ({
            let life = Self::from_parts(*parts);
            &&& life.key.first <= right.position < life.end
            &&& life.marks.contains_key(right.position)
            &&& life.state(right.position) is Claimed
        }),
    {
        use_type_invariant(right);
        let ghost p = right.position;
        let ghost full = Self::from_parts(*parts).with_link_word(link);
        assert(full.valid());
        instance.in_range(right.ticket.element(), &parts.0.1.0, &right.ticket);
        assert(full.tickets.contains_key(p));
        let tracked ticket = parts.0.1.1.tracked_borrow(p);
        instance.agrees(right.ticket.element(), ticket.element(), &right.ticket, ticket);
        parts.1.0.1.0.tracked_borrow(p).agree(&right.mark);
    }

    pub(in crate::queues) proof fn borrow_reader_parts(tracked parts: &LifeParts<R, E, V>)
        -> (tracked reader: &GhostVarAuth<Reader<R, E>>)
        ensures *reader == Self::from_parts(*parts).reader,
    {
        &parts.1.0.0
    }

    pub(in crate::queues) proof fn borrow_point_parts(tracked parts: &LifeParts<R, E, V>, slot: usize)
        -> (tracked pt: &AtomicPointsTo<V>)
        requires Self::from_parts(*parts).points.contains_key(slot),
        ensures *pt == Self::from_parts(*parts).points[slot],
    {
        parts.1.1.1.1.tracked_borrow(slot)
    }

    pub(in crate::queues) proof fn from_parts_spec_pack(self)
        ensures Self::from_parts(self.spec_pack()) == self,
    {}

    /// A repeat observation returns the original snapshot along with the
    /// same linear permissions. Only the view used for the load can change.
    pub(in crate::queues) proof fn repack_unchanged(tracked self, before: LifeParts<R, E, V>)
        -> (tracked parts: LifeParts<R, E, V>)
        requires self == Self::from_parts(before),
        ensures parts == before,
    {
        ((Ghost(before.0.0@), (self.next, self.tickets)),
            ((self.reader, (self.marks, self.shelved)), ((self.records, self.links), (self.vacant, self.points))))
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: LifeParts<R, E, V>)
        ensures parts == self.spec_pack(), Self::from_parts(parts) == self,
    {
        ((Ghost(self), (self.next, self.tickets)),
            ((self.reader, (self.marks, self.shelved)), ((self.records, self.links), (self.vacant, self.points))))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: LifeParts<R, E, V>, tracked instance: TicketInstance)
        -> (tracked life: Self)
        requires Self::from_parts(parts).instance == instance,
        ensures life == Self::from_parts(parts),
    {
        let tracked ((Ghost(snapshot), (next, tickets)), ((reader, (marks, shelved)), ((records, links), (vacant, points)))) = parts;
        Self {
            instance, next, tickets, reader, marks, shelved, records, links, vacant, points,
            key: snapshot.key, consumed: snapshot.consumed, end: snapshot.end, frozen: snapshot.frozen,
            link_view: snapshot.link_view, floor: snapshot.floor, vacated: snapshot.vacated,
            empties: snapshot.empties, messages: snapshot.messages,
            loaned_word: snapshot.loaned_word,
        }
    }
}

} // verus!
