// verus: proven
//! The slot ledger of one life of a chunk: its claimed, published and loaned positions and its
//! vacant slots, with no cursors.
//!
//! A life runs from the chunk's first position to the one position that holds LINK. Positions are
//! absolute, so a ring slot is `position % slots`. Claims are handed out in position order, any
//! number of claimants may hold one at a time, and once the LINK position is chosen no later
//! position is claimed. The consumer retires positions in order. Everything physical a slot needs
//! is generic: `E` is the right to one vacant slot, `R` the record of one published slot and `V` the
//! word of the slot's tag.
//!
//! The tag words stay in the life, so the shared invariant is never without them: a claimant's store
//! is one step of the life, and a consumer's poll of a slot nobody published yet reads the word the
//! life holds. The records and vacant rights say what they say of the word, not beside it.
//!
//! Rights are authenticated by the tickets: every claim issues a persistent ticket naming the
//! variable of the position, so a claimant that closes the shared invariant and opens it again
//! still proves its variable is the life's. The consumer is one variable too, so a second consumer
//! does not exist: the life's `consumed`, `floor` and the lent record are known to its holder.

use super::ring::{one_ring_back_same_slot, same_slot_is_same_position};
use super::tickets::{Ticket, TicketInstance, TicketNext};
use crate::queues::verus::front_history::{FrontMessage, front_history};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, StoreData, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::InstanceId;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_thread_view_axioms, group_view_history};


#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub(in crate::queues) ghost struct LifeKey<R, E, V> {
    /// The atomic word of each slot.
    pub cells: Seq<CellId>,
    /// The first absolute position of this chunk allocation.
    pub first: int,
    /// The view at which a fresh or recycled chunk's slots were vacant.
    pub initial: ThreadView,
    /// The record of tickets the claimants' rights are checked against.
    pub registry: InstanceId,
    /// The variable of the one consumer.
    pub reader: Loc,
    /// The vacant word, admitted item words, and LINK.
    pub empty: V,
    pub full: spec_fn(V) -> bool,
    pub link: V,
    /// What the vacant right of a slot says, at the view the slot was last cleared at.
    pub vacant: spec_fn(usize, E, ThreadView) -> bool,
    /// What the record of a published slot says of the slot's word and its message.
    pub records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
    /// What the record of the LINK store says of the slot's word and its message.
    pub link_records: spec_fn(usize, R, AtomicPointsTo<V>, FrontMessage<V>) -> bool,
}

impl<R, E, V> LifeKey<R, E, V> {
    pub(in crate::queues) open spec fn slots(self) -> int {
        self.cells.len() as int
    }

    pub(in crate::queues) open spec fn index(self, position: int) -> usize {
        (position % self.slots()) as usize
    }

    /// The key is usable: a ring of at least one slot, disjoint vacant, item and LINK words, and a vacant right
    /// that stays vacant at every later view.
    pub(in crate::queues) open spec fn sound(self) -> bool {
        &&& 0 < self.slots() <= usize::MAX
        &&& self.empty != self.link && !(self.full)(self.empty) && !(self.full)(self.link)
        &&& forall |i: usize, e: E, a: ThreadView, b: ThreadView|
            #![trigger (self.vacant)(i, e, a), b.contains(a)]
            (self.vacant)(i, e, a) && b.contains(a) ==> (self.vacant)(i, e, b)
    }

    /// The slot of a position is its residue.
    pub(in crate::queues) proof fn index_is_mod(self, position: int)
        requires 0 < self.slots() <= usize::MAX,
        ensures self.index(position) as int == position % self.slots(),
    {
        let slots = self.slots();
        assert(0 <= position % slots < slots) by (nonlinear_arith) requires slots > 0;
    }

    /// Positions less than one ring apart share a slot only if they are equal.
    pub(in crate::queues) proof fn same_slot_same_position(self, a: int, b: int)
        requires 0 < self.slots() <= usize::MAX, self.index(a) == self.index(b),
            a - self.slots() < b < a + self.slots(),
        ensures a == b,
    {
        self.index_is_mod(a);
        self.index_is_mod(b);
        same_slot_is_same_position(a, b, self.slots());
    }
}

pub(in crate::queues) ghost enum PosState {
    /// A claimant holds the slot's vacant right.
    Claimed,
    /// The claimant of the last position is about to store LINK.
    Freezing,
    Published,
    Linked,
    /// The consumer holds the record of the published slot.
    Loaned,
    /// The consumer cleared the slot's word and keeps the position; it retires or publishes again.
    Taken,
    /// The consumer is past the position.
    Retired,
}

impl PosState {
    /// The life holds the variable of the mark.
    pub(in crate::queues) open spec fn shelved(self) -> bool {
        self is Published || self is Linked || self is Loaned || self is Taken
    }

    pub(in crate::queues) open spec fn at_link(self) -> bool {
        self is Freezing || self is Linked
    }

    /// The slot's word holds a message of a Release store.
    pub(in crate::queues) open spec fn has_message(self) -> bool {
        self is Published || self is Linked || self is Loaned
    }
}

/// What a mark says: of which life and position, and in which state.
pub ghost struct Mark {
    pub first: int,
    pub position: int,
    pub state: PosState,
    /// The Release stamp of the store that published or linked the position; 0 before.
    pub stamp: nat,
    /// The view the slot was last cleared at, as the claimant of the position got it.
    pub seen: ThreadView,
    /// The claimant's view when the claim granted the position: it contains the tail write that
    /// granted it, so every message of the position's slot word contains that write too.
    pub granted: ThreadView,
}

/// When a vacant slot was last cleared: the position of the clear, one ring before its next use,
/// and the consumer's view after it.
pub(in crate::queues) ghost struct Vacated {
    pub ticket: int,
    pub seen: ThreadView,
}

/// What the consumer holds at its position.
pub(in crate::queues) ghost enum Hold {
    Free,
    Loaned,
    Taken,
}

/// The consumer's variable: how far it is, the latest view it has and what it holds.
pub ghost struct Reader<R, E> {
    pub consumed: int,
    pub floor: ThreadView,
    pub hold: Hold,
    /// The record lent, while it is.
    pub lent: Option<R>,
    /// Identity of the vacancy held after clearing the word.
    pub taken: Option<E>,
}

/// The claimant's right to one position: the variable of its mark and the ticket that says it is
/// the life's. The vacant right of the slot comes beside it from `claim`.
pub(in crate::queues) tracked struct SlotRight {
    pub(in crate::queues) ghost position: int,
    pub(in crate::queues) tracked ticket: Ticket,
    pub(in crate::queues) tracked mark: GhostVar<Mark>,
}

impl SlotRight {
    #[verifier::type_invariant]
    pub(in crate::queues) open spec fn claimed(self) -> bool {
        &&& self.mark@.position == self.position && self.mark@.state is Claimed && self.mark@.stamp == 0
        &&& self.ticket.element().0 == self.position && self.ticket.element().1@ == self.mark.id()
    }
}

/// The same right once the claim line is closed behind it: the claimant that stores LINK.
/// The slot's vacant right stays with the claimant; `S::link` consumes it.
pub(in crate::queues) tracked struct LinkRight {
    pub(in crate::queues) ghost position: int,
    pub(in crate::queues) tracked ticket: Ticket,
    pub(in crate::queues) tracked mark: GhostVar<Mark>,
}

impl LinkRight {
    #[verifier::type_invariant]
    pub(in crate::queues) open spec fn freezing(self) -> bool {
        &&& self.mark@.position == self.position && self.mark@.state is Freezing && self.mark@.stamp == 0
        &&& self.ticket.element().0 == self.position && self.ticket.element().1@ == self.mark.id()
    }
}

/// What the consumer holds after it read LINK at its own position: every other slot vacant, and
/// the words of all of them.
pub(in crate::queues) tracked struct Handoff<R, E, V> {
    pub(in crate::queues) ghost position: int,
    pub(in crate::queues) ghost stamp: nat,
    pub(in crate::queues) ghost link_view: ThreadView,
    pub(in crate::queues) ghost consumer: ThreadView,
    pub(in crate::queues) tracked link: R,
    pub(in crate::queues) tracked rest: Map<usize, E>,
    pub(in crate::queues) tracked points: Map<usize, AtomicPointsTo<V>>,
    pub(in crate::queues) ghost empties: Map<usize, nat>,
    pub(in crate::queues) ghost message: FrontMessage<V>,
}

/// Residual ticket and mark authorities kept after a frozen life retires at its LINK position.
/// Proves no producer can hold an active `SlotRight` (`Claimed`) for this generation.
pub(in crate::queues) tracked struct RetiredLife {
    pub(in crate::queues) ghost first: int,
    pub(in crate::queues) ghost frozen: int,
    pub(in crate::queues) tracked next: TicketNext,
    pub(in crate::queues) tracked tickets: Map<int, Ticket>,
    pub(in crate::queues) tracked marks: Map<int, GhostVarAuth<Mark>>,
}

/// Objective nested-pair representation of `RetiredLife` for `ObjectiveInvariant`.
pub(in crate::queues) type RetiredLifeParts = (
    (Ghost<(int, int)>, TicketNext),
    (Map<int, Ticket>, Map<int, GhostVarAuth<Mark>>),
);

impl RetiredLife {
    pub(in crate::queues) open spec fn from_parts(parts: RetiredLifeParts) -> Self {
        let ((bounds, next), (tickets, marks)) = parts;
        let (first, frozen) = bounds@;
        Self { first, frozen, next, tickets, marks }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: RetiredLifeParts)
        ensures Self::from_parts(parts) == self,
    {
        ((Ghost((self.first, self.frozen)), self.next), (self.tickets, self.marks))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: RetiredLifeParts) -> (tracked out: Self)
        ensures out == Self::from_parts(parts),
    {
        let tracked ((bounds, next), (tickets, marks)) = parts;
        let ghost (first, frozen) = bounds@;
        Self { first, frozen, next, tickets, marks }
    }

    pub(in crate::queues) open spec fn valid(self, registry: InstanceId, first: int) -> bool {
        &&& self.first == first
        &&& first <= self.frozen
        &&& self.next.instance_id() == registry
        &&& self.next.value() == self.frozen + 1
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) <==> first <= p <= self.frozen
        &&& forall |p: int| #[trigger] self.tickets.contains_key(p) <==> first <= p <= self.frozen
        &&& forall |p: int| #[trigger] self.tickets.contains_key(p) ==> {
            &&& self.tickets[p].instance_id() == registry
            &&& self.tickets[p].element().0 == p
            &&& self.tickets[p].element().1@ == self.marks[p].id()
        }
        &&& forall |p: int| first <= p < self.frozen ==> #[trigger] self.marks[p]@.state is Retired
        &&& self.marks[self.frozen]@.state is Freezing
    }

    /// A retired life has no `Claimed` positions left, contradicting any `SlotRight` for its registry.
    pub(in crate::queues) proof fn contradict_claimed(
        tracked &self,
        tracked instance: &TicketInstance,
        tracked right: &SlotRight,
    )
        requires
            self.valid(instance.id(), instance.first()),
            right.ticket.instance_id() == instance.id(),
        ensures
            false,
    {
        use_type_invariant(right);
        instance.in_range(right.ticket.element(), &self.next, &right.ticket);
        let ghost p = right.position;
        assert(self.tickets.contains_key(p));
        let tracked held = self.tickets.tracked_borrow(p);
        instance.agrees(right.ticket.element(), held.element(), &right.ticket, held);
        self.marks.tracked_borrow(p).agree(&right.mark);
    }
}

/// The point has a view whose timestamp is at least `stamp`.
pub(in crate::queues) open spec fn seen_at<V>(point: AtomicPointsTo<V>, view: ThreadView, stamp: nat) -> bool {
    &&& point.get_timestamp(view).is_some()
    &&& stamp <= point.get_timestamp(view).unwrap()
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(V)]
pub tracked struct Life<R, E, V> {
    pub(in crate::queues) ghost key: LifeKey<R, E, V>,
    /// Positions `first..consumed` are retired.
    pub(in crate::queues) ghost consumed: int,
    /// Positions `consumed..end` are claimed, published, loaned or taken.
    pub(in crate::queues) ghost end: int,
    /// The LINK position, once chosen. Nothing at or after it is claimed.
    pub(in crate::queues) ghost frozen: Option<int>,
    pub(in crate::queues) ghost link_view: Option<ThreadView>,
    /// The consumer's latest view.
    pub(in crate::queues) ghost floor: ThreadView,
    pub(in crate::queues) ghost vacated: Map<usize, Vacated>,
    pub(in crate::queues) tracked instance: TicketInstance,
    pub(in crate::queues) tracked next: TicketNext,
    pub(in crate::queues) tracked tickets: Map<int, Ticket>,
    pub(in crate::queues) tracked reader: GhostVarAuth<Reader<R, E>>,
    /// One authority per position, retired ones too; the matching variable is held by the one who may
    /// act on it: the claimant, or the life itself in `shelved`.
    pub(in crate::queues) tracked marks: Map<int, GhostVarAuth<Mark>>,
    pub(in crate::queues) tracked shelved: Map<int, GhostVar<Mark>>,
    pub(in crate::queues) tracked records: Map<int, R>,
    pub(in crate::queues) tracked links: Map<int, R>,
    pub(in crate::queues) tracked vacant: Map<usize, E>,
    /// The tag word of each slot, the latest empty stamp and the message of the latest Release.
    pub(in crate::queues) tracked points: Map<usize, AtomicPointsTo<V>>,
    pub(in crate::queues) ghost empties: Map<usize, nat>,
    pub(in crate::queues) ghost messages: Map<usize, Option<FrontMessage<V>>>,
    /// Optional front slot word lent out while the consumer holds a `Loaned` front (e.g. compact peek).
    pub(in crate::queues) ghost loaned_word: Option<(usize, AtomicPointsTo<V>)>,
}

impl<R, E, V> Life<R, E, V> {
    pub(in crate::queues) open spec fn all_points(self) -> Map<usize, AtomicPointsTo<V>> {
        match self.loaned_word {
            Some((idx, pt)) => self.points.insert(idx, pt),
            None => self.points,
        }
    }
    pub(in crate::queues) open spec fn state(self, position: int) -> PosState {
        self.marks[position]@.state
    }

    pub(in crate::queues) open spec fn stamp(self, position: int) -> nat {
        self.marks[position]@.stamp
    }

    pub(in crate::queues) open spec fn live(self, position: int) -> bool {
        self.consumed <= position < self.end
    }

    pub(in crate::queues) open spec fn occupied(self, slot: usize) -> bool {
        exists |q: int| self.live(q) && #[trigger] self.key.index(q) == slot
    }

    /// The message in the word of the slot of a position.
    pub(in crate::queues) open spec fn message(self, position: int) -> Option<FrontMessage<V>> {
        self.messages[self.key.index(position)]
    }

    pub(in crate::queues) open spec fn hold(self) -> Hold {
        if self.consumed < self.end && self.state(self.consumed) is Loaned {
            Hold::Loaned
        } else if self.consumed < self.end && self.state(self.consumed) is Taken {
            Hold::Taken
        } else {
            Hold::Free
        }
    }

    pub(in crate::queues) open spec fn links_consistent(self) -> bool {
        match self.frozen {
            None => {
                &&& self.link_view.is_none()
                &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p) ==> !self.state(p).at_link()
            }
            Some(link) => {
                &&& self.end == link + 1
                &&& self.consumed <= link
                &&& self.marks.contains_key(link) && self.state(link).at_link()
                &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p) && p != link ==> !self.state(p).at_link()
                &&& self.state(link) is Linked <==> self.link_view.is_some()
            }
        }
    }

    /// The authorities, tickets and the variables the life holds.
    pub(in crate::queues) open spec fn rights_valid(self) -> bool {
        &&& self.key.sound()
        &&& self.key.first <= self.consumed <= self.end
        &&& self.end - self.consumed <= self.key.slots()
        &&& self.instance.id() == self.key.registry && self.instance.first() == self.key.first
        &&& self.next.instance_id() == self.key.registry && self.next.value() == self.end
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) <==> self.key.first <= p < self.end
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) ==>
            self.marks[p]@.first == self.key.first && self.marks[p]@.position == p
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) ==> (self.state(p) is Retired <==> p < self.consumed)
        &&& forall |p: int| #[trigger] self.tickets.contains_key(p) <==> self.key.first <= p < self.end
        &&& forall |p: int| #[trigger] self.tickets.contains_key(p) ==> {
            &&& self.tickets[p].instance_id() == self.key.registry
            &&& self.tickets[p].element().0 == p && self.tickets[p].element().1@ == self.marks[p].id()
        }
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) ==>
            (self.shelved.contains_key(p) <==> self.state(p).shelved())
        &&& forall |p: int| #[trigger] self.shelved.contains_key(p) ==>
            self.marks.contains_key(p) && self.shelved[p].id() == self.marks[p].id() && self.shelved[p]@ == self.marks[p]@
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.state(p) is Loaned ==> p == self.consumed
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.state(p) is Taken ==> p == self.consumed
        &&& self.reader.id() == self.key.reader
        &&& self.reader@.consumed == self.consumed && self.reader@.floor == self.floor
        &&& self.reader@.hold == self.hold()
        &&& (self.reader@.taken is Some <==> self.hold() is Taken)
        &&& (self.reader@.taken matches Some(vacancy) ==>
            (self.key.vacant)(self.key.index(self.consumed), vacancy, self.floor))
        &&& (self.reader@.lent is Some <==> self.reader@.hold is Loaned)
        &&& self.links_consistent()
    }

    /// What the payload and LINK records say of the slot words.
    pub(in crate::queues) open spec fn records_valid(self) -> bool {
        &&& forall |p: int| #[trigger] self.records.contains_key(p) <==>
            (self.marks.contains_key(p) && self.state(p) is Published)
        &&& forall |p: int| #[trigger] self.records.contains_key(p) ==>
            (self.key.records)(self.key.index(p), self.records[p], self.all_points()[self.key.index(p)], self.message(p).unwrap())
        &&& forall |p: int| #[trigger] self.links.contains_key(p) <==>
            (self.marks.contains_key(p) && self.state(p) is Linked)
        &&& forall |p: int| #[trigger] self.links.contains_key(p) ==>
            (self.key.link_records)(self.key.index(p), self.links[p], self.all_points()[self.key.index(p)], self.message(p).unwrap())
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.state(p) is Loaned ==> {
            &&& (self.key.records)(self.key.index(p), self.reader@.lent.unwrap(), self.all_points()[self.key.index(p)], self.message(p).unwrap())
            &&& seen_at(self.all_points()[self.key.index(p)], self.floor, self.message(p).unwrap().stamp)
            &&& self.floor.contains(self.message(p).unwrap().message)
        }
    }

    /// The slot words: one history per slot, a message exactly for the positions that published one.
    pub(in crate::queues) open spec fn words_valid(self) -> bool {
        &&& (self.loaned_word matches Some((li, _)) ==> {
            &&& self.hold() is Loaned
            &&& li == self.key.index(self.consumed)
            &&& li < self.key.slots()
            &&& !self.points.contains_key(li)
        })
        &&& forall |i: usize| #[trigger] self.points.contains_key(i) <==> (
            i < self.key.slots() && !(self.loaned_word matches Some((li, _)) && li == i)
        )
        &&& forall |i: usize| #[trigger] self.empties.contains_key(i) <==> i < self.key.slots()
        &&& forall |i: usize| #[trigger] self.empties.contains_key(i) ==> {
            &&& self.messages.contains_key(i) && self.vacated.contains_key(i)
            &&& self.all_points()[i].loc() == self.key.cells[i as int]
            &&& front_history(self.all_points()[i], self.empties[i], self.key.empty, self.messages[i])
            &&& seen_at(self.all_points()[i], self.floor, self.empties[i])
            &&& self.floor.contains(self.all_points()[i].hist().thread_view(self.empties[i]))
            &&& self.all_points()[i].covers_messages(self.empties[i], self.floor)
            &&& self.floor.contains(self.vacated[i].seen)
        }
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p) ==>
            (self.state(p).has_message() <==> self.message(p) is Some)
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p) && self.state(p).has_message() ==> {
            &&& self.message(p).unwrap().stamp == self.stamp(p)
            &&& (if self.state(p) is Linked {
                    self.message(p).unwrap().word == self.key.link
                    && self.link_view == Some(self.message(p).unwrap().message)
                }
                else { (self.key.full)(self.message(p).unwrap().word) })
            &&& self.message(p).unwrap().message.contains(self.marks[p]@.granted)
        }
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && (self.state(p) is Loaned || self.state(p) is Taken) ==>
            self.floor.contains(self.marks[p]@.granted)
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p) ==>
            self.vacated[self.key.index(p)].ticket == p - self.key.slots()
        &&& forall |p: int| #[trigger] self.marks.contains_key(p) && self.live(p)
            && (self.state(p) is Claimed || self.state(p) is Freezing) ==> {
            &&& self.marks[p]@.seen == self.vacated[self.key.index(p)].seen
            &&& seen_at(self.all_points()[self.key.index(p)], self.marks[p]@.seen, self.empties[self.key.index(p)])
            &&& self.marks[p]@.seen.contains(self.all_points()[self.key.index(p)].hist().thread_view(self.empties[self.key.index(p)]))
        }
    }

    /// The vacant slots and the views they were last cleared at.
    pub(in crate::queues) open spec fn vacancies_valid(self) -> bool {
        &&& forall |i: usize| #[trigger] self.vacant.contains_key(i) <==> (i < self.key.slots() && !self.occupied(i))
        &&& forall |i: usize| #[trigger] self.vacant.contains_key(i) ==> {
            &&& (self.key.vacant)(i, self.vacant[i], self.vacated[i].seen)
            &&& self.consumed - self.key.slots() <= self.vacated[i].ticket < self.consumed
            &&& self.vacated[i].ticket % self.key.slots() == i as int
            &&& self.vacated[i].ticket < self.key.first ==> self.vacated[i].seen == self.key.initial
            &&& seen_at(self.all_points()[i], self.vacated[i].seen, self.empties[i])
            &&& self.vacated[i].seen.contains(self.all_points()[i].hist().thread_view(self.empties[i]))
            &&& self.messages[i] is None
        }
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& self.rights_valid()
        &&& self.records_valid()
        &&& self.words_valid()
        &&& self.vacancies_valid()
    }

    /// Valid after freezing the LINK position and delegating that slot's tag word to the LINK exchange.
    /// Every other live claimed slot retains its word in `self.points` so paused winners can publish.
    pub(in crate::queues) open spec fn valid_except_link(self, link_point: AtomicPointsTo<V>) -> bool {
        &&& self.frozen matches Some(link_pos)
        &&& !self.points.contains_key(self.key.index(link_pos))
        &&& self.marks.contains_key(link_pos)
        &&& self.state(link_pos) is Freezing
        &&& (Life { points: self.points.insert(self.key.index(link_pos), link_point), ..self }).valid()
    }

    /// Either a complete active life or a frozen life whose LINK word is held by the LINK exchange.
    pub(in crate::queues) open spec fn valid_with_link(self, link_point: Option<AtomicPointsTo<V>>) -> bool {
        match link_point {
            None => self.valid(),
            Some(lp) => self.valid_except_link(lp),
        }
    }

    /// The complete snapshot of `self` with any delegated LINK word restored in ghost view.
    pub(in crate::queues) open spec fn with_link_word(self, link_point: Option<AtomicPointsTo<V>>) -> Self {
        match link_point {
            None => self,
            Some(lp) => Life { points: self.points.insert(self.key.index(self.frozen.unwrap()), lp), ..self },
        }
    }

    /// What the life holds of a slot word.
    pub(in crate::queues) open spec fn without_word(self, before: Self, slot: usize) -> bool {
        self == (Life { points: before.points.remove(slot), ..before })
    }

    /// Lends the sole word permission during the atomic step that updates it.
    pub(in crate::queues) proof fn extract_word(tracked &mut self, slot: usize)
        -> (tracked word: AtomicPointsTo<V>)
        requires
            old(self).valid(), slot < old(self).key.slots(),
            !(old(self).loaned_word matches Some((li, _)) && li == slot),
        ensures final(self).without_word(*old(self), slot), word == old(self).points[slot],
            word.loc() == old(self).key.cells[slot as int],
    {
        self.slot_words(slot);
        self.points.tracked_remove(slot)
    }

    pub(in crate::queues) proof fn slot_words(&self, slot: usize)
        requires self.valid(), slot < self.key.slots(),
        ensures
            self.all_points().contains_key(slot), self.empties.contains_key(slot),
            self.all_points()[slot].loc() == self.key.cells[slot as int],
            self.messages.contains_key(slot), self.vacated.contains_key(slot),
            front_history(self.all_points()[slot], self.empties[slot], self.key.empty, self.messages[slot]),
            seen_at(self.all_points()[slot], self.floor, self.empties[slot]),
            self.floor.contains(self.all_points()[slot].hist().thread_view(self.empties[slot])),
            self.all_points()[slot].covers_messages(self.empties[slot], self.floor),
            !(self.loaned_word matches Some((li, _)) && li == slot) ==> {
                &&& self.points.contains_key(slot)
                &&& self.points[slot] == self.all_points()[slot]
            },
    {
        assert(self.words_valid());
        if self.loaned_word matches Some((li, _)) && li == slot {
            assert(self.all_points().contains_key(slot));
        } else {
            assert(self.points.contains_key(slot));
            assert(self.all_points()[slot] == self.points[slot]);
        }
        assert(self.empties.contains_key(slot));
        assert(self.messages.contains_key(slot));
        assert(self.vacated.contains_key(slot));
    }

    /// The slot at the next claim was last used one ring earlier, or never used in this life.
    pub(in crate::queues) proof fn next_slot_is_vacant(&self)
        requires self.valid(), self.end - self.consumed < self.key.slots(),
        ensures
            self.vacant.contains_key(self.key.index(self.end)),
            self.vacated[self.key.index(self.end)].ticket == self.end - self.key.slots(),
    {
        let slots = self.key.slots();
        let i = self.key.index(self.end);
        self.key.index_is_mod(self.end);
        assert(i < slots);
        assert forall |q: int| self.live(q) implies #[trigger] self.key.index(q) != i by {
            if self.key.index(q) == i {
                self.key.same_slot_same_position(q, self.end);
            }
        }
        assert(!self.occupied(i));
        assert(self.vacant.contains_key(i));
        let ticket = self.vacated[i].ticket;
        one_ring_back_same_slot(self.end, slots);
        assert(ticket % slots == i as int);
        assert((self.end - slots) % slots == i as int);
        assert(self.end - slots - slots < ticket < self.end);
        same_slot_is_same_position(ticket, self.end - slots, slots);
    }

    /// Two live positions in one slot are one position.
    pub(in crate::queues) proof fn live_slots_differ(&self, p: int, q: int)
        requires self.valid(), self.live(p), self.live(q), p != q,
        ensures self.key.index(p) != self.key.index(q),
    {
        if self.key.index(p) == self.key.index(q) {
            self.key.same_slot_same_position(p, q);
        }
    }

    /// The ticket of a right names a position of this life, and its variable is the life's.
    pub(in crate::queues) proof fn right_state(tracked &self, tracked ticket: &Ticket, tracked mark: &GhostVar<Mark>)
        requires
            self.rights_valid(), ticket.instance_id() == self.key.registry, ticket.element().1@ == mark.id(),
            self.key.first <= ticket.element().0 < self.end,
        ensures
            self.marks.contains_key(ticket.element().0),
            self.marks[ticket.element().0].id() == mark.id(),
            self.marks[ticket.element().0]@ == mark@,
    {
        let position = ticket.element().0;
        assert(self.tickets.contains_key(position));
        let tracked held = self.tickets.tracked_borrow(position);
        self.instance.agrees(ticket.element(), held.element(), ticket, held);
        self.marks.tracked_borrow(position).agree(mark);
    }

    /// Makes the life of a chunk whose every slot is vacant at `initial`, with the words each slot
    /// has been left at.
    pub(in crate::queues) proof fn begin(
        key: LifeKey<R, E, V>, tracked instance: TicketInstance, tracked next: TicketNext,
        tracked reader: GhostVarAuth<Reader<R, E>>, tracked vacant: Map<usize, E>,
        tracked points: Map<usize, AtomicPointsTo<V>>, empties: Map<usize, nat>,
    ) -> (tracked life: Life<R, E, V>)
        requires
            key.sound(),
            instance.id() == key.registry, instance.first() == key.first,
            next.instance_id() == key.registry, next.value() == key.first,
            reader.id() == key.reader,
            reader@ == (Reader { consumed: key.first, floor: key.initial, hold: Hold::Free, taken: None::<E>, lent: None::<R> }),
            forall |i: usize| #[trigger] vacant.contains_key(i) <==> i < key.slots(),
            forall |i: usize| #[trigger] vacant.contains_key(i) ==> (key.vacant)(i, vacant[i], key.initial),
            forall |i: usize| #[trigger] points.contains_key(i) <==> i < key.slots(),
            forall |i: usize| #[trigger] empties.contains_key(i) <==> i < key.slots(),
            forall |i: usize| #[trigger] points.contains_key(i) ==> {
                &&& points[i].loc() == key.cells[i as int]
                &&& front_history(points[i], empties[i], key.empty, None)
                &&& seen_at(points[i], key.initial, empties[i])
                &&& key.initial.contains(points[i].hist().thread_view(empties[i]))
                &&& points[i].covers_messages(empties[i], key.initial)
            },
        ensures
            life.instance == instance,
            life.valid(), life.key == key, life.consumed == key.first, life.end == key.first,
            life.frozen.is_none(), life.vacant == vacant, life.floor == key.initial,
            life.points == points, life.empties == empties,
            life.loaned_word.is_none(),
            forall |i: usize| #[trigger] life.vacated.contains_key(i) ==> life.vacated[i].seen == key.initial,
    {
        let slots = key.slots();
        let ghost vacated = Map::new(
            vacant.dom(),
            |i: usize| Vacated { ticket: key.first - slots + (((i as int) - key.first) % slots), seen: key.initial },
        );
        let ghost messages = Map::new(vacant.dom(), |i: usize| None::<FrontMessage<V>>);
        let tracked life = Life {
            key, consumed: key.first, end: key.first, frozen: None, link_view: None, floor: key.initial,
            vacated, instance, next, tickets: Map::tracked_empty(), reader,
            marks: Map::tracked_empty(), shelved: Map::tracked_empty(),
            records: Map::tracked_empty(), links: Map::tracked_empty(),
            vacant, points, empties, messages, loaned_word: None,
        };
        assert(life.hold() == Hold::Free);
        assert forall |i: usize| #[trigger] life.vacant.contains_key(i) implies {
            &&& (key.vacant)(i, life.vacant[i], life.vacated[i].seen)
            &&& life.consumed - slots <= life.vacated[i].ticket < life.consumed
            &&& life.vacated[i].ticket % slots == i as int
            &&& life.vacated[i].ticket < key.first ==> life.vacated[i].seen == key.initial
            &&& seen_at(life.points[i], life.vacated[i].seen, life.empties[i])
            &&& life.vacated[i].seen.contains(life.points[i].hist().thread_view(life.empties[i]))
            &&& life.messages[i] is None
        } by {
            assert(i < slots);
            assert(points.contains_key(i) && empties.contains_key(i) && life.vacated.contains_key(i));
            assert(life.vacated[i].seen == key.initial);
            let t = life.vacated[i].ticket;
            let m = ((i as int) - key.first) % slots;
            assert(0 <= m < slots) by (nonlinear_arith) requires slots > 0, m == ((i as int) - key.first) % slots;
            assert(t == key.first - slots + m);
            let x = (i as int) - key.first;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, slots);
            let q = x / slots;
            assert(t == (i as int) + slots * (-(q + 1))) by (nonlinear_arith)
                requires t == key.first - slots + m, x == slots * q + m, x == (i as int) - key.first;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-(q + 1), i as int, slots);
            vstd::arithmetic::div_mod::lemma_small_mod(i as nat, slots as nat);
        }
        assert forall |i: usize| #[trigger] life.vacant.contains_key(i) <==> (i < slots && !life.occupied(i)) by {
            assert(!life.occupied(i));
        }
        assert forall |i: usize| #[trigger] life.empties.contains_key(i) implies {
            &&& life.messages.contains_key(i) && life.vacated.contains_key(i)
            &&& life.points[i].loc() == key.cells[i as int]
            &&& front_history(life.points[i], life.empties[i], key.empty, life.messages[i])
            &&& seen_at(life.points[i], life.floor, life.empties[i])
            &&& life.floor.contains(life.points[i].hist().thread_view(life.empties[i]))
            &&& life.points[i].covers_messages(life.empties[i], life.floor)
            &&& life.floor.contains(life.vacated[i].seen)
        } by {
            assert(i < slots);
            assert(life.vacant.contains_key(i));
            assert(life.points.contains_key(i));
        }
        life
    }
}

/// A Release store into a slot whose word holds only the empty record is the newest one and leaves
/// the message of the store in the history.
pub(in crate::queues) proof fn release_into_empty<V>(
    prior: AtomicPointsTo<V>, after: AtomicPointsTo<V>, empty: nat, vacancy: V,
    start: ThreadView, end: ThreadView, word: V, store: StoreData,
)
    requires
        front_history(prior, empty, vacancy, None), seen_at(prior, start, empty),
        euhedral_weak_memory::atomic_weak::store_release(prior, after, start, end, word, store.timestamp, store.message_view),
    ensures
        empty < store.timestamp,
        front_history(after, empty, vacancy, Some(FrontMessage { stamp: store.timestamp, word, message: store.message_view })),
{
    assert(prior.get_timestamp(start).unwrap() < store.timestamp);
    assert(after.hist().is_max_timestamp(store.timestamp)) by {
        assert(after.hist().contains_timestamp(store.timestamp));
        assert forall |ts: nat| #[trigger] after.hist().contains_timestamp(ts) implies ts <= store.timestamp by {
            if ts != store.timestamp {
                assert(prior.hist().contains_timestamp(ts));
            }
        }
    }
    crate::queues::verus::front_history::record_publication(prior, after, empty, vacancy,
        FrontMessage { stamp: store.timestamp, word, message: store.message_view });
}

} // verus!
