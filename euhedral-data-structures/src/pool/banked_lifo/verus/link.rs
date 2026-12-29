// verus: proven
//! Associating a current successor write with all physical reads of one link.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::dispatch::SlotAttachment;
use super::super::link::NextLink;
use super::super::word::END;
use super::chain::{ChainEditResult, LinkDirectory, OwnedChain, owns_write, successor, top};
use super::tags::TaggedMutation;

verus! {

pub ghost struct LinkWrite {
    pub at: nat,
    pub successor: u32,
}

} // verus!

euhedral_weak_memory::objective_tokens!(link_log {
    Instance,
    writes,
    current,
    reads
});

tokenized_state_machine! {
    link_log {
        fields {
            #[sharding(variable)]
            pub writes: Map<nat, u32>,
            #[sharding(variable)]
            pub current: LinkWrite,
            #[sharding(persistent_set)]
            pub reads: Set<(nat, u32)>,
        }

        #[invariant]
        pub fn newest_is_written(&self) -> bool {
            &&& self.writes.dom().contains(self.current.at)
            &&& self.writes[self.current.at] == self.current.successor
            &&& forall|at: nat| #[trigger] self.writes.dom().contains(at) ==> at <= self.current.at
        }

        #[invariant]
        pub fn reads_bind_a_write(&self) -> bool {
            forall|read: (nat, u32)| #[trigger] self.reads.contains(read)
                ==> self.writes.dom().contains(read.0) && self.writes[read.0] == read.1
        }

        init! {
            initialize(first: LinkWrite) {
                init writes = Map::empty().insert(first.at, first.successor);
                init current = first;
                init reads = Set::empty();
            }
        }

        transition! {
            write(next: LinkWrite) {
                require(pre.current.at < next.at);
                update writes = pre.writes.insert(next.at, next.successor);
                update current = next;
            }
        }

        transition! {
            observe(at: nat, slot: u32) {
                require(pre.writes.dom().contains(at) && pre.writes[at] == slot);
                add reads (union)= set { (at, slot) };
            }
        }

        property! {
            observed_current(at: nat, slot: u32) {
                have reads >= set { (at, slot) };
                assert(at <= pre.current.at);
                assert(at == pre.current.at ==> slot == pre.current.successor);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, first: LinkWrite) {}

        #[inductive(write)]
        fn write_inductive(pre: Self, post: Self, next: LinkWrite) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, at: nat, slot: u32) {}
    }
}

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::pool) tracked struct LinkOwner {
    pub tracked write: link_log::current,
    pub tracked log: link_log::Instance,
    pub ghost point: AtomicPointsTo<u32>,
    pub tracked payload: Option<SlotAttachment>,
}

pub ghost struct LinkPublication {
    pub id: InstanceId,
    pub write: LinkWrite,
    pub point: AtomicPointsTo<u32>,
}

impl LinkOwner {
    /// A slot reused for a later publication carries the new attachment's stamp.
    pub(in crate::pool) open spec fn stamp(self) -> Option<nat> {
        if self.payload.is_some() { Some(self.payload.unwrap().value().0) } else { None }
    }

    pub(in crate::pool) open spec fn valid(self) -> bool {
        self.log.id() == self.write.instance_id() && self.publication().witnessed()
    }

    pub(in crate::pool) open spec fn publication(self) -> LinkPublication {
        LinkPublication { id: self.write.instance_id(), write: self.write.value(), point: self.point }
    }

    pub(in crate::pool) open spec fn attached_to(
        self, attachment: Option<InstanceId>, slot: nat, ordinal: nat, view: ThreadView,
    ) -> bool {
        match attachment {
            None => self.payload.is_none(),
            Some(id) => {
                &&& self.payload.is_some()
                &&& self.payload.unwrap().instance_id() == id
                &&& self.payload.unwrap().key() == slot
                &&& self.payload.unwrap().value().1 == ordinal
                &&& view.contains(self.payload.unwrap().value().2)
            }
        }
    }

    pub(in crate::pool) proof fn preserve_attachment(
        self, attachment: Option<InstanceId>, slot: nat, ordinal: nat,
        before: ThreadView, after: ThreadView,
    )
        requires self.attached_to(attachment, slot, ordinal, before), after.contains(before),
        ensures self.attached_to(attachment, slot, ordinal, after),
    {
    }

    pub(in crate::pool) proof fn attach(tracked &mut self, tracked ticket: SlotAttachment)
        requires old(self).payload.is_none(),
        ensures *final(self) == (LinkOwner { payload: Some(ticket), ..*old(self) }),
    {
        self.payload = Some(ticket);
    }

    pub(in crate::pool) proof fn take_attachment(tracked &mut self) -> (tracked ticket: SlotAttachment)
        requires old(self).payload.is_some(),
        ensures
            ticket == old(self).payload.unwrap(),
            *final(self) == (LinkOwner { payload: None, ..*old(self) }),
    {
        self.payload.tracked_take()
    }
}

impl LinkPublication {
    pub(in crate::pool) open spec fn witnessed(self) -> bool {
        &&& self.point.hist().contains_timestamp(self.write.at)
        &&& self.point.hist().value(self.write.at) == self.write.successor
    }

    pub(in crate::pool) open spec fn seen(self, view: ThreadView) -> bool {
        self.point.get_timestamp(view).is_some() && self.write.at <= self.point.get_timestamp(view).unwrap()
    }

    pub(in crate::pool) proof fn preserve(self, before: ThreadView, after: ThreadView)
        requires self.seen(before), after.contains(before),
        ensures self.seen(after),
    {
        self.point.get_timestamp_monotonic(after, before);
    }
}

pub(in crate::pool::banked_lifo) type LinkObservation = link_log::reads;

pub(in crate::pool::banked_lifo) tracked struct SeenLink {
    pub tracked receipt: LinkObservation,
    pub ghost point: AtomicPointsTo<u32>,
    pub ghost load: LoadData,
}

pub(in crate::pool::banked_lifo) tracked struct TaggedPop {
    pub ghost slot: u32,
    pub tracked mutation: TaggedMutation,
    pub tracked seen: SeenLink,
    pub tracked effect: ChainEditResult,
}

impl SeenLink {
    pub(in crate::pool::banked_lifo) proof fn duplicate(tracked &self) -> (tracked copy: Self)
        ensures copy == *self,
    {
        Self { receipt: self.receipt.clone(), point: self.point, load: self.load }
    }

    pub(in crate::pool::banked_lifo) open spec fn witnessed(self) -> bool {
        &&& self.receipt.element().0 == self.load.timestamp
        &&& self.point.hist().get(self.load.timestamp) == Some((self.receipt.element().1, self.load.message_view))
    }

    pub(in crate::pool::banked_lifo) open spec fn agrees(
        self, writer: LinkOwner, initial: ThreadView,
    ) -> bool {
        &&& self.witnessed()
        &&& self.receipt.instance_id() == writer.write.instance_id()
        &&& self.point.loc() == writer.point.loc()
        &&& self.point.get_timestamp(initial).is_some()
        &&& writer.write.value().at <= self.point.get_timestamp(initial).unwrap() <= self.load.timestamp
    }
}

pub(in crate::pool::banked_lifo) proof fn matches_publication(
    tracked written: &LinkOwner,
    tracked observed: &SeenLink,
    initial: ThreadView,
)
    requires
        written.valid(),
        observed.agrees(*written, initial),
    ensures
        observed.load.timestamp == written.write.value().at,
        observed.receipt.element().1 == written.write.value().successor,
{
    written.log.observed_current(
        observed.receipt.element().0, observed.receipt.element().1, &written.write, &observed.receipt,
    );
}


pub tracked struct ChainWalk {
    pub(in crate::pool::banked_lifo) ghost slots: Seq<u32>,
    pub(in crate::pool::banked_lifo) tracked reads: Map<nat, SeenLink>,
}

pub(in crate::pool::banked_lifo) open spec fn describes_links(directory: LinkDirectory, links: Seq<NextLink>) -> bool {
    forall|slot: nat| slot < links.len() ==> {
        let link = #[trigger] links[slot as int];
        &&& directory.dom().contains(slot)
        &&& directory[slot] == (link.loc(), link.history_id())
    }
}

impl ChainWalk {
    pub(in crate::pool::banked_lifo) open spec fn from_links(
        self, links: Seq<NextLink>, start: u32, initial: ThreadView,
    ) -> bool {
        &&& self.slots.len() > 0
        &&& self.slots[0] == start
        &&& forall|at: nat| #[trigger] self.reads.dom().contains(at) <==> at + 1 < self.slots.len()
        &&& forall|at: nat| #[trigger] self.reads.dom().contains(at) ==> {
            let slot = self.slots[at as int] as int;
            let seen = self.reads[at];
            &&& 0 <= slot < links.len()
            &&& slot < END
            &&& seen.point.loc() == links[slot].loc()
            &&& seen.receipt.instance_id() == links[slot].history_id()
            &&& seen.witnessed()
            &&& seen.receipt.element().1 == self.slots[(at + 1) as int]
            &&& (seen.point.get_timestamp(initial).is_some() ==>
                seen.point.get_timestamp(initial).unwrap() <= seen.load.timestamp)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn start(start: u32, links: Seq<NextLink>, initial: ThreadView)
        -> (tracked trace: Self)
        ensures trace.from_links(links, start, initial), trace.slots == seq![start],
    {
        ChainWalk { slots: seq![start], reads: Map::tracked_empty() }
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        tracked &mut self, tracked seen: SeenLink, links: Seq<NextLink>, start: u32,
        initial: ThreadView, current: ThreadView,
    )
        requires
            old(self).from_links(links, start, initial),
            old(self).slots.last() < links.len(),
            old(self).slots.last() < END,
            seen.point.loc() == links[old(self).slots.last() as int].loc(),
            seen.receipt.instance_id() == links[old(self).slots.last() as int].history_id(),
            seen.witnessed(), current.contains(initial),
            seen.point.get_timestamp(current).is_some() ==> seen.point.get_timestamp(current).unwrap() <= seen.load.timestamp,
        ensures
            final(self).from_links(links, start, initial),
            final(self).slots == old(self).slots.push(seen.receipt.element().1),
    {
        let prior = *self;
        let at = (self.slots.len() - 1) as nat;
        seen.point.get_timestamp_monotonic(current, initial);
        self.slots = self.slots.push(seen.receipt.element().1);
        self.reads.tracked_insert(at, seen);
        assert forall|i: nat| #[trigger] self.reads.dom().contains(i) <==> i + 1 < self.slots.len() by {
            assert(prior.reads.dom().contains(i) <==> i + 1 < prior.slots.len());
        }
        assert forall|i: nat| #[trigger] self.reads.dom().contains(i) implies {
            let slot = self.slots[i as int] as int;
            let read = self.reads[i];
            &&& 0 <= slot < links.len()
            &&& slot < END
            &&& read.point.loc() == links[slot].loc()
            &&& read.receipt.instance_id() == links[slot].history_id()
            &&& read.witnessed()
            &&& read.receipt.element().1 == self.slots[(i + 1) as int]
            &&& (read.point.get_timestamp(initial).is_some() ==>
                read.point.get_timestamp(initial).unwrap() <= read.load.timestamp)
        } by {
            if i != at {
                assert(prior.reads.dom().contains(i));
            }
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn length_result(self, bound: nat, result: Option<u32>) -> bool {
        &&& self.slots.len() <= bound + 1
        &&& match result {
            Some(count) => count + 1 == self.slots.len() && self.slots.last() == END,
            None => self.slots.last() != END
                && (self.slots.len() == bound + 1 || self.slots.last() >= bound),
        }
    }

    pub(in crate::pool::banked_lifo) proof fn follows_chain(
        tracked &self, tracked chain: &OwnedChain, links: Seq<NextLink>, directory: LinkDirectory,
        initial: ThreadView, depth: nat,
    )
        requires
            self.from_links(links, top(chain.order), initial),
            chain.valid(directory, initial),
            describes_links(directory, links),
            depth < self.slots.len(),
        ensures
            depth <= chain.order.len(),
            forall|at: nat| at <= depth ==> #[trigger] self.slots[at as int]
                == (if at == chain.order.len() { END } else { chain.order[at as int] }),
        decreases depth,
    {
        if depth == 0 {
            assert(self.slots[0] == top(chain.order));
        } else {
            let index = (depth - 1) as nat;
            self.follows_chain(chain, links, directory, initial, index);
            assert(self.reads.dom().contains(index));
            let slot = self.slots[index as int];
            assert(slot < END);
            assert(index < chain.order.len());
            assert(slot == chain.order[index as int]);
            assert(owns_write(directory, slot as nat, chain.owners[slot as nat], initial));
            assert(chain.order.contains(slot));
            assert(chain.owners.dom().contains(slot as nat));
            let tracked writer = chain.owners.tracked_borrow(slot as nat);
            let tracked seen = self.reads.tracked_borrow(index);
            assert(directory[slot as nat] == (links[slot as int].loc(), links[slot as int].history_id()));
            seen.point.get_timestamp_loc(writer.point, initial);
            matches_publication(writer, seen, initial);
            assert(writer.write.value().successor == successor(chain.order, index as int));
            assert(self.slots[depth as int] == if depth == chain.order.len() { END } else { chain.order[depth as int] });
        }
    }

    pub(in crate::pool::banked_lifo) proof fn authenticates(
        tracked &self, tracked chain: &OwnedChain, links: Seq<NextLink>, directory: LinkDirectory,
        initial: ThreadView, result: Option<u32>,
    )
        requires
            self.from_links(links, top(chain.order), initial),
            self.length_result(links.len(), result),
            chain.valid(directory, initial),
            chain.order.len() <= links.len() < END,
            forall|i: int| 0 <= i < chain.order.len() ==> #[trigger] chain.order[i] < links.len(),
            describes_links(directory, links),
        ensures
            result == Some(chain.order.len() as u32),
            self.slots == chain.order.push(END),
    {
        let last = (self.slots.len() - 1) as nat;
        self.follows_chain(chain, links, directory, initial, last);
        if result.is_none() {
            assert(last < chain.order.len());
            assert(self.slots.last() == chain.order[last as int]);
            assert(chain.order[last as int] < links.len());
            assert(false);
        } else {
            if last < chain.order.len() {
                assert(owns_write(directory, chain.order[last as int] as nat,
                    chain.owners[chain.order[last as int] as nat], initial));
                assert(chain.order[last as int] < END);
            }
            assert(last == chain.order.len());
            assert(result.unwrap() == last);
            assert(self.slots =~= chain.order.push(END)) by {
                assert forall|at: int| 0 <= at < self.slots.len() implies
                    #[trigger] self.slots[at] == chain.order.push(END)[at] by {
                    assert(0 <= at <= last);
                    assert(self.slots[at] == if at == chain.order.len() { END } else { chain.order[at] });
                }
            }
        }
    }
}

} // verus!
