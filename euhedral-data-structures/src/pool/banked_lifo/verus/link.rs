// verus: proven
//! Associating a current successor write with all physical reads of one link.

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData};
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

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

pub(in crate::pool::banked_lifo) tracked struct LinkOwner {
    pub tracked write: link_log::current,
    pub ghost point: AtomicPointsTo<u32>,
}

pub(in crate::pool::banked_lifo) type LinkObservation = link_log::reads;

pub(in crate::pool::banked_lifo) tracked struct SeenLink {
    pub tracked receipt: LinkObservation,
    pub ghost point: AtomicPointsTo<u32>,
    pub ghost load: LoadData,
}

pub(in crate::pool::banked_lifo) tracked struct TaggedPop {
    pub ghost slot: u32,
    pub ghost revision: nat,
    pub tracked seen: SeenLink,
}

impl SeenLink {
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
    tracked log: &link_log::Instance,
    tracked written: &LinkOwner,
    tracked observed: &SeenLink,
    initial: ThreadView,
)
    requires
        log.id() == written.write.instance_id(),
        observed.agrees(*written, initial),
    ensures
        observed.load.timestamp == written.write.value().at,
        observed.receipt.element().1 == written.write.value().successor,
{
    log.observed_current(
        observed.receipt.element().0, observed.receipt.element().1, &written.write, &observed.receipt,
    );
}

} // verus!
