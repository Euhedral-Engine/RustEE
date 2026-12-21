// verus: proven
//! The slot's writes and the unique occurrence each swap removes.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

pub ghost struct Exchange {
    pub source: (nat, Option<Loc>),
    pub written: (nat, Option<Loc>),
}

tokenized_state_machine!(MailboxHistory {
    fields {
        #[sharding(variable)]
        pub tip: nat,

        #[sharding(variable)]
        pub writes: Map<nat, Option<Loc>>,

        #[sharding(persistent_set)]
        pub observations: Set<(nat, Option<Loc>)>,

        #[sharding(persistent_set)]
        pub exchanges: Set<Exchange>,
    }

    init! {
        empty(initial: nat) {
            init tip = initial;
            init writes = Map::empty().insert(initial, None);
            init observations = Set::empty();
            init exchanges = Set::empty();
        }
    }

    transition! {
        exchange(at: nat, installed: Option<Loc>) {
            require at == pre.tip + 1;
            update tip = at;
            update writes = pre.writes.insert(at, installed);
            add observations (union)= set { (at, installed) };
            add exchanges (union)= set { Exchange {
                source: (pre.tip, pre.writes[pre.tip]), written: (at, installed),
            } };
        }
    }

    transition! {
        observe(stamp: nat, occupant: Option<Loc>) {
            require pre.writes.dom().contains(stamp) && pre.writes[stamp] == occupant;
            add observations (union)= set { (stamp, occupant) };
        }
    }

    transition! {
        observe_exchange(step: Exchange) {
            require step.written.0 == step.source.0 + 1;
            require pre.writes.dom().contains(step.source.0) && pre.writes[step.source.0] == step.source.1;
            require pre.writes.dom().contains(step.written.0) && pre.writes[step.written.0] == step.written.1;
            add exchanges (union)= set { step };
        }
    }

    property! {
        recorded(entry: (nat, Option<Loc>)) {
            have observations >= set { entry };
            assert pre.writes.dom().contains(entry.0) && pre.writes[entry.0] == entry.1;
        }
    }

    property! {
        same_write(a: (nat, Option<Loc>), b: (nat, Option<Loc>)) {
            have observations >= set { a };
            have observations >= set { b };
            assert a.0 == b.0 ==> a.1 == b.1;
        }
    }

    #[invariant]
    pub fn no_future_write(&self) -> bool {
        self.writes.dom().contains(self.tip)
            && forall|stamp: nat| #[trigger] self.writes.dom().contains(stamp) ==> stamp <= self.tip
    }

    property! {
        written_through(stamp: nat) {
            require pre.writes.dom().contains(stamp);
            assert stamp <= pre.tip;
        }
    }

    property! {
        successor_is_written(stamp: nat) {
            require pre.writes.dom().contains(stamp) && stamp < pre.tip;
            assert pre.writes.dom().contains(stamp + 1);
        }
    }

    #[invariant]
    pub fn writes_are_contiguous(&self) -> bool {
        forall|stamp: nat| #[trigger] self.writes.dom().contains(stamp) && stamp < self.tip
            ==> self.writes.dom().contains(stamp + 1)
    }

    #[invariant]
    pub fn written_exchanges(&self) -> bool {
        forall|at: nat| #[trigger] self.writes.dom().contains(at) && self.writes.dom().contains(at + 1)
            ==> self.exchanges.contains(Exchange {
                source: (at, self.writes[at]), written: (at + 1, self.writes[at + 1]),
            })
    }

    #[invariant]
    pub fn exchange_contents(&self) -> bool {
        forall|step: Exchange| #[trigger] self.exchanges.contains(step) ==> {
            &&& step.written.0 == step.source.0 + 1
            &&& self.writes.dom().contains(step.source.0)
            &&& self.writes.dom().contains(step.written.0)
            &&& self.writes[step.source.0] == step.source.1
            &&& self.writes[step.written.0] == step.written.1
        }
    }

    #[invariant]
    pub fn observations_match(&self) -> bool {
        forall|entry: (nat, Option<Loc>)| #[trigger] self.observations.contains(entry)
            ==> self.writes.dom().contains(entry.0) && self.writes[entry.0] == entry.1
    }

    #[inductive(empty)]
    fn empty_inductive(post: Self, initial: nat) {}

    #[inductive(exchange)]
    fn exchange_inductive(pre: Self, post: Self, at: nat, installed: Option<Loc>) {}

    #[inductive(observe_exchange)]
    fn observe_exchange_inductive(pre: Self, post: Self, step: Exchange) {}

    #[inductive(observe)]
    fn observe_inductive(pre: Self, post: Self, stamp: nat, occupant: Option<Loc>) {}
});

objective_tokens!(MailboxHistory { tip, writes, observations, exchanges });

} // verus!
