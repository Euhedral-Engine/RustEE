// verus: proven
//! A generation's pushed addresses and its unique sealing receipt.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::Sealed;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::resource::Loc;

verus! {

pub ghost struct StackState {
    pub generation: nat,
    pub pushed: Seq<usize>,
    pub linked: Set<Loc>,
    pub reason: Option<Sealed>,
}

pub ghost struct SealRecord {
    pub generation: nat,
    pub pushed: Seq<usize>,
    pub reason: Sealed,
}

tokenized_state_machine!(StackOrder {
    fields {
        #[sharding(variable)]
        pub current: StackState,

        #[sharding(persistent_set)]
        pub admissions: Set<(nat, usize)>,

        #[sharding(set)]
        pub offers: Set<(usize, Loc)>,

        #[sharding(variable)]
        pub outstanding: Set<(usize, Loc)>,

        #[sharding(persistent_set)]
        pub seals: Set<SealRecord>,
    }

    init! {
        open() {
            init current = StackState { generation: 0, pushed: Seq::empty(), linked: Set::empty(), reason: None };
            init admissions = Set::empty();
            init offers = Set::empty();
            init outstanding = Set::empty();
            init seals = Set::empty();
        }
    }

    transition! {
        begin_offer(address: usize, link: Loc) {
            require address >= 4;
            require !pre.current.pushed.contains(address);
            require !pre.current.linked.contains(link);
            require forall|other: (usize, Loc)| #[trigger] pre.outstanding.contains(other)
                ==> other.0 != address && other.1 != link;
            add offers += set { (address, link) };
            update outstanding = pre.outstanding.insert((address, link));
        }
    }

    transition! {
        refuse(address: usize, link: Loc) {
            require pre.current.reason.is_some();
            remove offers -= set { (address, link) };
            update outstanding = pre.outstanding.remove((address, link));
        }
    }

    transition! {
        record_push(address: usize, link: Loc) {
            require pre.current.reason.is_none();
            remove offers -= set { (address, link) };
            update outstanding = pre.outstanding.remove((address, link));
            update current = StackState {
                pushed: pre.current.pushed.push(address), linked: pre.current.linked.insert(link), ..pre.current
            };
            add admissions (union)= set { (pre.current.generation, address) };
        }
    }

    transition! {
        seal(reason: Sealed) {
            require pre.current.reason.is_none();
            update current = StackState { reason: Some(reason), ..pre.current };
            add seals (union)= set { SealRecord {
                generation: pre.current.generation, pushed: pre.current.pushed, reason,
            } };
        }
    }

    transition! {
        reopen() {
            require pre.outstanding.is_empty();
            require pre.current.reason.is_some() || pre.current.pushed.len() == 0;
            update current = StackState {
                generation: pre.current.generation + 1, pushed: Seq::empty(), linked: Set::empty(), reason: None,
            };
        }
    }

    property! {
        unique_list() {
            assert pre.current.pushed.no_duplicates();
        }
    }

    property! {
        pending_offer(address: usize, link: Loc) {
            have offers >= set { (address, link) };
            assert pre.outstanding.contains((address, link)) && address >= 4
                && !pre.current.pushed.contains(address) && !pre.current.linked.contains(link);
        }
    }

    property! {
        matches_seal(generation: nat, address: usize, seal: SealRecord) {
            have admissions >= set { (generation, address) };
            have seals >= set { seal };
            assert generation == seal.generation ==> seal.pushed.contains(address);
        }
    }

    property! {
        sealed_in_generation(seal: SealRecord) {
            have seals >= set { seal };
            assert seal.generation == pre.current.generation ==> pre.current.reason == Some(seal.reason);
        }
    }

    #[invariant]
    pub fn pending_offers_are_distinct(&self) -> bool {
        &&& self.offers =~= self.outstanding
        &&& forall|entry: (usize, Loc)| #[trigger] self.outstanding.contains(entry)
            ==> entry.0 >= 4 && !self.current.pushed.contains(entry.0) && !self.current.linked.contains(entry.1)
        &&& forall|a: (usize, Loc), b: (usize, Loc)|
            #![trigger self.outstanding.contains(a), self.outstanding.contains(b)]
            self.outstanding.contains(a) && self.outstanding.contains(b) && (a.0 == b.0 || a.1 == b.1)
                ==> a == b
    }

    #[invariant]
    pub fn current_admissions(&self) -> bool {
        forall|address: usize| #[trigger] self.admissions.contains((self.current.generation, address))
            <==> self.current.pushed.contains(address)
    }

    #[invariant]
    pub fn unique_addresses(&self) -> bool {
        self.current.pushed.no_duplicates()
    }

    #[invariant]
    pub fn no_future_admission(&self) -> bool {
        forall|generation: nat, address: usize| #[trigger] self.admissions.contains((generation, address))
            ==> generation <= self.current.generation
    }

    #[invariant]
    pub fn no_future_seal(&self) -> bool {
        forall|seal: SealRecord| #[trigger] self.seals.contains(seal) ==> seal.generation <= self.current.generation
    }

    #[invariant]
    pub fn current_seal(&self) -> bool {
        &&& forall|seal: SealRecord| #[trigger] self.seals.contains(seal) && seal.generation == self.current.generation
            ==> self.current.reason == Some(seal.reason) && self.current.pushed == seal.pushed
        &&& self.current.reason.is_some() ==> self.seals.contains(SealRecord {
            generation: self.current.generation, pushed: self.current.pushed, reason: self.current.reason.unwrap(),
        })
    }

    #[invariant]
    pub fn one_seal_per_generation(&self) -> bool {
        forall|a: SealRecord, b: SealRecord| #![trigger self.seals.contains(a), self.seals.contains(b)]
            self.seals.contains(a) && self.seals.contains(b) && a.generation == b.generation ==> a == b
    }

    #[invariant]
    pub fn every_admission_precedes_its_seal(&self) -> bool {
        forall|seal: SealRecord, address: usize|
            #![trigger self.seals.contains(seal), self.admissions.contains((seal.generation, address))]
            self.seals.contains(seal) && self.admissions.contains((seal.generation, address))
                ==> seal.pushed.contains(address)
    }

    #[inductive(open)]
    fn open_inductive(post: Self) {}

    #[inductive(begin_offer)]
    fn begin_offer_inductive(pre: Self, post: Self, address: usize, link: Loc) {}

    #[inductive(refuse)]
    fn refuse_inductive(pre: Self, post: Self, address: usize, link: Loc) {}

    #[inductive(record_push)]
    fn record_push_inductive(pre: Self, post: Self, address: usize, link: Loc) {
        broadcast use vstd::seq_lib::group_seq_properties;
    }

    #[inductive(seal)]
    fn seal_inductive(pre: Self, post: Self, reason: Sealed) {}

    #[inductive(reopen)]
    fn reopen_inductive(pre: Self, post: Self) {}
});

objective_tokens!(StackOrder { current, admissions, offers, outstanding, seals });

} // verus!
