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
use vstd::raw_ptr::Provenance;
use vstd::resource::Loc;

verus! {

pub ghost struct StackState {
    pub generation: nat,
    pub pushed: Seq<usize>,
    pub origins: Map<usize, Provenance>,
    pub fields: Map<usize, Loc>,
    pub linked: Set<Loc>,
    pub sealed: Option<(Sealed, nat, nat)>,
}

pub ghost struct SealRecord {
    pub generation: nat,
    pub pushed: Seq<usize>,
    pub origins: Map<usize, Provenance>,
    pub fields: Map<usize, Loc>,
    pub reason: Sealed,
    pub stamp: nat,
    pub winner: nat,
}

tokenized_state_machine!(StackOrder {
    fields {
        #[sharding(variable)]
        pub current: StackState,

        #[sharding(persistent_set)]
        pub admissions: Set<(nat, usize, Provenance, Loc)>,

        #[sharding(set)]
        pub offers: Set<(usize, Loc)>,

        #[sharding(variable)]
        pub outstanding: Set<(usize, Loc)>,

        #[sharding(persistent_set)]
        pub seals: Set<SealRecord>,

        #[sharding(set)]
        pub winners: Set<nat>,

        #[sharding(variable)]
        pub next_seal: nat,

        #[sharding(set)]
        pub attempts: Set<nat>,
    }

    init! {
        open() {
            init current = StackState {
                generation: 0, pushed: Seq::empty(), origins: Map::empty(), fields: Map::empty(), linked: Set::empty(), sealed: None
            };
            init admissions = Set::empty();
            init offers = Set::empty();
            init outstanding = Set::empty();
            init seals = Set::empty();
            init winners = Set::empty();
            init next_seal = 0;
            init attempts = Set::empty();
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
            require pre.current.sealed.is_some();
            remove offers -= set { (address, link) };
            update outstanding = pre.outstanding.remove((address, link));
        }
    }

    transition! {
        record_push(address: usize, link: Loc, origin: Provenance) {
            require pre.current.sealed.is_none();
            remove offers -= set { (address, link) };
            update outstanding = pre.outstanding.remove((address, link));
            update current = StackState {
                pushed: pre.current.pushed.push(address),
                origins: pre.current.origins.insert(address, origin),
                fields: pre.current.fields.insert(address, link),
                linked: pre.current.linked.insert(link),
                ..pre.current
            };
            add admissions (union)= set { (pre.current.generation, address, origin, link) };
        }
    }

    transition! {
        begin_seal() {
            add attempts += set { pre.next_seal };
            update next_seal = pre.next_seal + 1;
        }
    }

    transition! {
        lose_seal(attempt: nat) {
            remove attempts -= set { attempt };
        }
    }

    transition! {
        seal(reason: Sealed, stamp: nat, attempt: nat) {
            remove attempts -= set { attempt };
            require pre.current.sealed.is_none();
            update current = StackState { sealed: Some((reason, stamp, attempt)), ..pre.current };
            add seals (union)= set { SealRecord {
                generation: pre.current.generation, pushed: pre.current.pushed, origins: pre.current.origins,
                fields: pre.current.fields, reason, stamp, winner: attempt,
            } };
            add winners += set { pre.current.generation };
        }
    }

    transition! {
        observe_seal(reason: Sealed, stamp: nat, attempt: nat) {
            require pre.current.sealed == Some((reason, stamp, attempt));
            let recorded = SealRecord {
                generation: pre.current.generation, pushed: pre.current.pushed, origins: pre.current.origins,
                fields: pre.current.fields, reason, stamp, winner: attempt,
            };
            add seals (union)= set { recorded };
        }
    }

    transition! {
        reopen() {
            require pre.outstanding.is_empty();
            require pre.current.sealed.is_some() || pre.current.pushed.len() == 0;
            update current = StackState {
                generation: pre.current.generation + 1, pushed: Seq::empty(), origins: Map::empty(), fields: Map::empty(), linked: Set::empty(), sealed: None,
            };
        }
    }

    property! {
        pending_seal(attempt: nat, winner: nat) {
            have attempts >= set { attempt };
            require pre.current.sealed.is_some() && winner == pre.current.sealed.unwrap().2;
            assert winner != attempt;
        }
    }

    property! {
        seal_is_current(record: SealRecord) {
            have seals >= set { record };
            assert record.generation == pre.current.generation
                ==> pre.current.sealed == Some((record.reason, record.stamp, record.winner))
                    && pre.current.pushed == record.pushed && pre.current.origins == record.origins && pre.current.fields == record.fields;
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
        matches_seal(generation: nat, address: usize, origin: Provenance, link: Loc, seal: SealRecord) {
            have admissions >= set { (generation, address, origin, link) };
            have seals >= set { seal };
            assert generation == seal.generation
                ==> seal.pushed.contains(address) && seal.origins.dom().contains(address) && seal.origins[address] == origin
                    && seal.fields.dom().contains(address) && seal.fields[address] == link;
        }
    }

    property! {
        same_seal(first: SealRecord, second: SealRecord) {
            have seals >= set { first };
            have seals >= set { second };
            assert first.generation == second.generation ==> first == second;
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
        &&& self.current.origins.dom() =~= self.current.pushed.to_set()
        &&& self.current.fields.dom() =~= self.current.pushed.to_set()
        &&& forall|address: usize, origin: Provenance, link: Loc|
            #[trigger] self.admissions.contains((self.current.generation, address, origin, link))
            <==> self.current.origins.dom().contains(address) && self.current.origins[address] == origin
                && self.current.fields.dom().contains(address) && self.current.fields[address] == link
    }

    #[invariant]
    pub fn unique_addresses(&self) -> bool {
        self.current.pushed.no_duplicates()
    }

    #[invariant]
    pub fn no_future_admission(&self) -> bool {
        forall|generation: nat, address: usize, origin: Provenance, link: Loc| #[trigger] self.admissions.contains((generation, address, origin, link))
            ==> generation <= self.current.generation
    }

    #[invariant]
    pub fn no_future_seal(&self) -> bool {
        forall|seal: SealRecord| #[trigger] self.seals.contains(seal) ==> seal.generation <= self.current.generation
    }

    #[invariant]
    pub fn current_seal(&self) -> bool {
        &&& forall|seal: SealRecord| #[trigger] self.seals.contains(seal) && seal.generation == self.current.generation
            ==> self.current.sealed == Some((seal.reason, seal.stamp, seal.winner)) && self.current.pushed == seal.pushed && self.current.origins == seal.origins && self.current.fields == seal.fields
        &&& self.current.sealed.is_some() ==> self.seals.contains(SealRecord {
            generation: self.current.generation, pushed: self.current.pushed,
            origins: self.current.origins, fields: self.current.fields,
            reason: self.current.sealed.unwrap().0, stamp: self.current.sealed.unwrap().1, winner: self.current.sealed.unwrap().2,
        })
    }

    #[invariant]
    pub fn pending_seals_are_fresh(&self) -> bool {
        &&& forall|attempt: nat| #[trigger] self.attempts.contains(attempt) ==> attempt < self.next_seal
        &&& self.current.sealed.is_some() ==> {
            &&& self.current.sealed.unwrap().2 < self.next_seal
            &&& !self.attempts.contains(self.current.sealed.unwrap().2)
        }
    }

    #[invariant]
    pub fn winner_already_sealed(&self) -> bool {
        forall|generation: nat| #[trigger] self.winners.contains(generation)
            ==> generation <= self.current.generation && (generation == self.current.generation ==> self.current.sealed.is_some())
    }

    #[invariant]
    pub fn one_seal_per_generation(&self) -> bool {
        forall|a: SealRecord, b: SealRecord| #![trigger self.seals.contains(a), self.seals.contains(b)]
            self.seals.contains(a) && self.seals.contains(b) && a.generation == b.generation ==> a == b
    }

    #[invariant]
    pub fn every_admission_precedes_its_seal(&self) -> bool {
        forall|seal: SealRecord, address: usize, origin: Provenance, link: Loc|
            #![trigger self.seals.contains(seal), self.admissions.contains((seal.generation, address, origin, link))]
            self.seals.contains(seal) && self.admissions.contains((seal.generation, address, origin, link))
                ==> seal.pushed.contains(address) && seal.origins.dom().contains(address) && seal.origins[address] == origin
                    && seal.fields.dom().contains(address) && seal.fields[address] == link
    }

    #[inductive(open)]
    fn open_inductive(post: Self) {}

    #[inductive(begin_offer)]
    fn begin_offer_inductive(pre: Self, post: Self, address: usize, link: Loc) {}

    #[inductive(refuse)]
    fn refuse_inductive(pre: Self, post: Self, address: usize, link: Loc) {}

    #[inductive(record_push)]
    fn record_push_inductive(pre: Self, post: Self, address: usize, link: Loc, origin: Provenance) {
        broadcast use vstd::seq_lib::group_seq_properties;
    }

    #[inductive(begin_seal)]
    fn begin_seal_inductive(pre: Self, post: Self) {}

    #[inductive(lose_seal)]
    fn lose_seal_inductive(pre: Self, post: Self, attempt: nat) {}

    #[inductive(seal)]
    fn seal_inductive(pre: Self, post: Self, reason: Sealed, stamp: nat, attempt: nat) {}

    #[inductive(observe_seal)]
    fn observe_seal_inductive(pre: Self, post: Self, reason: Sealed, stamp: nat, attempt: nat) {}

    #[inductive(reopen)]
    fn reopen_inductive(pre: Self, post: Self) {}
});

objective_tokens!(StackOrder { current, admissions, offers, outstanding, seals, winners, next_seal, attempts });

} // verus!
