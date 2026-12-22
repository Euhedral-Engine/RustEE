// verus: proven
//! Generation-indexed custody of initialized detached epoch fields.

use super::epoch_segments::EpochSegments;
use super::epoch_word::EpochReset;
use super::metadata::MetadataKey;
use super::pending::PendingBinding;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(epoch_presence {
    Instance,
    current,
    published,
    cursor_reads
});

verus! {
pub ghost struct EpochPresence {
    pub generation: nat,
    pub present: bool,
    pub active: Option<EpochSegments>,
    pub progress: Map<nat, (u64, nat)>,
}
}

tokenized_state_machine! {
    epoch_presence {
        fields {
            #[sharding(variable)]
            pub current: EpochPresence,
            #[sharding(storage_map)]
            pub segments: Map<nat, EpochSegments>,
            #[sharding(persistent_set)]
            pub published: Set<nat>,
            #[sharding(persistent_set)]
            pub cursor_reads: Set<(nat, nat, (u64, nat))>,
        }

        #[invariant]
        pub fn tracks_generation(&self) -> bool {
            let at = self.current.generation;
            &&& self.published.contains(at) == self.current.present
            &&& self.current.active.is_some() ==> self.current.present
            &&& self.segments.get(at) == self.current.active
            &&& self.current.active.is_some() ==> self.current.active.unwrap().progress == self.current.progress
            &&& forall|read: (nat, nat, (u64, nat))| #[trigger] self.cursor_reads.contains(read) ==> {
                &&& read.0 <= at
                &&& read.0 == at ==> self.current.present && self.current.progress.get(read.1) == Some(read.2)
            }
            &&& forall|earlier: nat| #[trigger] self.published.contains(earlier) ==> earlier <= at
            &&& forall|earlier: nat| #[trigger] self.segments.dom().contains(earlier) ==> earlier <= at
        }

        init! {
            initialize(generation: nat) {
                init current = EpochPresence { generation, present: false, active: None, progress: Map::empty() };
                init segments = Map::empty();
                init published = Set::empty();
                init cursor_reads = Set::empty();
            }
        }

        transition! {
            reset(generation: nat) {
                require(pre.current.generation < generation);
                require(!pre.current.present);
                update current = EpochPresence { generation, present: false, active: None, progress: Map::empty() };
            }
        }

        transition! {
            retire_empty(generation: nat, state: EpochSegments) {
                require(pre.current.generation < generation);
                require(pre.current.active == Some(state));
                require(state.empty_for_retirement());
                withdraw segments -= [pre.current.generation => state];
                update current = EpochPresence { generation, present: false, active: None, progress: Map::empty() };
            }
        }

        transition! {
            publish(state: EpochSegments) {
                require(!pre.current.present);
                let at = pre.current.generation;
                add published (union)= set {at};
                deposit segments += [at => state];
                update current = EpochPresence { generation: at, present: true, active: Some(state), progress: state.progress };
            }
        }

        transition! {
            take(state: EpochSegments) {
                require(pre.current.active == Some(state));
                assert(pre.current.progress == state.progress);
                withdraw segments -= [pre.current.generation => state];
                update current = EpochPresence { active: None, ..pre.current };
            }
        }

        transition! {
            put(state: EpochSegments) {
                require(pre.current.present && pre.current.active.is_none());
                require(pre.current.progress.submap_of(state.progress));
                deposit segments += [pre.current.generation => state];
                update current = EpochPresence { active: Some(state), progress: state.progress, ..pre.current };
            }
        }

        transition! {
            read_cursor(timestamp: nat, message: (u64, nat)) {
                require(pre.current.present && pre.current.progress.get(timestamp) == Some(message));
                add cursor_reads (union)= set { (pre.current.generation, timestamp, message) };
            }
        }

        property! {
            exposes_progress(state: EpochSegments) {
                require(pre.current.active == Some(state));
                assert(pre.current.progress == state.progress);
            }
        }

        property! {
            agrees_cursor(generation: nat, timestamp: nat, message: (u64, nat)) {
                have cursor_reads >= set { (generation, timestamp, message) };
                assert(generation == pre.current.generation ==>
                    pre.current.progress.get(timestamp) == Some(message));
            }
        }

        property! {
            borrow_state(state: EpochSegments) {
                require(pre.current.active == Some(state));
                guard segments >= [pre.current.generation => state];
            }
        }

        property! {
            observed(generation: nat) {
                have published >= set {generation};
                assert(pre.current.generation == generation ==> pre.current.present);
            }
        }

        #[inductive(initialize)]
        fn initialize_inductive(post: Self, generation: nat) {}

        #[inductive(reset)]
        fn reset_inductive(pre: Self, post: Self, generation: nat) {}

        #[inductive(retire_empty)]
        fn retire_empty_inductive(pre: Self, post: Self, generation: nat, state: EpochSegments) {}

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, state: EpochSegments) {}

        #[inductive(take)]
        fn take_inductive(pre: Self, post: Self, state: EpochSegments) {}

        #[inductive(read_cursor)]
        fn read_cursor_inductive(pre: Self, post: Self, timestamp: nat, message: (u64, nat)) {}

        #[inductive(put)]
        fn put_inductive(pre: Self, post: Self, state: EpochSegments) {}
    }
}

verus! {

pub(in crate::pool::banked_lifo) type EpochFieldKey = (CellId, CellId, Loc, MetadataKey, InstanceId, InstanceId, bool);
type Points = (AtomicPointsTo<u64>, AtomicPointsTo<u32>);
type Presence = (epoch_presence::Instance, (epoch_presence::current, Option<epoch_presence::published>));
pub(in crate::pool::banked_lifo) type EpochFields = (Points, (GhostVarAuth<EpochReset>, Presence));

pub tracked struct EpochAdoption {
    pub tracked present: epoch_presence::published,
    pub tracked binding: PendingBinding,
}

} // verus!
