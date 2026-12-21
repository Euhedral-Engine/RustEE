// verus: proven
//! Incarnations and reader ownership of one reusable bank.

use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;

use super::super::word::MAX_READERS;
use super::lemma_multiset_empty_len;

verus! {

pub ghost struct GateState {
    pub closed: bool,
    pub generation: nat,
    pub floor: Option<ThreadView>,
    pub count: nat,
}

impl GateState {
    pub open spec fn word(self) -> int {
        self.count as int + if self.closed { MAX_READERS as int + 1 } else { 0 }
    }
}

pub(in crate::pool::banked_lifo) proof fn carries_floor(
    step: UpdateData, floor: Option<ThreadView>,
)
    requires
        step.store_message_view.contains_strict(step.load_message_view),
        floor.is_some() ==> step.load_message_view.contains(floor.unwrap()),
    ensures floor.is_some() ==> step.store_message_view.contains(floor.unwrap()),
{
    if let Some(floor) = floor {
        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
        ThreadView::contains_trans(step.store_message_view, step.load_message_view, floor);
    }
}

} // verus!

tokenized_state_machine! {
gate_model {
    fields {
        #[sharding(variable)]
        pub state: GateState,
        #[sharding(multiset)]
        pub readers: Multiset<nat>,
        #[sharding(option)]
        pub activation: Option<nat>,
    }

    #[invariant]
    pub fn count_readers(&self) -> bool {
        self.state.count == self.readers.len()
    }

    #[invariant]
    pub fn count_in_range(&self) -> bool {
        self.state.count <= MAX_READERS
    }

    #[invariant]
    pub fn only_current_readers(&self) -> bool {
        forall|generation: nat| #[trigger] self.readers.count(generation) > 0
            ==> generation == self.state.generation
    }

    #[invariant]
    pub fn one_open_incarnation(&self) -> bool {
        self.activation == if self.state.closed { None } else { Some(self.state.generation) }
    }

    init! {
        initialize(closed: bool) {
            init state = GateState { closed, generation: 0, count: 0, floor: None };
            init readers = Multiset::empty();
            init activation = if closed { None } else { Some(0nat) };
        }
    }

    transition! {
        enter(generation: nat) {
            require(!pre.state.closed && pre.state.count < MAX_READERS);
            require(generation == pre.state.generation);
            add readers += { generation };
            update state = GateState { count: pre.state.count + 1, ..pre.state };
        }
    }

    transition! {
        leave(generation: nat) {
            remove readers -= { generation };
            assert(pre.state.count > 0 && pre.state.generation == generation);
            update state = GateState { count: (pre.state.count - 1) as nat, ..pre.state };
        }
    }

    transition! {
        close(generation: nat, floor: ThreadView) {
            remove activation -= Some(generation);
            update state = GateState { closed: true, floor: Some(floor), ..pre.state };
        }
    }

    transition! {
        reopen(generation: nat) {
            require(generation == pre.state.generation);
            require(pre.state.closed && pre.state.count == 0);
            add activation += Some(generation + 1);
            update state = GateState {
                closed: false,
                generation: pre.state.generation + 1,
                count: 0,
                floor: pre.state.floor,
            };
        }
    }

    property! {
        state_count_in_range() {
            assert(pre.state.count <= MAX_READERS);
        }
    }

    property! {
        live_reader(generation: nat) {
            have readers >= { generation };
            assert(pre.state.count > 0 && pre.state.generation == generation);
        }
    }

    property! {
        active_permit(generation: nat) {
            have activation >= Some(generation);
            assert(!pre.state.closed && pre.state.generation == generation);
        }
    }

    property! {
        reader_incarnation(reader: nat, generation: nat) {
            have readers >= { reader };
            have activation >= Some(generation);
            assert(reader == generation);
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, closed: bool) {
        broadcast use group_multiset_axioms;
    }

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self, generation: nat) {
        broadcast use group_multiset_axioms;
    }

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self, generation: nat) {
        broadcast use group_multiset_axioms;
        assert(pre.readers =~= post.readers.insert(generation));
    }

    #[inductive(close)]
    fn close_inductive(pre: Self, post: Self, generation: nat, floor: ThreadView) {}

    #[inductive(reopen)]
    fn reopen_inductive(pre: Self, post: Self, generation: nat) {
        lemma_multiset_empty_len(pre.readers);
        broadcast use group_multiset_axioms;
    }
}}

euhedral_weak_memory::objective_tokens!(gate_model { state, activation });

verus! {

pub(in crate::pool::banked_lifo) type ReaderLease = gate_model::readers;
pub(in crate::pool::banked_lifo) type Activation = gate_model::activation;
pub(in crate::pool::banked_lifo) tracked struct Reopened {
    pub tracked activation: Activation,
    pub ghost floor: Option<ThreadView>,
}

pub(in crate::pool::banked_lifo) tracked struct Admission {
    pub tracked lease: ReaderLease,
    pub ghost floor: Option<ThreadView>,
}

} // verus!
