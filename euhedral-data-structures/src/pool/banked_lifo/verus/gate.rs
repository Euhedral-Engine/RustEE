// verus: proven
//! Incarnations and reader ownership of one reusable bank.

use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;

use super::super::word::MAX_READERS;
use super::lemma_multiset_empty_len;
use super::tags::FrozenObservation;

verus! {

pub ghost struct GateState {
    pub closed: bool,
    pub generation: nat,
    pub floor: Option<ThreadView>,
    pub retired: Option<nat>,
    pub sealed_point: Option<AtomicPointsTo<u64>>,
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
        pub activation: Option<(nat, bool)>,
        #[sharding(persistent_set)]
        pub published: Set<nat>,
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
        &&& self.activation.is_none() == self.state.closed
        &&& self.activation.is_some() ==> self.activation.unwrap().0 == self.state.generation
    }

    #[invariant]
    pub fn previous_publications(&self) -> bool {
        forall|generation: nat| #[trigger] self.published.contains(generation) ==>
            generation <= self.state.generation
    }

    #[invariant]
    pub fn active_use_is_unique(&self) -> bool {
        self.activation.is_some() ==>
            self.published.contains(self.state.generation) == self.activation.unwrap().1
    }

    #[invariant]
    pub fn closed_generations_have_retired(&self) -> bool {
        &&& self.state.retired.is_some() == self.state.sealed_point.is_some()
        &&& self.state.retired.is_some() ==> self.state.retired.unwrap() <= self.state.generation
        &&& self.state.retired.is_some() && !self.state.closed ==>
            self.state.retired.unwrap() < self.state.generation
        &&& forall|p: nat| #[trigger] self.published.contains(p)
            && (p < self.state.generation || self.state.closed) ==>
                self.state.retired.is_some() && p <= self.state.retired.unwrap()
    }

    init! {
        initialize(closed: bool) {
            init state = GateState { closed, generation: 0, count: 0, floor: None, retired: None, sealed_point: None };
            init readers = Multiset::empty();
            init activation = if closed { None } else { Some((0nat, false)) };
            init published = Set::empty();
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
        close(permit: (nat, bool), floor: ThreadView, sealed_point: Option<AtomicPointsTo<u64>>) {
            require(sealed_point.is_some() == permit.1);
            remove activation -= Some(permit);
            update state = GateState {
                closed: true,
                floor: Some(floor),
                retired: if permit.1 { Some(permit.0) } else { pre.state.retired },
                sealed_point: if permit.1 { sealed_point } else { pre.state.sealed_point },
                ..pre.state
            };
        }
    }

    transition! {
        reopen(generation: nat) {
            require(generation == pre.state.generation);
            require(pre.state.closed && pre.state.count == 0);
            add activation += Some((generation + 1, false));
            update state = GateState {
                closed: false,
                generation: pre.state.generation + 1,
                count: 0,
                floor: pre.state.floor,
                retired: pre.state.retired,
                sealed_point: pre.state.sealed_point,
            };
        }
    }

    transition! {
        publish(generation: nat) {
            remove activation -= Some((generation, false));
            add activation += Some((generation, true));
            add published (union)= set { generation };
        }
    }

    property! {
        after_published(prior: nat, opening: nat) {
            have published >= set { prior };
            have activation >= Some((opening, false));
            assert(prior < opening);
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
            have activation >= Some((generation, true));
            assert(!pre.state.closed && pre.state.generation == generation);
        }
    }

    property! {
        reader_incarnation(reader: nat, generation: nat) {
            have readers >= { reader };
            have activation >= Some((generation, true));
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
    fn close_inductive(pre: Self, post: Self, permit: (nat, bool), floor: ThreadView, sealed_point: Option<AtomicPointsTo<u64>>) {}

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, generation: nat) {}

    #[inductive(reopen)]
    fn reopen_inductive(pre: Self, post: Self, generation: nat) {
        lemma_multiset_empty_len(pre.readers);
        broadcast use group_multiset_axioms;
    }
}}

euhedral_weak_memory::objective_tokens!(gate_model {
    state,
    activation,
    published
});

verus! {

pub(in crate::pool::banked_lifo) type ReaderLease = gate_model::readers;
pub(in crate::pool::banked_lifo) type Activation = gate_model::activation;
pub(in crate::pool::banked_lifo) type Published = gate_model::published;
pub(in crate::pool::banked_lifo) tracked struct Reopened {
    pub tracked activation: Activation,
    pub ghost floor: Option<ThreadView>,
    pub tracked retired: Option<FrozenObservation>,
}

pub(in crate::pool::banked_lifo) tracked struct Admission {
    pub tracked lease: ReaderLease,
    pub ghost floor: Option<ThreadView>,
    pub tracked retired: Option<FrozenObservation>,
}


pub(in crate::pool::banked_lifo) proof fn publish_bank(
    tracked model: &gate_model::Instance,
    tracked prior: Option<Published>,
    tracked opening: Activation,
) -> (tracked result: (Activation, Published))
    requires
        opening.instance_id() == model.id(),
        !opening.value().1,
        prior.is_some() ==> prior.unwrap().instance_id() == model.id(),
    ensures
        result.0.instance_id() == model.id(),
        result.0.value() == (opening.value().0, true),
        result.1.instance_id() == model.id(),
        result.1.element() == result.0.value().0,
        prior.is_some() ==> prior.unwrap().element() < result.1.element(),
{
    let generation = opening.value().0;
    if let Some(previous) = &prior {
        model.after_published(previous.element(), generation, &opening, previous);
    }
    let tracked (Tracked(active), Tracked(published)) = model.publish(generation, opening);
    (active, published)
}

} // verus!
