// verus: proven
//! Incarnations and reader ownership of one reusable bank.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::atomic_weak::update_fail;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::multiset::Multiset;
use vstd::multiset::group_multiset_axioms;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::tagged::tag;
use super::super::word::{CLOSED, COHORT, MAX_READERS};
use super::lemma_multiset_empty_len;
use super::refs_history::CountObservation;
use super::tags::{FrozenObservation, MarkObservation, TaggedMutation, covers_updates};
use euhedral_weak_memory::atomic_weak::AtomicHistory;

verus! {

/// Generation zero starts open at construction. A later opening
/// carries the actual write that cleared the closed bit.
pub type Opening = Option<(AtomicPointsTo<u64>, nat)>;

pub open spec fn acquired(opening: Opening, view: ThreadView) -> bool {
    opening.is_some() ==> {
        let (point, at) = opening.unwrap();
        &&& point.get_timestamp(view).is_some()
        &&& at <= point.get_timestamp(view).unwrap()
    }
}

pub proof fn carry_opening(opening: Opening, before: ThreadView, after: ThreadView)
    requires acquired(opening, before), after.contains(before),
    ensures acquired(opening, after),
{
    if let Some((point, _)) = opening {
        point.get_timestamp_monotonic(after, before);
    }
}

pub ghost struct GateState {
    pub opening: Opening,
    pub last: nat,
    pub pristine: bool,
    pub closed: bool,
    pub generation: nat,
    pub floor: Option<ThreadView>,
    pub retired: Option<nat>,
    pub previous_retirement: Option<nat>,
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
        #[sharding(constant)]
        pub counter: CellId,
        #[sharding(variable)]
        pub state: GateState,
        #[sharding(multiset)]
        pub readers: Multiset<(nat, Option<nat>)>,
        #[sharding(option)]
        pub activation: Option<(nat, bool, Opening)>,
        #[sharding(persistent_set)]
        pub sealed: Set<(nat, CellId)>,
        #[sharding(persistent_set)]
        pub published: Set<nat>,
        #[sharding(variable)]
        pub startup: bool,
    }

    #[invariant]
    pub fn one_initial_reader(&self) -> bool {
        self.startup == self.state.pristine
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
        forall|admission: (nat, Option<nat>)| #[trigger] self.readers.count(admission) > 0
            ==> admission == (self.state.generation, self.state.previous_retirement)
    }

    #[invariant]
    pub fn one_open_incarnation(&self) -> bool {
        &&& self.activation.is_none() == self.state.closed
        &&& self.activation.is_some() ==> self.activation.unwrap().0 == self.state.generation
        &&& self.activation.is_some() ==> self.activation.unwrap().2 == self.state.opening
    }

    #[invariant]
    pub fn closed_reads_before_opening(&self) -> bool {
        &&& self.state.opening.is_some() ==> self.state.opening.unwrap().0.loc() == self.counter
        &&& forall|read: (nat, CellId)| #[trigger] self.sealed.contains(read) ==>
            read.1 == self.counter && read.0 <= self.state.last
            && (self.state.closed || (self.state.opening.is_some() && read.0 < self.state.opening.unwrap().1))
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
            && p < self.state.generation ==>
                self.state.previous_retirement.is_some() && p <= self.state.previous_retirement.unwrap()
        &&& self.state.previous_retirement.is_some() ==> self.state.retired.is_some()
            && self.state.previous_retirement.unwrap() <= self.state.retired.unwrap()
        &&& !self.state.closed ==> self.state.previous_retirement == self.state.retired
        &&& self.state.closed && self.published.contains(self.state.generation) ==>
            self.state.retired == Some(self.state.generation)
    }

    init! {
        initialize(closed: bool, reserve: bool, first: nat, counter: CellId) {
            init startup = reserve;
            init counter = counter;
            init sealed = Set::empty();
            init state = GateState { opening: None, last: first, pristine: reserve, closed, generation: 0, count: 0, floor: None, retired: None, previous_retirement: None, sealed_point: None };
            init readers = Multiset::empty();
            init activation = if closed { None } else { Some((0nat, false, None)) };
            init published = Set::empty();
        }
    }

    property! {
        before_first_reader() {
            require(pre.startup);
            assert(pre.state.pristine);
        }
    }

    transition! {
        begin() {
            require(pre.startup);
            update startup = false;
            update state = GateState { pristine: false, ..pre.state };
        }
    }

    transition! {
        enter(admission: (nat, Option<nat>)) {
            require(!pre.state.closed && pre.state.count < MAX_READERS);
            require(admission == (pre.state.generation, pre.state.previous_retirement));
            add readers += { admission };
            update state = GateState { last: pre.state.last + 1, count: pre.state.count + 1, ..pre.state };
        }
    }

    transition! {
        leave(admission: (nat, Option<nat>)) {
            remove readers -= { admission };
            assert(pre.state.count > 0 && pre.state.generation == admission.0);
            update state = GateState { last: pre.state.last + 1, count: (pre.state.count - 1) as nat, ..pre.state };
        }
    }

    transition! {
        close(permit: (nat, bool, Opening), floor: ThreadView, sealed_point: Option<AtomicPointsTo<u64>>) {
            require(sealed_point.is_some() == permit.1);
            remove activation -= Some(permit);
            update state = GateState {
                last: pre.state.last + 1,
                closed: true,
                floor: Some(floor),
                retired: if permit.1 { Some(permit.0) } else { pre.state.retired },
                sealed_point: if permit.1 { sealed_point } else { pre.state.sealed_point },
                ..pre.state
            };
        }
    }

    transition! {
        reopen(generation: nat, point: AtomicPointsTo<u64>) {
            require(point.loc() == pre.counter);
            require(generation == pre.state.generation);
            require(pre.state.closed && pre.state.count == 0);
            add activation += Some((generation + 1, false, Some((point, pre.state.last + 1))));
            update state = GateState {
                last: pre.state.last + 1,
                opening: Some((point, pre.state.last + 1)),
                pristine: pre.state.pristine,
                closed: false,
                generation: pre.state.generation + 1,
                count: 0,
                floor: pre.state.floor,
                retired: pre.state.retired,
                previous_retirement: pre.state.retired,
                sealed_point: pre.state.sealed_point,
            };
        }
    }

    transition! {
        publish(generation: nat, start: Opening) {
            remove activation -= Some((generation, false, start));
            add activation += Some((generation, true, start));
            add published (union)= set { generation };
        }
    }

    property! {
        after_published(prior: nat, opening: nat, start: Opening) {
            have published >= set { prior };
            have activation >= Some((opening, false, start));
            assert(prior < opening);
        }
    }

    property! {
        state_count_in_range() {
            assert(pre.state.count <= MAX_READERS);
        }
    }

    property! {
        live_reader(admission: (nat, Option<nat>)) {
            have readers >= { admission };
            assert(pre.state.count > 0 && pre.state.generation == admission.0);
        }

    }

    property! {
        open_retirement() {
            require(!pre.state.closed);
            assert(pre.state.previous_retirement == pre.state.retired);
        }

    }

    property! {
        reader_publication(admission: (nat, Option<nat>), generation: nat) {
            have readers >= { admission };
            have published >= set { generation };
            assert(generation <= admission.0);
            assert(generation < admission.0 ==>
                admission.1.is_some() && generation <= admission.1.unwrap());
        }
    }

    property! {
        closing_permit(permit: (nat, bool, Opening)) {
            have activation >= Some(permit);
            assert(!pre.state.closed && pre.state.generation == permit.0);
        }
    }

    transition! {
        observe_closed(at: nat) {
            require(at <= pre.state.last);
            require(pre.state.closed || (pre.state.opening.is_some() && at < pre.state.opening.unwrap().1));
            add sealed (union)= set { (at, pre.counter) };
        }
    }

    property! {
        active_after(permit: (nat, bool, Opening), read: (nat, CellId)) {
            have activation >= Some(permit);
            have sealed >= set { read };
            assert(permit.2.is_some() && read.0 < permit.2.unwrap().1 && read.1 == permit.2.unwrap().0.loc());
        }
    }

    #[inductive(observe_closed)]
    fn observe_closed_inductive(pre: Self, post: Self, at: nat) {}

    property! {
        reader_incarnation(admission: (nat, Option<nat>), generation: nat, start: Opening) {
            have readers >= { admission };
            have activation >= Some((generation, true, start));
            assert(admission.0 == generation);
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, closed: bool, reserve: bool, first: nat, counter: CellId) {
        broadcast use group_multiset_axioms;
    }

    #[inductive(begin)]
    fn begin_inductive(pre: Self, post: Self) {}

    #[inductive(enter)]
    fn enter_inductive(pre: Self, post: Self, admission: (nat, Option<nat>)) {
        broadcast use group_multiset_axioms;
    }

    #[inductive(leave)]
    fn leave_inductive(pre: Self, post: Self, admission: (nat, Option<nat>)) {
        broadcast use group_multiset_axioms;
        assert(pre.readers =~= post.readers.insert(admission));
    }

    #[inductive(close)]
    fn close_inductive(pre: Self, post: Self, permit: (nat, bool, Opening), floor: ThreadView, sealed_point: Option<AtomicPointsTo<u64>>) {}

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, generation: nat, start: Opening) {}

    #[inductive(reopen)]
    fn reopen_inductive(pre: Self, post: Self, generation: nat, point: AtomicPointsTo<u64>) {
        lemma_multiset_empty_len(pre.readers);
        assert forall|p: nat| #[trigger] post.published.contains(p) && p < post.state.generation
            implies post.state.previous_retirement.is_some()
                && p <= post.state.previous_retirement.unwrap() by {
            if p == pre.state.generation {
                assert(pre.state.retired == Some(p));
            } else {
                assert(pre.state.previous_retirement.is_some());
                assert(pre.state.previous_retirement.unwrap() <= pre.state.retired.unwrap());
            }
        }
        broadcast use group_multiset_axioms;
    }
}}

euhedral_weak_memory::objective_tokens!(gate_model {
    startup,
    state,
    activation,
    sealed,
    published
});

verus! {

pub(in crate::pool::banked_lifo) type Sealed = gate_model::sealed;
pub(in crate::pool::banked_lifo) type ReaderLease = gate_model::readers;
pub(in crate::pool::banked_lifo) type Activation = gate_model::activation;
pub(in crate::pool::banked_lifo) type Published = gate_model::published;
pub(in crate::pool::banked_lifo) tracked struct Reopened {
    pub tracked activation: Activation,
    pub ghost floor: Option<ThreadView>,
    pub tracked retired: Option<FrozenObservation>,
    pub ghost step: Reopening,
}

pub(in crate::pool::banked_lifo) tracked struct Admission {
    pub tracked lease: ReaderLease,
    pub ghost floor: Option<ThreadView>,
    pub tracked retired: Option<FrozenObservation>,
}


/// One reader's decrement of the gate word: the only step of the gate's history that consumed the admission.
pub(in crate::pool::banked_lifo) tracked struct Departure {
    pub ghost admission: (nat, Option<nat>),
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl Departure {
    pub(in crate::pool::banked_lifo) open spec fn during(self, loc: CellId, invoked: ThreadView, returned: ThreadView) -> bool {
        let time = self.event.load_timestamp;
        let word = self.before.hist().value(time);
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& self.before.hist().is_max_timestamp(time)
        &&& self.after.hist().is_max_timestamp(time + 1)
        &&& word != 0 && word != CLOSED
        &&& update_success(self.before, self.after, self.entered, self.exited, word, (word - 1) as u64,
            Ordering::AcqRel, self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, invoked, returned),
    {
        ThreadView::contains_trans(self.entered, earlier, invoked);
        ThreadView::contains_trans(returned, later, self.exited);
    }
}

/// The step that cleared the closed bit of an empty gate word and opened the next activation.
pub(in crate::pool::banked_lifo) tracked struct Reopening {
    pub ghost generation: nat,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl Reopening {
    pub(in crate::pool::banked_lifo) open spec fn during(self, loc: CellId, invoked: ThreadView, returned: ThreadView) -> bool {
        let time = self.event.load_timestamp;
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& self.before.hist().is_max_timestamp(time)
        &&& self.after.hist().is_max_timestamp(time + 1)
        &&& update_success(self.before, self.after, self.entered, self.exited, CLOSED, 0u64,
            Ordering::AcqRel, self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, invoked, returned),
    {
        ThreadView::contains_trans(self.entered, earlier, invoked);
        ThreadView::contains_trans(returned, later, self.exited);
    }
}

/// The step that set the closed bit of the gate word for one activation, and the message it stored.
pub(in crate::pool::banked_lifo) tracked struct Closure {
    pub ghost generation: nat,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl Closure {
    pub(in crate::pool::banked_lifo) open spec fn message(self) -> nat {
        self.event.load_timestamp + 1
    }

    pub(in crate::pool::banked_lifo) open spec fn during(self, loc: CellId, invoked: ThreadView, returned: ThreadView) -> bool {
        let time = self.event.load_timestamp;
        let word = self.before.hist().value(time);
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& self.before.hist().is_max_timestamp(time)
        &&& self.after.hist().is_max_timestamp(self.message())
        &&& self.after.hist().value(self.message()) & CLOSED == CLOSED
        &&& update_success(self.before, self.after, self.entered, self.exited, word, word | CLOSED,
            Ordering::AcqRel, self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, invoked, returned),
    {
        ThreadView::contains_trans(self.entered, earlier, invoked);
        ThreadView::contains_trans(returned, later, self.exited);
    }
}

/// The word a refused entry or reopen read from the gate's history.
pub(in crate::pool::banked_lifo) tracked struct GateRefusal {
    pub ghost payment: Option<super::slot_actors::TransferCounts>,
    pub ghost word: u64,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl GateRefusal {
    pub(in crate::pool::banked_lifo) open spec fn during(self, loc: CellId, invoked: ThreadView, returned: ThreadView) -> bool {
        &&& self.event.weak == Some(false)
        &&& self.event.success_order == Ordering::AcqRel
        &&& self.event.failure_order == Some(Ordering::Acquire)
        &&& self.before.loc() == loc
        &&& update_fail(self.before, self.before, self.entered, self.exited, self.word, Ordering::Acquire,
            self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, invoked, returned),
    {
        ThreadView::contains_trans(self.entered, earlier, invoked);
        ThreadView::contains_trans(returned, later, self.exited);
    }
}

/// The head word another thread had already replaced when a compare-and-swap lost.
pub(in crate::pool) tracked struct HeadLoss {
    pub ghost actual: u64,
    pub ghost before: AtomicPointsTo<u64>,
    pub ghost after: AtomicPointsTo<u64>,
    pub ghost event: UpdateData,
    pub ghost entered: ThreadView,
    pub ghost exited: ThreadView,
}

impl HeadLoss {
    /// A failed comparison reports the word it read. Both selector
    /// observations belong to the same unmodified physical history.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn observed(
        self, loc: CellId, first: (nat, u64), last: (nat, u64),
    ) -> bool {
        &&& self.during(loc, self.entered, self.exited)
        &&& last == (self.event.load_timestamp, self.actual)
        &&& first.0 < last.0 && first.1 != last.1
        &&& self.before.hist().contains_timestamp(first.0)
        &&& self.before.hist().value(first.0) == first.1
        &&& self.before.hist().get(last.0) == Some((last.1, self.event.load_message_view))
    }

    pub(in crate::pool::banked_lifo) open spec fn during(self, loc: CellId, invoked: ThreadView, returned: ThreadView) -> bool {
        &&& self.event.weak == Some(false)
        &&& self.event.success_order == Ordering::AcqRel && self.event.failure_order == Some(Ordering::Acquire)
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& update_fail(self.before, self.after, self.entered, self.exited, self.actual, Ordering::Acquire,
            self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, invoked, returned),
    {
        ThreadView::contains_trans(self.entered, earlier, invoked);
        ThreadView::contains_trans(returned, later, self.exited);
    }
}

/// What one attempt to move the frozen head word to the next bank, or to the fallback, did.
pub(in crate::pool::banked_lifo) tracked struct BankSwitch {
    pub tracked reached: Option<MarkObservation>,
    pub ghost won: Option<TaggedMutation>,
    pub ghost lost: Option<HeadLoss>,
    pub ghost closed: Option<Closure>,
    pub ghost refused: Option<GateRefusal>,
    /// The step that reopened the bank this attempt claimed.
    pub ghost reopening: Option<Reopening>,
    /// The refusal of the bank tried before this one, when the attempt came after one.
    pub ghost earlier_refusal: Option<GateRefusal>,
}

/// A release that installs a newly opened bank carries its opening
/// timestamp. Every later selector sample acquires this floor.
impl Reopening {
    pub(in crate::pool::banked_lifo) open spec fn precedes(self, won: TaggedMutation) -> bool {
        let seen = self.after.get_timestamp(won.event.store_message_view);
        seen.is_some() && self.event.load_timestamp < seen.unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn publish_opening(
        self, won: TaggedMutation, entered: ThreadView, opened: ThreadView, returned: ThreadView,
    )
        requires
            self.during(self.after.loc(), entered, opened),
            won.during(won.before.loc(), won.previous.instance_id(), opened, returned),
        ensures self.precedes(won),
    {
        let stored = won.event.store_message_view;
        let step = won.event.intermediate_thread_view;
        ThreadView::contains_strict_contains(won.exited, step);
        ThreadView::contains_trans(won.exited, step, won.entered);
        ThreadView::contains_trans(won.exited, won.entered, opened);
        ThreadView::contains_trans(stored, won.exited, opened);
        ThreadView::contains_trans(stored, opened, self.exited);
        self.after.get_timestamp_monotonic(stored, self.exited);
    }
}

impl CountObservation {
    pub(in crate::pool::banked_lifo) open spec fn includes_opening(
        self, history: AtomicHistory<u64>, opened: Reopening, won: TaggedMutation,
    ) -> bool {
        let published = won.event.load_timestamp + 1;
        &&& opened.after.loc() == self.point.loc() && opened.precedes(won)
        &&& history.contains_timestamp(published)
        &&& history.thread_view(published) == won.event.store_message_view
    }

    pub(in crate::pool::banked_lifo) open spec fn open_suffix(self, first: nat) -> bool {
        forall|time: nat| first <= time && self.point.hist().contains_timestamp(time)
            ==> (#[trigger] self.point.hist().value(time)) & CLOSED == 0
    }

    /// A closed input to the guard loop cannot predate the publication
    /// that chose this gate. The initial, possibly historical head load
    /// has no such floor. All subsequent attempts use a current sample.
    pub(in crate::pool::banked_lifo) proof fn closed_after_activation(
        self, history: AtomicHistory<u64>, floor: ThreadView,
    )
        requires
            self.count() & CLOSED != 0,
            self.point.hist().get(self.at()) == Some((self.count(), self.message())),
            covers_updates(history, floor),
            self.point.get_timestamp(floor).is_some() ==> self.point.get_timestamp(floor).unwrap() <= self.at(),
        ensures
            forall|opened: Reopening, won: TaggedMutation|
                #[trigger] self.includes_opening(history, opened, won) ==> opened.event.load_timestamp < self.at()
                    && !self.open_suffix(opened.event.load_timestamp + 1),
    {
        reveal(covers_updates);
        assert(self.point.hist().contains_timestamp(self.at()));
        assert(self.point.hist().value(self.at()) == self.count());
        assert forall|first: nat| first <= self.at() implies !(#[trigger] self.open_suffix(first)) by {
            if self.open_suffix(first) { assert(self.point.hist().value(self.at()) & CLOSED == 0); }
        }
        assert forall|opened: Reopening, won: TaggedMutation|
            #[trigger] self.includes_opening(history, opened, won) implies opened.event.load_timestamp < self.at() by {
            let message = won.event.store_message_view;
            assert(floor.contains(history.thread_view(won.event.load_timestamp + 1)));
            opened.after.get_timestamp_monotonic(floor, message);
            opened.after.get_timestamp_loc(self.point, floor);
        }
    }
}

impl BankSwitch {
    /// The attempt either replaced the head word `from` or found another word there.
    pub(in crate::pool::banked_lifo) open spec fn replaced(
        self, head: CellId, history: InstanceId, from: u64, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.won.is_some() != self.lost.is_some()
        &&& self.won.is_some() ==> {
            let change = self.won.unwrap();
            &&& change.during(head, history, invoked, returned)
            &&& change.previous.element().1.word == from
        }
        &&& self.lost.is_some() ==> {
            let loss = self.lost.unwrap();
            &&& loss.during(head, invoked, returned)
            &&& loss.actual != from
        }
    }

    /// Every step this attempt took on the gate `gate` happened between `invoked` and `returned`.
    pub(in crate::pool::banked_lifo) open spec fn at_gate(
        self, gate: CellId, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.reopening.is_some() ==> self.reopening.unwrap().during(gate, invoked, returned)
        &&& self.closed.is_some() ==> self.closed.unwrap().during(gate, invoked, returned)
        &&& self.refused.is_some() ==> self.refused.unwrap().during(gate, invoked, returned)
    }

    /// A winning installation carries the reopening. A losing attempt
    /// closes its own generation after reopening.
    pub(in crate::pool::banked_lifo) open spec fn ordered(self) -> bool {
        &&& self.won.is_some() && self.reopening.is_some()
            ==> self.reopening.unwrap().precedes(self.won.unwrap())
        &&& self.closed.is_some() ==> self.reopening.is_some()
            && self.closed.unwrap().entered.contains(self.reopening.unwrap().exited)
            && self.closed.unwrap().generation == self.reopening.unwrap().generation
    }

    /// A head word published for a reopened bank carries the generation that was reopened.
    pub(in crate::pool::banked_lifo) open spec fn published_generation(self) -> bool {
        self.won.is_some() && self.reopening.is_some() ==>
            self.won.unwrap().published.element().1.generation == Some(self.reopening.unwrap().generation)
    }

    /// The head word went to the fallback, or the attempt to move it there lost.
    pub(in crate::pool::banked_lifo) open spec fn fell_back(self) -> bool {
        ||| self.won.is_some() && tag(self.won.unwrap().published.element().1.word) == COHORT
        ||| self.lost.is_some() && self.closed.is_none()
    }

    /// What `change_bank` says about the banks `bank0` and `bank1`: the tag that won, the refusals that
    /// preceded the fallback, and the reopening of the bank it claimed.
    pub(in crate::pool::banked_lifo) open spec fn banked(
        self, bank0: CellId, bank1: CellId, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.won.is_some() ==> {
            let word = self.won.unwrap().published.element().1.word;
            &&& tag(word) == COHORT || tag(word) < 2
            &&& tag(word) < 2 ==> self.at_gate(if tag(word) == 0 { bank0 } else { bank1 }, invoked, returned)
        }
        &&& self.earlier_refusal.is_some() ==> {
            &&& self.earlier_refusal.unwrap().during(bank0, invoked, returned)
            &&& self.earlier_refusal.unwrap().word != CLOSED
        }
        &&& self.fell_back() ==> {
            &&& self.earlier_refusal.is_some()
            &&& self.refused.is_some()
            &&& self.refused.unwrap().during(bank1, invoked, returned)
            &&& self.refused.unwrap().word != CLOSED
        }
        &&& !self.fell_back() ==> {
            &&& self.reopening.is_some()
            &&& if self.earlier_refusal.is_some() {
                self.at_gate(bank1, invoked, returned)
            } else {
                self.at_gate(bank0, invoked, returned)
            }
        }
    }

    /// The same statement about a longer interval that contains the one it was made about.
    pub(in crate::pool::banked_lifo) proof fn extend_head(
        &self, head: CellId, history: InstanceId, from: u64,
        earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires
            self.replaced(head, history, from, earlier, later),
            earlier.contains(invoked), returned.contains(later),
        ensures self.replaced(head, history, from, invoked, returned),
    {
        if self.won.is_some() {
            self.won.unwrap().extend(head, history, earlier, later, invoked, returned);
        }
        if self.lost.is_some() {
            self.lost.unwrap().extend(head, earlier, later, invoked, returned);
        }
    }

    /// The same statement about a longer interval that contains the one it was made about.
    pub(in crate::pool::banked_lifo) proof fn extend_gate(
        &self, gate: CellId, earlier: ThreadView, later: ThreadView, invoked: ThreadView, returned: ThreadView,
    )
        requires
            self.at_gate(gate, earlier, later),
            earlier.contains(invoked), returned.contains(later),
        ensures self.at_gate(gate, invoked, returned),
    {
        if self.reopening.is_some() {
            self.reopening.unwrap().extend(gate, earlier, later, invoked, returned);
        }
        if self.closed.is_some() {
            self.closed.unwrap().extend(gate, earlier, later, invoked, returned);
        }
        if self.refused.is_some() {
            self.refused.unwrap().extend(gate, earlier, later, invoked, returned);
        }
    }
}

/// One call of `change_bank` (or, when `direct`, of `use_fallback`) on the head word `from`, with the views
/// around it.
pub(in crate::pool) ghost struct SwitchAttempt {
    pub from: u64,
    pub direct: bool,
    pub invoked: ThreadView,
    pub returned: ThreadView,
    pub(in crate::pool::banked_lifo) switch: BankSwitch,
}

impl SwitchAttempt {
    /// The attempt replaced the head word `from` or found another word there, in order, and carries the
    /// facts its function states.
    pub(in crate::pool::banked_lifo) open spec fn settled(
        self, head: CellId, history: InstanceId, bank0: CellId, bank1: CellId,
    ) -> bool {
        &&& self.switch.replaced(head, history, self.from, self.invoked, self.returned)
        &&& self.switch.ordered()
        &&& self.switch.published_generation()
        &&& if self.direct {
            &&& self.switch.reopening.is_none() && self.switch.earlier_refusal.is_none()
            &&& self.switch.closed.is_none() && self.switch.refused.is_none()
            &&& self.switch.won.is_some() ==> tag(self.switch.won.unwrap().published.element().1.word) == COHORT
        } else {
            self.switch.banked(bank0, bank1, self.invoked, self.returned)
        }
    }
}

/// Every attempt in the sequence is settled on the head.
pub(in crate::pool::banked_lifo) open spec fn all_settled(
    attempts: Seq<SwitchAttempt>, head: CellId, history: InstanceId, bank0: CellId, bank1: CellId,
) -> bool {
    forall|i: int| 0 <= i < attempts.len() ==> #[trigger] attempts[i].settled(head, history, bank0, bank1)
}

/// Every attempt in the sequence began after `entry` and ended by `exit`.
pub(in crate::pool::banked_lifo) open spec fn within_call(
    attempts: Seq<SwitchAttempt>, entry: ThreadView, exit: ThreadView,
) -> bool {
    forall|i: int| 0 <= i < attempts.len() ==> {
        &&& (#[trigger] attempts[i]).invoked.contains(entry)
        &&& exit.contains(attempts[i].returned)
    }
}

pub(in crate::pool::banked_lifo) proof fn push_settled(
    attempts: Seq<SwitchAttempt>, attempt: SwitchAttempt, head: CellId, history: InstanceId,
    bank0: CellId, bank1: CellId, entry: ThreadView, exit: ThreadView,
)
    requires
        all_settled(attempts, head, history, bank0, bank1), attempt.settled(head, history, bank0, bank1),
        within_call(attempts, entry, exit),
        attempt.invoked.contains(entry), exit.contains(attempt.returned),
    ensures
        all_settled(attempts.push(attempt), head, history, bank0, bank1),
        within_call(attempts.push(attempt), entry, exit),
{
    let pushed = attempts.push(attempt);
    assert forall|i: int| 0 <= i < pushed.len() implies #[trigger] pushed[i].settled(head, history, bank0, bank1) by {
        if i < attempts.len() {
            assert(pushed[i] == attempts[i]);
        } else {
            assert(pushed[i] == attempt);
        }
    }
    assert forall|i: int| 0 <= i < pushed.len() implies {
        &&& (#[trigger] pushed[i]).invoked.contains(entry)
        &&& exit.contains(pushed[i].returned)
    } by {
        if i < attempts.len() {
            assert(pushed[i] == attempts[i]);
        } else {
            assert(pushed[i] == attempt);
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn publish_bank(
    tracked model: &gate_model::Instance,
    tracked prior: &Option<Published>,
    tracked opening: Activation,
) -> (tracked result: (Activation, Published))
    requires
        opening.instance_id() == model.id(),
        !opening.value().1,
        prior.is_some() ==> prior.unwrap().instance_id() == model.id(),
    ensures
        result.0.instance_id() == model.id(),
        result.0.value() == (opening.value().0, true, opening.value().2),
        result.1.instance_id() == model.id(),
        result.1.element() == result.0.value().0,
        prior.is_some() ==> prior.unwrap().element() < result.1.element(),
{
    let generation = opening.value().0;
    if let Some(previous) = prior {
        model.after_published(previous.element(), generation, opening.value().2, &opening, previous);
    }
    let tracked (Tracked(active), Tracked(published)) = model.publish(generation, opening.value().2, opening);
    (active, published)
}

} // verus!
