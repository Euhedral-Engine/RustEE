// verus: proven
//! Mutation identities for issued bank stamps.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::AtomicHistory;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
use euhedral_weak_memory::atomic_weak::UpdateData;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::atomic_weak::update_success;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::banks::selectors;
use super::super::encoding::Encoding;
use super::super::gate::HeadIdentity;
use super::super::tagged::{in_range, tag};
use super::super::word::{COHORT, FROZEN, UNINITIALIZED};
use super::chain::{LinkDirectory, OwnedChain, top};
use super::gate_model::ReaderLease;
use super::link_model::LinkPublication;

euhedral_weak_memory::objective_tokens!(stamp_log {
    Instance,
    ledger,
    observations,
    cohort_started,
    readiness
});

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) type Generations = ((Option<nat>, Option<nat>), (Option<nat>, Option<nat>));

pub ghost struct HeadMark {
    pub opening: super::gate_model::Opening,
    pub word: u64,
    pub generation: Option<nat>,
    pub revision: nat,
    pub publication: Option<selectors::Publication>,
    pub retirement: Option<(u32, nat)>,
    pub successor: Option<LinkPublication>,
    pub cohort_view: Option<ThreadView>,
}

impl HeadMark {
    pub(in crate::pool::banked_lifo) open spec fn carries_links(self, view: ThreadView) -> bool {
        &&& super::gate_model::acquired(self.opening, view)
        &&& self.successor.is_some() ==> self.successor.unwrap().seen(view)
        &&& self.cohort_view.is_some() ==> view.contains(self.cohort_view.unwrap())
    }

    pub(in crate::pool::banked_lifo) proof fn preserve_links(self, before: ThreadView, after: ThreadView)
        requires self.carries_links(before), after.contains(before),
        ensures self.carries_links(after),
    {
        super::gate_model::carry_opening(self.opening, before, after);
        if let Some(cohort) = self.cohort_view {
            ThreadView::contains_trans(after, before, cohort);
        }
        if let Some(link) = self.successor {
            link.preserve(before, after);
        }
    }
}

pub ghost struct CohortOrigin {
    pub at: nat,
    pub word: u64,
    pub count: u32,
    pub order: Seq<u32>,
}

type Stamp = (u32, nat, u32);

pub ghost struct TagHistory {
    pub marks: Map<nat, HeadMark>,
    pub issued: Map<Stamp, nat>,
}

pub(in crate::pool::banked_lifo) open spec fn active_key(mark: HeadMark) -> Stamp {
    (tag(mark.word) & 1, mark.generation.unwrap(), tag(mark.word))
}

pub(in crate::pool::banked_lifo) open spec fn bank_generations(
    published: Generations, bank: u32,
) -> (Option<nat>, Option<nat>) {
    if bank == 0 { published.0 } else { published.1 }
}

pub(in crate::pool::banked_lifo) open spec fn recent_generation(published: Generations, bank: u32) -> Option<nat> {
    bank_generations(published, bank).0
}

pub(in crate::pool::banked_lifo) open spec fn bounded_stamp(
    stamp: Stamp, current: HeadMark, published: Generations,
) -> bool {
    let (latest, previous) = bank_generations(published, stamp.0);
    let key = active_key(current);
    &&& stamp.0 < 2
    &&& latest.is_some() && stamp.1 <= latest.unwrap()
    &&& stamp.1 < latest.unwrap() ==> previous.is_some() && stamp.1 <= previous.unwrap()
    &&& current.generation.is_some() && stamp.0 == key.0 && stamp.1 == key.1 ==> stamp.2 <= key.2
}

pub(in crate::pool::banked_lifo) open spec fn bounded(
    issued: Map<Stamp, nat>, current: HeadMark, published: Generations,
) -> bool {
    forall|stamp: Stamp| #[trigger] issued.dom().contains(stamp) ==> bounded_stamp(stamp, current, published)
}

pub(in crate::pool::banked_lifo) open spec fn current_generation(current: HeadMark, published: Generations) -> bool {
    &&& current.generation.is_some() == (tag(current.word) < FROZEN)
    &&& current.generation.is_some() ==> current.generation == recent_generation(published, active_key(current).0)
}

pub(in crate::pool::banked_lifo) open spec fn known_retirement(mark: HeadMark, published: Generations) -> bool {
    if let Some((bank, generation)) = mark.retirement {
        &&& tag(mark.word) == FROZEN
        &&& bank <= 1
        &&& recent_generation(published, bank).is_some()
        &&& generation <= recent_generation(published, bank).unwrap()
    } else {
        true
    }
}

pub(in crate::pool::banked_lifo) open spec fn after_retirement(retired: HeadMark, next: HeadMark) -> bool {
    if let Some((bank, generation)) = retired.retirement {
        (next.generation.is_some() && active_key(next).0 == bank) ==> next.generation.unwrap() > generation
    } else {
        true
    }
}

pub(in crate::pool::banked_lifo) open spec fn valid(
    log: TagHistory, actual: AtomicHistory<u64>, last: nat, published: Generations,
) -> bool {
    &&& actual.is_max_timestamp(last)
    &&& log.marks.dom() == actual.dom()
    &&& current_generation(log.marks[last], published)
    &&& bounded(log.issued, log.marks[last], published)
    &&& forall|at: nat| #[trigger] log.marks.dom().contains(at) ==> {
        let mark = log.marks[at];
        &&& mark.word == actual.value(at)
        &&& mark.revision <= at
        &&& mark.carries_links(actual.thread_view(at))
        &&& known_retirement(mark, published)
        &&& mark.generation.is_some() == (tag(mark.word) < FROZEN)
        &&& mark.cohort_view.is_some() == (tag(mark.word) == COHORT)
        &&& mark.generation.is_some() ==>
            log.issued.dom().contains(active_key(mark))
            && log.issued[active_key(mark)] == mark.revision
    }
    &&& forall|left: nat, right: nat|
        #[trigger] log.marks.dom().contains(left) && #[trigger] log.marks.dom().contains(right)
        && left <= right ==>
            log.marks[left].revision <= log.marks[right].revision
            && (log.marks[left].revision == log.marks[right].revision ==> log.marks[left] == log.marks[right])
            && after_retirement(log.marks[left], log.marks[right])
            && (tag(log.marks[left].word) == COHORT ==> log.marks[left] == log.marks[right])
}

pub(in crate::pool::banked_lifo) open spec fn initial(word: u64, at: nat, successor: Option<LinkPublication>) -> TagHistory {
    let mark = HeadMark { word, opening: None, generation: Some(0), revision: at, publication: None, retirement: None, successor, cohort_view: None };
    TagHistory {
        marks: Map::empty().insert(at, mark),
        issued: Map::empty().insert(active_key(mark), at),
    }
}

pub(in crate::pool::banked_lifo) proof fn initialize(
    actual: AtomicHistory<u64>, at: nat, word: u64, view: ThreadView, successor: Option<LinkPublication>,
)
    requires actual.is_singleton(at, (word, view)), tag(word) == 0,
        successor.is_some() ==> successor.unwrap().seen(view),
    ensures valid(initial(word, at, successor), actual, at, ((Some(0), None), (None, None))),
{
    let log = initial(word, at, successor);
    let mark = log.marks[at];
    assert(tag(word) & 1 == 0) by (bit_vector) requires tag(word) == 0,;
    assert forall|time: nat| #[trigger] actual.contains_timestamp(time) <==> time == at by {}
    assert(log.marks.dom() =~= actual.dom());
    assert(log.issued.dom() =~= Set::empty().insert(active_key(mark)));
}

pub(in crate::pool::banked_lifo) open spec fn append(
    previous: TagHistory, at: nat, mark: HeadMark, publish: bool,
) -> TagHistory {
    TagHistory {
        marks: previous.marks.insert(at, mark),
        issued: if publish && mark.generation.is_some() {
            previous.issued.insert(active_key(mark), mark.revision)
        } else {
            previous.issued
        },
    }
}

pub(in crate::pool::banked_lifo) proof fn new_stamp(
    previous: TagHistory, actual: AtomicHistory<u64>, last: nat,
    old_known: Generations, mark: HeadMark, new_known: Generations,
)
    requires
        valid(previous, actual, last, old_known),
        current_generation(mark, new_known),
        if mark.generation.is_none() {
            new_known == old_known
        } else {
            let old = previous.marks[last];
            let old_key = active_key(old);
            let next = active_key(mark);
            if old.generation.is_some() && old_key.0 == next.0 && old_key.1 == next.1 {
                new_known == old_known && old_key.2 < next.2
            } else {
                &&& recent_generation(old_known, next.0).is_some() ==>
                    recent_generation(old_known, next.0).unwrap() < next.1
                &&& bank_generations(new_known, next.0).1 == recent_generation(old_known, next.0)
                &&& next.0 == 0 ==> new_known.1 == old_known.1
                &&& next.0 == 1 ==> new_known.0 == old_known.0
            }
        },
    ensures
        bounded(previous.issued, mark, new_known),
        mark.generation.is_some() ==> !previous.issued.dom().contains(active_key(mark)),
        forall|time: nat| #[trigger] previous.marks.dom().contains(time) ==>
            known_retirement(previous.marks[time], new_known)
            && after_retirement(previous.marks[time], mark),
{
    let old = previous.marks[last];
    let before = active_key(old);
    let next = active_key(mark);
    if mark.generation.is_some() {
        let encoded = tag(mark.word);
        assert(encoded & 1 < 2) by (bit_vector);
    }
    assert forall|stamp: Stamp| #[trigger] previous.issued.dom().contains(stamp)
        implies bounded_stamp(stamp, mark, new_known)
            && (mark.generation.is_some() ==> stamp != next) by {
        assert(bounded_stamp(stamp, old, old_known));
        if mark.generation.is_some() && stamp.0 == next.0 {
            if old.generation.is_some() && before.0 == next.0 && before.1 == next.1 {
                assert(before.2 < next.2);
            } else {
                assert(stamp.1 < next.1);
            }
        }
    }
    if mark.generation.is_some() && previous.issued.dom().contains(next) {
        assert(next != next);
    }
    assert forall|time: nat| #[trigger] previous.marks.dom().contains(time) implies
        known_retirement(previous.marks[time], new_known)
        && after_retirement(previous.marks[time], mark) by {
        assert(actual.contains_timestamp(time));
        assert(time <= last);
        let prior = previous.marks[time];
        if let Some((bank, generation)) = prior.retirement {
            assert(known_retirement(prior, old_known));
            assert(after_retirement(prior, old));
            if mark.generation.is_some() && bank == next.0 {
                if old.generation.is_some() && before.0 == next.0 && before.1 == next.1 {
                    assert(next.1 == before.1);
                } else {
                    assert(generation <= recent_generation(old_known, bank).unwrap() < next.1);
                }
            }
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn append_valid(
    previous: TagHistory, history: AtomicHistory<u64>, last: nat, old_known: Generations,
    mark: HeadMark, view: ThreadView, new_known: Generations, publish: bool,
)
    requires
        valid(previous, history, last, old_known),
        current_generation(mark, new_known),
        bounded(previous.issued, mark, new_known),
        publish ==> tag(previous.marks[last].word) < COHORT
            && mark.revision == last + 1
            && (mark.generation.is_some() ==> !previous.issued.dom().contains(active_key(mark))),
        known_retirement(mark, new_known),
        mark.carries_links(view),
        mark.cohort_view.is_some() == (tag(mark.word) == COHORT),
        publish ==> forall|time: nat| #[trigger] previous.marks.dom().contains(time)
            ==> known_retirement(previous.marks[time], new_known)
                && after_retirement(previous.marks[time], mark),
        !publish ==> mark == previous.marks[last] && new_known == old_known,
    ensures
        valid(
            append(previous, last + 1, mark, publish),
            history.insert(last + 1, mark.word, view),
            last + 1,
            new_known,
        ),
        previous.marks.submap_of(append(previous, last + 1, mark, publish).marks),
        previous.issued.submap_of(append(previous, last + 1, mark, publish).issued),
{
    let at = last + 1;
    let actual = history.insert(at, mark.word, view);
    let log = append(previous, at, mark, publish);
    assert(!history.contains_timestamp(at));
    assert forall|time: nat| #[trigger] actual.contains_timestamp(time)
        <==> history.contains_timestamp(time) || time == at by {}
    assert(actual.contains_timestamp(at));
    assert forall|time: nat| #[trigger] actual.contains_timestamp(time) implies time <= at by {
        if time != at {
            assert(history.contains_timestamp(time));
        }
    }
    assert(actual.is_max_timestamp(at));
    assert(log.marks.dom() =~= actual.dom());
    assert(previous.marks.submap_of(log.marks));
    assert(previous.issued.submap_of(log.issued));
    assert forall|time: nat| #[trigger] log.marks.dom().contains(time) implies {
        let entry = log.marks[time];
        &&& entry.word == actual.value(time)
        &&& entry.revision <= time
        &&& entry.carries_links(actual.thread_view(time))
        &&& known_retirement(entry, new_known)
        &&& entry.generation.is_some() == (tag(entry.word) < FROZEN)
        &&& entry.cohort_view.is_some() == (tag(entry.word) == COHORT)
        &&& entry.generation.is_some() ==>
            log.issued.dom().contains(active_key(entry))
            && log.issued[active_key(entry)] == entry.revision
    } by {
        if time != at {
            assert(previous.marks.dom().contains(time));
            let entry = previous.marks[time];
            if entry.generation.is_some() {
                assert(previous.issued.dom().contains(active_key(entry)));
            }
        }
    }
    assert forall|stamp: Stamp| #[trigger] log.issued.dom().contains(stamp)
        implies bounded_stamp(stamp, mark, new_known) by {
        if stamp == active_key(mark) && mark.generation.is_some() {
            let encoded = tag(mark.word);
            assert(encoded & 1 < 2) by (bit_vector);
            assert(bounded_stamp(stamp, mark, new_known));
        } else {
            assert(previous.issued.dom().contains(stamp));
        }
    }
    assert forall|left: nat, right: nat|
        #[trigger] log.marks.dom().contains(left) && #[trigger] log.marks.dom().contains(right)
        && left <= right implies log.marks[left].revision <= log.marks[right].revision
            && (log.marks[left].revision == log.marks[right].revision ==> log.marks[left] == log.marks[right])
            && after_retirement(log.marks[left], log.marks[right])
            && (tag(log.marks[left].word) == COHORT ==> log.marks[left] == log.marks[right]) by {
        if right == at && left != at {
            assert(previous.marks.dom().contains(left));
            assert(history.contains_timestamp(left));
            assert(left <= last);
            if publish {
                assert(tag(previous.marks[left].word) != COHORT) by {
                    if tag(previous.marks[left].word) == COHORT {
                        assert(previous.marks[left] == previous.marks[last]);
                    }
                }
                assert(previous.marks[left].revision <= left < mark.revision);
                assert(after_retirement(previous.marks[left], mark));
            } else {
                assert(after_retirement(previous.marks[left], previous.marks[last]));
                if tag(previous.marks[left].word) == COHORT {
                    assert(previous.marks[left] == previous.marks[last]);
                }
            }
        } else if left == at && right != at {
            assert(previous.marks.dom().contains(right));
            assert(history.contains_timestamp(right));
            assert(right <= last);
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn reuse_same_stamp(
    log: TagHistory, actual: AtomicHistory<u64>, last: nat, known: Generations,
    earlier: nat, later: nat,
)
    requires
        valid(log, actual, last, known),
        log.marks.dom().contains(earlier),
        log.marks.dom().contains(later),
        log.marks[earlier].generation.is_some(),
        log.marks[later].generation == log.marks[earlier].generation,
        tag(log.marks[earlier].word) == tag(log.marks[later].word),
    ensures
        log.marks[earlier] == log.marks[later],
{
    let left = log.marks[earlier];
    let right = log.marks[later];
    assert(active_key(left) == active_key(right));
}

} // verus!

tokenized_state_machine! {
    stamp_log {
        fields {
            #[sharding(variable)]
            pub ledger: TagHistory,
            #[sharding(persistent_set)]
            pub observations: Set<(nat, HeadMark)>,
            #[sharding(variable)]
            pub cohort_started: Option<CohortOrigin>,
            #[sharding(persistent_set)]
            pub readiness: Set<CohortOrigin>,
        }

        #[invariant]
        pub fn observations_are_present(&self) -> bool {
            forall|entry: (nat, HeadMark)| #[trigger] self.observations.contains(entry)
                ==> self.ledger.marks.dom().contains(entry.0) && self.ledger.marks[entry.0] == entry.1
        }

        #[invariant]
        pub fn observed_initialization_is_sticky(&self) -> bool {
            forall|origin: CohortOrigin| #[trigger] self.readiness.contains(origin)
                ==> self.cohort_started == Some(origin)
        }

        init! {
            new(ledger: TagHistory) {
                init ledger = ledger;
                init observations = Set::empty();
                init cohort_started = None;
                init readiness = Set::empty();
            }
        }

        transition! {
            append(next: TagHistory) {
                require(pre.ledger.marks.submap_of(next.marks));
                require(pre.ledger.issued.submap_of(next.issued));
                update ledger = next;
            }
        }

        transition! {
            observe(at: nat, mark: HeadMark) {
                require(pre.ledger.marks.dom().contains(at) && pre.ledger.marks[at] == mark);
                add observations (union)= set { (at, mark) };
            }
        }

        property! {
            observed(at: nat, mark: HeadMark) {
                have observations >= set { (at, mark) };
                assert(pre.ledger.marks.dom().contains(at) && pre.ledger.marks[at] == mark);
            }
        }

        transition! {
            start_cohort(origin: CohortOrigin) {
                require(pre.cohort_started.is_none());
                update cohort_started = Some(origin);
                add readiness (union)= set { origin };
            }
        }

        transition! {
            observe_cohort(origin: CohortOrigin) {
                require(pre.cohort_started == Some(origin));
                add readiness (union)= set { origin };
            }
        }

        property! {
            cohort_is_ready(origin: CohortOrigin) {
                have readiness >= set { origin };
                assert(pre.cohort_started == Some(origin));
            }
        }

        #[inductive(start_cohort)]
        fn start_cohort_inductive(pre: Self, post: Self, origin: CohortOrigin) {
            assert(pre.readiness.is_empty()) by {
                if !pre.readiness.is_empty() {
                    let any = pre.readiness.choose();
                    assert(pre.readiness.contains(any));
                }
            };
        }

        #[inductive(observe_cohort)]
        fn observe_cohort_inductive(pre: Self, post: Self, origin: CohortOrigin) {}

        #[inductive(new)]
        fn new_inductive(post: Self, ledger: TagHistory) {}

        #[inductive(append)]
        fn append_inductive(pre: Self, post: Self, next: TagHistory) {}

        #[inductive(observe)]
        fn observe_inductive(pre: Self, post: Self, at: nat, mark: HeadMark) {}
    }
}

verus! {

pub(in crate::pool::banked_lifo) tracked struct HeadInit {
    pub tracked point: AtomicPointsTo<u64>,
    pub tracked cohort_point: AtomicPointsTo<u64>,
    pub tracked cohort_started: stamp_log::cohort_started,
    pub ghost cohort_first: nat,
    pub tracked log: stamp_log::Instance,
    pub tracked ledger: stamp_log::ledger,
    pub tracked chain: OwnedChain,
    pub ghost directory: LinkDirectory,
    pub ghost time: nat,
    pub ghost word: u64,
}

impl HeadInit {
    pub(in crate::pool::banked_lifo) open spec fn matches(self, atomic: (PAtomicWeakU64, PAtomicWeakU64), capacity: u32) -> bool {
        &&& self.point.loc() == atomic.0.loc()
        &&& self.cohort_started.instance_id() == self.log.id()
        &&& self.cohort_started.value().is_none()
        &&& self.cohort_point.loc() == atomic.1.loc()
        &&& self.cohort_point.hist().is_max_timestamp(self.cohort_first)
        &&& forall|at: nat| #[trigger] self.cohort_point.hist().contains_timestamp(at) <==> at == self.cohort_first
        &&& self.cohort_point.hist().value(self.cohort_first) == UNINITIALIZED
        &&& self.ledger.instance_id() == self.log.id()
        &&& self.point.hist().dom() == set![self.time]
        &&& self.point.hist().value(self.time) == self.word
        &&& in_range(self.word, capacity)
        &&& tag(self.word) == 0
        &&& self.chain.valid(self.directory, self.point.hist().thread_view(self.time))
        &&& top(self.chain.order) == self.word as u32
        &&& self.chain.top_publication() == self.ledger.value().marks[self.time].successor
        &&& self.ledger.value().marks[self.time].publication.is_none()
        &&& self.ledger.value().marks[self.time].opening.is_none()
        &&& valid(self.ledger.value(), self.point.hist(), self.time, ((Some(0), None), (None, None)))
    }

    pub(in crate::pool::banked_lifo) open spec fn identity(self) -> InstanceId {
        self.log.id()
    }
}

pub(in crate::pool::banked_lifo) type CohortReady = stamp_log::readiness;

pub(in crate::pool::banked_lifo) type MarkObservation = stamp_log::observations;

pub(in crate::pool) ghost struct CohortAvailability {
    pub word: u64,
    pub available: u32,
    pub record: usize,
    pub entered: ThreadView,
    pub before: AtomicPointsTo<u64>,
    pub after: AtomicPointsTo<u64>,
    pub event: UpdateData,
}

/// The physical observations supporting one completed emptiness check.
pub ghost struct AvailabilityObservation {
    pub(in crate::pool) tagged: u64,
    pub(in crate::pool) selector: LatestSample,
    pub(in crate::pool) selector_exit: ThreadView,
    pub(in crate::pool) cohort: Option<CohortAvailability>,
}

impl AvailabilityObservation {
    pub closed spec fn selector_history(self) -> InstanceId {
        self.selector.stamp.instance_id()
    }

    pub closed spec fn selector_step(self) -> (u64, AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData) {
        (self.tagged, self.selector.before, self.selector.after, self.selector.update)
    }

    pub closed spec fn cohort_step(self) ->
        Option<(u32, u64, ThreadView, AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
    {
        match self.cohort {
            None => None,
            Some(read) => Some((read.available, read.word, read.entered, read.before, read.after, read.event)),
        }
    }

    pub closed spec fn selector_exit(self) -> ThreadView {
        self.selector_exit
    }

    pub closed spec fn cohort_decodes(self, capacity: u32) -> bool {
        if let Some(read) = self.cohort {
            let encoding = Encoding { capacity };
            encoding.valid(read.available, read.record) && encoding.word(read.available, read.record) == read.word
        } else {
            true
        }
    }

    pub open spec fn during(
        self, selector: (CellId, InstanceId), cohort_loc: CellId,
        empty: bool, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.selector_history() == selector.1
        &&& {
            let (word, before, after, event) = self.selector_step();
            &&& before.loc() == selector.0 && after.loc() == selector.0
            &&& event.success_order == Ordering::Acquire && event.failure_order.is_none() && event.weak.is_none()
            &&& before.hist().is_max_timestamp(event.load_timestamp)
            &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
            &&& before.hist().value(event.load_timestamp) == word
            &&& after.hist().value(event.load_timestamp + 1) == word
            &&& (before.get_timestamp(invoked).is_none()
                || before.get_timestamp(invoked).unwrap() < event.load_timestamp + 1)
            &&& after.get_timestamp(returned).is_some()
            &&& after.get_timestamp(returned).unwrap() >= event.load_timestamp + 1
            &&& update_success(before, after, invoked, self.selector_exit(), word, word, Ordering::Acquire, event)
            &&& self.cohort_step().is_some() == ((word >> 32) as u32 == u32::MAX)
            &&& self.cohort_step().is_none() ==> returned == self.selector_exit() && empty == (word as u32 == u32::MAX)
        }
        &&& self.cohort_step().is_some() ==> {
            let (available, word, entered, before, after, event) = self.cohort_step().unwrap();
            &&& entered.contains(invoked) && entered.contains(self.selector_exit())
            &&& before.loc() == cohort_loc && after.loc() == cohort_loc
            &&& before.hist().is_max_timestamp(event.load_timestamp)
            &&& after.hist().is_max_timestamp(event.load_timestamp + 1)
            &&& event.success_order == Ordering::Acquire && event.failure_order.is_none() && event.weak.is_none()
            &&& update_success(before, after, entered, returned, word, word, Ordering::Acquire, event)
            &&& empty == (available == 0)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn expose(self, capacity: u32)
        ensures
            self.selector_exit() == self.selector_exit,
            self.cohort_decodes(capacity) == if let Some(read) = self.cohort {
                let encoding = Encoding { capacity };
                encoding.valid(read.available, read.record) && encoding.word(read.available, read.record) == read.word
            } else { true },
            self.selector_history() == self.selector.stamp.instance_id(),
            self.selector_step() == (self.tagged, self.selector.before, self.selector.after, self.selector.update),
            self.cohort_step() == if self.cohort.is_some() {
                let read = self.cohort.unwrap();
                Some((read.available, read.word, read.entered, read.before, read.after, read.event))
            } else { None },
    {
    }
}

/// Every selector write is a read-modify-write, including a current
/// sample storing the same word. A current acquire therefore sees the
/// publication that activated the selected bank.
#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn covers_updates(
    history: AtomicHistory<u64>, view: ThreadView,
) -> bool {
    forall|i: nat| #[trigger] history.contains_timestamp(i) ==> view.contains(history.thread_view(i))
}

pub(in crate::pool::banked_lifo) proof fn first_update(history: AtomicHistory<u64>, at: nat)
    requires crate::pool::trusted::history::contiguous(history, at, at),
    ensures covers_updates(history, history.thread_view(at)),
{
    reveal(covers_updates);
    ThreadView::contains_refl(history.thread_view(at));
}

pub(in crate::pool::banked_lifo) proof fn preserve_updates(
    before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>, step: UpdateData, word: u64,
)
    requires
        covers_updates(before.hist(), before.hist().thread_view(step.load_timestamp)),
        before.hist().thread_view(step.load_timestamp) == step.load_message_view,
        step.store_message_view.contains_strict(step.load_message_view),
        euhedral_weak_memory::atomic_weak::store_insert_history(
            before, after, word, step.load_timestamp + 1, step.store_message_view),
    ensures
        covers_updates(after.hist(), after.hist().thread_view(step.load_timestamp + 1)),
        covers_updates(before.hist(), step.store_message_view),
{
    reveal(covers_updates);
    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
    ThreadView::contains_refl(step.store_message_view);
    let stored = step.load_timestamp + 1;
    assert(after.hist().thread_view(stored) == step.store_message_view);
    assert forall|i: nat| #[trigger] before.hist().contains_timestamp(i)
        implies step.store_message_view.contains(before.hist().thread_view(i)) by {
        ThreadView::contains_trans(step.store_message_view, step.load_message_view, before.hist().thread_view(i));
    }
    assert forall|i: nat| #[trigger] after.hist().contains_timestamp(i)
        implies step.store_message_view.contains(after.hist().thread_view(i)) by {
        if i != stored {
            assert(before.hist().contains_timestamp(i));
            assert(after.hist().thread_view(i) == before.hist().thread_view(i));
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn acquire_updates(
    history: AtomicHistory<u64>, message: ThreadView, returned: ThreadView,
)
    requires covers_updates(history, message), returned.contains(message),
    ensures covers_updates(history, returned),
{
    reveal(covers_updates);
    assert forall|i: nat| #[trigger] history.contains_timestamp(i)
        implies returned.contains(history.thread_view(i)) by {
        ThreadView::contains_trans(returned, message, history.thread_view(i));
    }
}

pub tracked struct LatestSample {
    pub(in crate::pool::banked_lifo) tracked stamp: MarkObservation,
    pub(in crate::pool::banked_lifo) ghost before: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) ghost after: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) ghost update: UpdateData,
}

impl LatestSample {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, loc: CellId, history: InstanceId, word: u64, prior: ThreadView, current: ThreadView,
    ) -> bool {
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& self.before.hist().is_max_timestamp(self.update.load_timestamp)
        &&& self.after.hist().is_max_timestamp(self.update.load_timestamp + 1)
        &&& self.update.success_order == Ordering::Acquire
        &&& self.update.failure_order.is_none() && self.update.weak.is_none()
        &&& self.stamp.instance_id() == history
        &&& self.stamp.element().0 == self.update.load_timestamp + 1
        &&& self.stamp.element().1.word == word
        &&& update_success(self.before, self.after, prior, current, word, word,
            Ordering::Acquire, self.update)
    }

    pub(in crate::pool::banked_lifo) open spec fn during(
        self, loc: CellId, history: InstanceId, word: u64, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& self.update.success_order == Ordering::Acquire
        &&& self.update.failure_order.is_none() && self.update.weak.is_none()
        &&& self.stamp.instance_id() == history
        &&& self.stamp.element().0 == self.update.load_timestamp + 1
        &&& self.stamp.element().1.word == word
        &&& self.before.hist().is_max_timestamp(self.update.load_timestamp)
        &&& self.before.hist().value(self.update.load_timestamp) == word
        &&& self.after.hist().is_max_timestamp(self.stamp.element().0)
        &&& self.after.hist().value(self.stamp.element().0) == word
        &&& (self.before.get_timestamp(invoked).is_none()
            || self.before.get_timestamp(invoked).unwrap() < self.stamp.element().0)
        &&& self.after.get_timestamp(returned).is_some()
        &&& self.after.get_timestamp(returned).unwrap() >= self.stamp.element().0
    }

    pub(in crate::pool::banked_lifo) proof fn bound_to_invocation(
        &self, loc: CellId, history: InstanceId, word: u64, invoked: ThreadView,
        before: ThreadView, after: ThreadView, returned: ThreadView,
    )
        requires self.witnessed(loc, history, word, before, after),
            before.contains(invoked), returned.contains(after),
        ensures self.during(loc, history, word, invoked, returned),
    {
        self.before.get_timestamp_monotonic(before, invoked);
        self.after.get_timestamp_monotonic(returned, after);
    }
}

/// A successful update carries the two recorded head marks and the physical CAS.
pub tracked struct TaggedMutation {
    pub(in crate::pool::banked_lifo) tracked previous: MarkObservation,
    pub(in crate::pool::banked_lifo) tracked published: MarkObservation,
    pub(in crate::pool::banked_lifo) ghost before: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) ghost after: AtomicPointsTo<u64>,
    pub(in crate::pool::banked_lifo) ghost event: UpdateData,
    pub(in crate::pool::banked_lifo) ghost entered: ThreadView,
    pub(in crate::pool::banked_lifo) ghost exited: ThreadView,
}

impl TaggedMutation {
    pub(in crate::pool::banked_lifo) open spec fn during(
        self, loc: CellId, history: InstanceId, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let old = self.previous.element();
        let new = self.published.element();
        &&& self.previous.instance_id() == history
        &&& self.published.instance_id() == history
        &&& self.before.loc() == loc
        &&& self.after.loc() == loc
        &&& old.0 == self.event.load_timestamp
        &&& new.0 == old.0 + 1
        &&& old.1.revision <= old.0
        &&& new.1.revision == new.0
        &&& selectors::authentic(new.1, loc)
        &&& new.1.publication.is_some()
        &&& new.1.publication.unwrap() == (new.1.publication.unwrap().0, self.before, self.after,
            self.event, self.entered, self.exited)
        &&& self.before.hist().is_max_timestamp(old.0)
        &&& self.after.hist().is_max_timestamp(new.0)
        &&& update_success(self.before, self.after, self.entered, self.exited, old.1.word, new.1.word,
            Ordering::AcqRel, self.event)
        &&& self.entered.contains(invoked)
        &&& returned.contains(self.exited)
        &&& (self.before.get_timestamp(invoked).is_none() || self.before.get_timestamp(invoked).unwrap() < new.0)
        &&& self.after.get_timestamp(returned).is_some()
        &&& self.after.get_timestamp(returned).unwrap() >= new.0
        &&& returned.contains(self.event.store_message_view)
    }

    pub(in crate::pool::banked_lifo) proof fn extend(
        &self, loc: CellId, history: InstanceId, earlier: ThreadView, later: ThreadView,
        invoked: ThreadView, returned: ThreadView,
    )
        requires self.during(loc, history, earlier, later), earlier.contains(invoked), returned.contains(later),
        ensures self.during(loc, history, invoked, returned),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        self.before.get_timestamp_monotonic(earlier, invoked);
        self.after.get_timestamp_monotonic(returned, later);
    }
}

pub(in crate::pool::banked_lifo) tracked struct ReadGuard<'a> {
    pub tracked lease: &'a ReaderLease,
    pub tracked retired: &'a Option<FrozenObservation>,
    pub ghost bank: u32,
}

pub(in crate::pool::banked_lifo) tracked struct DependentRead<'a> {
    pub tracked lease: &'a ReaderLease,
    pub tracked observation: MarkObservation,
}

pub(in crate::pool::banked_lifo) tracked struct FrozenObservation {
    pub tracked stamp: MarkObservation,
    pub ghost point: AtomicPointsTo<u64>,
}

impl FrozenObservation {
    pub(in crate::pool::banked_lifo) open spec fn time(self) -> nat {
        self.stamp.element().0
    }

    pub(in crate::pool::banked_lifo) open spec fn mark(self) -> HeadMark {
        self.stamp.element().1
    }

    pub(in crate::pool::banked_lifo) open spec fn matches_head(self, identity: HeadIdentity) -> bool {
        &&& self.point.loc() == identity.0
        &&& self.stamp.instance_id() == identity.1
        &&& self.mark().retirement.is_some()
        &&& self.mark().retirement.unwrap().0 == identity.2
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        self.point.get_timestamp(view).is_some()
            && self.time() <= self.point.get_timestamp(view).unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn older_view(&self, old: ThreadView, new: ThreadView)
        requires self.seen(old), new.contains(old),
        ensures self.seen(new),
    {
        self.point.get_timestamp_monotonic(new, old);
    }
}

} // verus!
