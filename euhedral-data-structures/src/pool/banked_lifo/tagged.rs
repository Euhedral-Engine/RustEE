// verus: proven
//! Observations and mutations of a tagged head word.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

#[cfg(verus_keep_ghost)]
use super::trusted::chain::{ChainEdit, ChainEditResult, OwnedChain, publication_in, top};
#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::publish_bank;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{
    self, DependentRead, FrozenObservation, Generations, HeadInit, HeadMark, LatestSample,
    MarkObservation, ReadGuard, TagHistory,
};
use super::trusted::{Activation, ChainStorage, GateModel, LinkDirectory, Published, StampLog};
use super::word::cursor;
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, END, FROZEN};

verus! {

type BankIds = (InstanceId, InstanceId);
type Key = (CellId, nat, u32, BankIds, InstanceId, LinkDirectory, InstanceId);
type BankModels = (GateModel::Instance, GateModel::Instance);
type BankHistory = (Option<Published>, Option<Published>);
type Recent = (BankHistory, BankHistory);
type Design = (Option<Activation>, Recent);
type Contents = (AtomicPointsTo<u64>, ((Design, StampLog::ledger), ChainStorage::state));
type Inv = ObjectiveInvariant<Key, Contents, TagPred>;

pub(super) struct TaggedHead {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "points-to ownership is used only in proofs")]
    invariant: Tracked<Inv>,
    #[allow(dead_code, reason = "bank state machines are used only in proofs")]
    models: Tracked<BankModels>,
    #[allow(dead_code, reason = "physical head stamps are recorded only in proofs")]
    stamp_log: Tracked<StampLog::Instance>,
    #[allow(dead_code, reason = "only proofs move the stored link permissions")]
    chain_storage: Tracked<ChainStorage::Instance>,
}

spec fn published_generation(published: Option<Published>) -> Option<nat> {
    if published.is_some() { Some(published.unwrap().element()) } else { None }
}

spec fn generations(recent: Recent) -> Generations {
    (
        (published_generation(recent.0.0), published_generation(recent.0.1)),
        (published_generation(recent.1.0), published_generation(recent.1.1)),
    )
}

spec fn known_bank(history: BankHistory, id: InstanceId) -> bool {
    &&& history.0.is_some() ==> history.0.unwrap().instance_id() == id
    &&& history.1.is_some() ==> history.0.is_some() && history.1.unwrap().instance_id() == id
        && history.1.unwrap().element() < history.0.unwrap().element()
}

spec fn linked_publications(directory: LinkDirectory, log: TagHistory) -> bool {
    forall|time: nat| #[trigger] log.marks.dom().contains(time) ==>
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor)
}

proof fn register_top(
    directory: LinkDirectory, previous: TagHistory, at: nat, mark: HeadMark, publish: bool,
)
    requires
        linked_publications(directory, previous),
        publication_in(directory, mark.word as u32, mark.successor),
    ensures linked_publications(directory, tags::append(previous, at, mark, publish)),
{
    let log = tags::append(previous, at, mark, publish);
    assert forall|time: nat| #[trigger] log.marks.dom().contains(time) implies
        publication_in(directory, log.marks[time].word as u32, log.marks[time].successor) by {
        if time != at {
            assert(previous.marks.dom().contains(time));
        }
    }
}

struct TagPred;

impl InvariantPredicate<Key, Contents> for TagPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let (pt, (((permit, recent), ledger), stored)) = contents;
        let chain = stored.value().unwrap();
        let history = pt.hist();
        let last = last_of(pt, key.1);
        &&& pt.loc() == key.0
        &&& contiguous(history, key.1, last)
        &&& ledger.instance_id() == key.4
        &&& stored.instance_id() == key.6
        &&& stored.value().is_some()
        &&& tags::valid(ledger.value(), history, last, generations(recent))
        &&& linked_publications(key.5, ledger.value())
        &&& chain.valid(key.5, history.thread_view(last))
        &&& top(chain.order) == history.value(last) as u32
        &&& chain.top_publication() == ledger.value().marks[last].successor
        &&& tag(history.value(last)) == COHORT ==> {
            let frozen_view = ledger.value().marks[last].cohort_view;
            frozen_view.is_some() && chain.valid(key.5, frozen_view.unwrap())
        }
        &&& known_bank(recent.0, key.3.0)
        &&& known_bank(recent.1, key.3.1)
        &&& tag(history.value(last)) < FROZEN ==> {
            let current = history.value(last);
            let published = if tag(current) & 1 == 0 { recent.0.0 } else { recent.1.0 };
            &&& permit.is_some()
            &&& permit.unwrap().instance_id() == bank_of(key.3, current)
            &&& published.is_some()
            &&& permit.unwrap().value() == (published.unwrap().element(), true)
            &&& ledger.value().marks[last].generation == Some(permit.unwrap().value().0)
        }
        &&& tag(history.value(last)) == FROZEN ==> permit.is_none()
        &&& forall|at: nat| #[trigger] history.contains_timestamp(at) ==>
            in_range(history.value(at), key.2)
    }
}

pub(super) open spec fn tag(word: u64) -> u32 {
    (word >> 32) as u32
}

pub(super) open spec fn bank_of(ids: BankIds, word: u64) -> InstanceId {
    if tag(word) & 1 == 0 { ids.0 } else { ids.1 }
}

pub(super) open spec fn same_bank(word: u64, updated: u64) -> bool {
    tag(word) & 1 == tag(updated) & 1
}

pub(super) open spec fn valid_step(ids: BankIds, old: u64, new: u64, input: Option<Activation>) -> bool {
    if tag(old) == FROZEN {
        &&& old as u32 == new as u32
        &&& if tag(new) == COHORT {
            input.is_none()
        } else {
            tag(new) < 2 && input.is_some()
                && input.unwrap().instance_id() == bank_of(ids, new)
                && !input.unwrap().value().1
        }
    } else {
        &&& tag(old) < FROZEN
        &&& input.is_none()
        &&& if tag(new) == COHORT {
            old as u32 == new as u32
        } else if tag(new) == FROZEN {
            tag(old) >= FROZEN - 2
        } else {
            tag(old) < FROZEN - 2
                && tag(new) == (tag(old) + 2) as u32
                && same_bank(old, new)
        }
    }
}

pub(super) open spec fn in_range(word: u64, capacity: u32) -> bool {
    (word as u32) < capacity || word as u32 == END
}

impl TaggedHead {
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().3 == (self.models@.0.id(), self.models@.1.id())
        &&& self.invariant@.constant().4 == self.stamp_log@.id()
        &&& self.invariant@.constant().6 == self.chain_storage@.id()
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().2
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn banks(&self) -> BankIds {
        self.invariant@.constant().3
    }

    pub(super) closed spec fn history_id(&self) -> InstanceId {
        self.stamp_log@.id()
    }

    pub(super) closed spec fn directory(&self) -> LinkDirectory {
        self.invariant@.constant().5
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) open spec fn observes(&self, word: u64, stamp: MarkObservation, view: ThreadView) -> bool {
        &&& stamp.instance_id() == self.history_id()
        &&& stamp.element().1.word == word
        &&& stamp.element().1.carries_links(view)
        &&& stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT)
        &&& publication_in(self.directory(), word as u32, stamp.element().1.successor)
    }

    pub(super) open spec fn valid_dependency(&self, expected: u64, dependency: DependentRead<'_>) -> bool {
        &&& tag(expected) < FROZEN
        &&& dependency.lease.instance_id() == bank_of(self.banks(), expected)
        &&& dependency.observation.instance_id() == self.history_id()
        &&& dependency.observation.element().1.word == expected
        &&& dependency.observation.element().1.generation == Some(dependency.lease.element().0)
    }

    pub(super) open spec fn valid_guard(&self, guard: ReadGuard<'_>, before: ThreadView) -> bool {
        let retirement = *guard.retired;
        &&& guard.bank < 2
        &&& guard.lease.instance_id() == if guard.bank == 0 { self.banks().0 } else { self.banks().1 }
        &&& retirement.is_some() == guard.lease.element().1.is_some()
        &&& retirement.is_some() ==> {
            let seal = retirement.unwrap();
            &&& seal.matches_head((self.loc(), self.history_id(), guard.bank))
            &&& Some(seal.mark().retirement.unwrap().1) == guard.lease.element().1
            &&& seal.seen(before)
        }
    }

    proof fn guarded_generation(
        tracked &self,
        tracked guard: &ReadGuard<'_>,
        tracked recent: &Recent,
        tracked ledger: &StampLog::ledger,
        point: AtomicPointsTo<u64>,
        before: ThreadView,
        after: ThreadView,
        at: nat,
        last: nat,
    )
        requires
            self.wf(),
            self.valid_guard(*guard, before),
            point.loc() == self.loc(),
            tags::valid(ledger.value(), point.hist(), last, generations(*recent)),
            ledger.instance_id() == self.history_id(),
            known_bank(recent.0, self.banks().0),
            known_bank(recent.1, self.banks().1),
            point.hist().contains_timestamp(at),
            load_timestamp_in_view(point, before, after, at),
            ledger.value().marks[at].generation.is_some(),
            tags::active_key(ledger.value().marks[at]).0 == guard.bank,
        ensures
            ledger.value().marks[at].generation == Some(guard.lease.element().0),
    {
        let bank = guard.bank;
        let mark = ledger.value().marks[at];
        let key = tags::active_key(mark);
        let held = guard.lease.element();
        let tracked model = if bank == 0 { &self.models.borrow().0 } else { &self.models.borrow().1 };
        let tracked publications = if bank == 0 { &recent.0 } else { &recent.1 };
        let tracked latest = publications.0.tracked_borrow();
        let known = generations(*recent);
        assert(ledger.value().marks.dom().contains(at));
        assert(ledger.value().issued.dom().contains(key));
        assert(tags::bounded_stamp(key, ledger.value().marks[last], known));
        model.reader_publication(held, latest.element(), guard.lease, latest);
        if key.1 < held.0 {
            if latest.element() == held.0 {
                let tracked previous = publications.1.tracked_borrow();
                assert(key.1 <= previous.element() < held.0);
                model.reader_publication(held, previous.element(), guard.lease, previous);
            }
            assert(held.1.is_some() && key.1 <= held.1.unwrap());
            let tracked sealed = guard.retired.tracked_borrow();
            point.get_timestamp_loc(sealed.point, before);
            assert(sealed.time() <= at);
            self.stamp_log.borrow().observed(sealed.time(), sealed.mark(), ledger, &sealed.stamp);
            assert(tags::after_retirement(sealed.mark(), mark));
        }
    }

    proof fn matches_dependent_read(
        tracked &self,
        tracked dependency: &DependentRead<'_>,
        tracked permit: &Activation,
        tracked ledger: &StampLog::ledger,
        before: AtomicPointsTo<u64>,
        last: nat,
        known: Generations,
    )
        requires
            self.wf(),
            self.valid_dependency(before.hist().value(last), *dependency),
            permit.instance_id() == bank_of(self.banks(), before.hist().value(last)),
            permit.value().1,
            ledger.instance_id() == self.history_id(),
            tags::valid(ledger.value(), before.hist(), last, known),
            ledger.value().marks[last].generation == Some(permit.value().0),
        ensures
            ledger.value().marks[last] == dependency.observation.element().1,
    {
        let (time, read) = dependency.observation.element();
        let current = ledger.value().marks[last];
        self.stamp_log.borrow().observed(time, read, ledger, &dependency.observation);
        let bank = tag(current.word) & 1;
        let tracked model = if bank == 0 { &self.models.borrow().0 } else { &self.models.borrow().1 };
        model.reader_incarnation(dependency.lease.element(), permit.value().0, dependency.lease, permit);
        tags::reuse_same_stamp(ledger.value(), before.hist(), last, known, time, last);
    }

}

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl TaggedHead {
    #[verus_spec(atomic =>
        with Ghost(capacity): Ghost<u32>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(chain): Tracked<OwnedChain>, Tracked(initial): Tracked<ViewSeen> -> init: Tracked<HeadInit>
        requires
            slot < capacity || slot == END,
            chain.valid(directory, initial@),
            top(chain.order) == slot,
        ensures init@.matches(atomic, capacity), init@.directory == directory,
    )]
    pub(super) fn start(slot: u32) -> PAtomicWeakU64 {
        proof_decl! { let tracked init; }
        let atomic = verus_exec_expr! {{
            let word = cursor(slot, 0);
            let (atomic, Tracked(pt), Tracked(view), Ghost(time)) =
                PAtomicWeakU64::new_incl(word, Tracked(initial));
            let ghost successor = chain.top_publication();
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> at == time by {}
                assert(pt.hist().dom() =~= set![time]);
                assert(pt.hist().get(time) == Some((word, view@)));
                chain.preserve_view(directory, initial@, view@);
                chain.publish_top(directory, view@);
                tags::initialize(pt.hist(), time, word, view@, successor);
            }
            let tracked (Tracked(log), Tracked(ledger), _) =
                StampLog::Instance::new(tags::initial(word, time, successor));
            proof { init = HeadInit { point: pt, log, ledger, chain, directory, time, word }; }
            atomic
        }};
        proof_with! { |= Tracked(init) }
        atomic
    }

    #[verus_spec(head =>
        with Ghost(ns): Ghost<int>, Ghost(capacity): Ghost<u32>, Tracked(init): Tracked<HeadInit>,
            Tracked(models): Tracked<BankModels>, Tracked(activation): Tracked<Activation>
        requires
            init.matches(atomic, capacity),
            activation.instance_id() == models.0.id(),
            activation.value() == (0nat, false),
        ensures
            head.wf(),
            head.capacity() == capacity,
            head.namespace() == ns,
            head.banks() == (models.0.id(), models.1.id()),
            head.history_id() == init.identity(),
            head.loc() == atomic.loc(),
            head.directory() == init.directory,
    )]
    pub(super) fn finish(atomic: PAtomicWeakU64) -> Self {
        verus_exec_expr! {{
            let tracked HeadInit { point: pt, log: stamp_log, ledger, chain, directory, time, word } = init;
            let ghost banks = (models.0.id(), models.1.id());
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> time <= at <= time by {}
                last_is_unique(pt, time, time);
                chain.publish_top(directory, pt.hist().thread_view(time));
                assert forall|at: nat| #[trigger] ledger.value().marks.dom().contains(at) implies
                    publication_in(directory, ledger.value().marks[at].word as u32, ledger.value().marks[at].successor) by {
                    assert(pt.hist().contains_timestamp(at));
                    assert(at == time);
                }
                let initial_tag = tag(word);
                assert(initial_tag & 1 == 0) by (bit_vector) requires initial_tag == 0,;
                assert(bank_of(banks, word) == banks.0);
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    implies in_range(pt.hist().value(at), capacity) by {
                    assert(at == time);
                }
            }
            let tracked (Tracked(active), Tracked(published)) = models.0.publish(0, activation);
            let tracked (Tracked(chain_storage), Tracked(stored)) = ChainStorage::Instance::initialize(chain, chain.owners);
            let tracked invariant = Inv::new(
                (atomic.loc(), time, capacity, banks, stamp_log.id(), directory, chain_storage.id()),
                (pt, (((Some(active), ((Some(published), None), (None, None))), ledger), stored)),
                ns,
            );
            Self {
                atomic,
                invariant: Tracked(invariant),
                models: Tracked(models),
                stamp_log: Tracked(stamp_log),
                chain_storage: Tracked(chain_storage),
            }
        }}
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(guard): Tracked<Option<ReadGuard<'_>>>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, MarkObservation)>
        requires self.wf(), guard.is_some() ==> self.valid_guard(guard.unwrap(), old(vs)@),
        ensures ({
            let observation = receipt@.0;
            let mark = receipt@.1.element().1;
            &&& in_range(word, self.capacity())
            &&& final(vs)@.contains(old(vs)@)
            &&& observation@.0.loc() == self.loc()
            &&& load_acquire(observation@.0, old(vs)@, final(vs)@, word, observation@.1.timestamp, observation@.1.message_view)
            &&& receipt@.1.instance_id() == self.history_id()
            &&& receipt@.1.element().0 == observation@.1.timestamp
            &&& mark.word == word
            &&& mark.revision <= observation@.1.timestamp
            &&& mark.generation.is_some() == (tag(word) < FROZEN)
            &&& mark.cohort_view.is_some() == (tag(word) == COHORT)
            &&& mark.carries_links(final(vs)@)
            &&& publication_in(self.directory(), word as u32, mark.successor)
            &&& guard.is_some() && tag(word) < FROZEN && tag(word) & 1 == guard.unwrap().bank
                ==> mark.generation == Some(guard.unwrap().lease.element().0)
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u64 {
        proof_decl! {
            let ghost point;
            let ghost sample;
            let tracked stamp;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (pt, (((_, recent), ledger), _)) = &contents;
                let ghost before = vs@;
                let (word, Ghost(event)) = self.atomic.load(
                    Ordering::Acquire, Tracked(vs), Tracked(pt),
                );
                result = word;
                proof {
                    point = *pt;
                    sample = event;
                    let mark = ledger.value().marks[event.timestamp];
                    mark.preserve_links(event.message_view, vs@);
                    stamp = self.stamp_log.borrow().observe(event.timestamp, mark, ledger);
                    if let Some(guard) = &guard {
                        if mark.generation.is_some() && tags::active_key(mark).0 == guard.bank {
                            let last = last_of(*pt, self.invariant@.constant().1);
                            self.guarded_generation(guard, recent, ledger, *pt, before, vs@, event.timestamp, last);
                        }
                    }
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((point, sample)), stamp)) }
        word
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observation: Tracked<LatestSample>
        requires self.wf(),
        ensures
            in_range(word, self.capacity()),
            final(vs)@.contains(old(vs)@),
            observation@.witnessed(self.loc(), self.history_id(), word, old(vs)@, final(vs)@),
            self.observes(word, observation@.stamp, final(vs)@),
            observation@.stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! {
            let tracked observation;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut pt, ((design, mut ledger), stored)) = contents;
                let ghost before = pt;
                let (word, Ghost(step)) = self.atomic.fetch_or(
                    0, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = word;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    assert(word | 0u64 == word) by (bit_vector);
                    advance(before, pt, first, last, word, word, step);
                    last_is_unique(pt, first, last + 1);
                    let previous = ledger.value();
                    let mark = previous.marks[last];
                    let known = generations(design.1);
                    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                    mark.preserve_links(step.load_message_view, step.store_message_view);
                    stored.value().unwrap().preserve_view(self.directory(), step.load_message_view, step.store_message_view);
                    tags::append_valid(previous, before.hist(), last, known, mark, step.store_message_view, known, false);
                    register_top(self.directory(), previous, last + 1, mark, false);
                    self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, false), &mut ledger);
                    let tracked stamp = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                    mark.preserve_links(step.store_message_view, vs@);
                    observation = LatestSample { stamp, before, after: pt, update: step };
                    contents = (pt, ((design, ledger), stored));
                }
            });
            result
        }};
        proof_with! { |= Tracked(observation) }
        word
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(input): Tracked<Option<Activation>>,
            Tracked(dependency): Tracked<Option<DependentRead<'_>>>, Tracked(edit): Tracked<ChainEdit>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, HeadMark)>, Option<Activation>, Option<FrozenObservation>, ChainEditResult)>
        requires
            self.wf(),
            in_range(new, self.capacity()),
            valid_step(self.banks(), expected, new, input),
            dependency.is_some() ==> self.valid_dependency(expected, dependency.unwrap()),
            edit.valid(self.directory(), old(vs)@, expected as u32, new as u32,
                if dependency.is_some() { dependency.unwrap().observation.element().1.successor } else { None }),
        ensures ({
            let observation = receipt@.0;
            let returned = receipt@.1;
            let frozen = receipt@.2;
            let edited = receipt@.3;
            &&& frozen.is_some() == (result.is_ok() && tag(new) == FROZEN)
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.loc() == self.loc()
            &&& final(vs)@.contains(old(vs)@)
            &&& match result {
                Ok(loaded) => {
                    &&& edited.describes(edit, true, expected as u32, self.directory(), observation@.2.store_message_view)
                    &&& loaded == expected
                    &&& observation@.3.word == expected
                    &&& dependency.is_some() ==> observation@.3 == dependency.unwrap().observation.element().1
                    &&& observation@.0.hist().is_max_timestamp(observation@.2.load_timestamp)
                    &&& observation@.1.hist().is_max_timestamp(observation@.2.load_timestamp + 1)
                    &&& update_success(observation@.0, observation@.1, old(vs)@, final(vs)@, expected, new, Ordering::AcqRel, observation@.2)
                    &&& (returned.is_some() <==> tag(new) == FROZEN)
                    &&& returned.is_some() ==> returned.unwrap().instance_id() == bank_of(self.banks(), expected)
                        && returned.unwrap().value().1
                    &&& frozen.is_some() ==> {
                        let frozen = frozen.unwrap();
                        &&& frozen.stamp.instance_id() == self.history_id()
                        &&& frozen.point.loc() == self.loc()
                        &&& frozen.seen(final(vs)@)
                        &&& frozen.time() == observation@.2.load_timestamp + 1
                        &&& frozen.mark().retirement == Some((tag(expected) & 1, returned.unwrap().value().0))
                    }
                },
                Err(actual) => {
                    &&& edited.describes(edit, false, expected as u32, self.directory(), final(vs)@)
                    &&& actual != expected
                    &&& in_range(actual, self.capacity())
                    &&& update_fail(observation@.0, observation@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, observation@.2)
                    &&& returned == input
                },
            }
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn replace(&self, expected: u64, new: u64) -> Result<u64, u64> {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
            let ghost previous_mark;
            let tracked returned;
            let tracked frozen;
            let tracked edited;
        }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut pt, (((mut permit, mut recent), mut ledger), mut stored)) = contents;
                let ghost before = pt;
                let ghost caller = vs@;
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    previous_mark = ledger.value().marks[last];
                    if out.is_ok() {
                        if let Some(dependency) = &dependency {
                            self.matches_dependent_read(dependency, permit.tracked_borrow(),
                                &ledger, before, last, generations(recent));
                        }
                        advance(before, pt, first, last, expected, new, step);
                        last_is_unique(pt, first, last + 1);
                        let old_known = generations(recent);
                        let previous = ledger.value();
                        if tag(new) == FROZEN {
                            returned = permit;
                            permit = None;
                        } else if tag(expected) == FROZEN && tag(new) < FROZEN {
                            let tracked activation = input.tracked_unwrap();
                            let new_tag = tag(new);
                            assert(new_tag < 2);
                            assert(new_tag & 1 == new_tag) by (bit_vector) requires new_tag < 2,;
                            if new_tag == 0 {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().0, &recent.0.0, activation,
                                );
                                permit = Some(active);
                                recent.0 = (Some(published), recent.0.0);
                            } else {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().1, &recent.1.0, activation,
                                );
                                permit = Some(active);
                                recent.1 = (Some(published), recent.1.0);
                            }
                            returned = None;
                        } else {
                            returned = None;
                        }
                        ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                        let shape = stored.value().unwrap();
                        shape.preserve_view(self.directory(), step.load_message_view, step.store_message_view);
                        let tracked owners = self.chain_storage.borrow().take(shape, &mut stored);
                        let tracked chain = OwnedChain { order: shape.order, owners };
                        let tracked (applied, effect) = chain.apply(
                            edit, self.directory(), caller, step.store_message_view, new as u32,
                        );
                        let successor = applied.top_publication();
                        applied.publish_top(self.directory(), step.store_message_view);
                        self.chain_storage.borrow().put(applied, &mut stored, applied.owners);
                        edited = effect;
                        let mark = HeadMark {
                            word: new,
                            generation: if tag(new) < FROZEN { Some(permit.unwrap().value().0) } else { None },
                            revision: last + 1,
                            successor,
                            cohort_view: if tag(new) == COHORT { Some(step.store_message_view) } else { None },
                            retirement: if tag(new) == FROZEN {
                                Some((tag(expected) & 1, previous_mark.generation.unwrap()))
                            } else {
                                None
                            },
                        };
                        ThreadView::contains_refl(step.store_message_view);
                        let known = generations(recent);
                        tags::new_stamp(previous, before.hist(), last, old_known, mark, known);
                        tags::append_valid(previous, before.hist(), last, old_known, mark, step.store_message_view, known, true);
                        register_top(self.directory(), previous, last + 1, mark, true);
                        self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, true), &mut ledger);
                        if tag(new) == FROZEN {
                            let tracked stamp = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                            frozen = Some(FrozenObservation { stamp, point: pt });
                        } else {
                            frozen = None;
                        }
                    } else {
                        returned = input;
                        frozen = None;
                        edited = ChainEditResult::lost(edit);
                    }
                    prior = before;
                    post = pt;
                    event = step;
                    contents = (pt, (((permit, recent), ledger), stored));
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((prior, post, event, previous_mark)), returned, frozen, edited)) }
        result
    }
}
