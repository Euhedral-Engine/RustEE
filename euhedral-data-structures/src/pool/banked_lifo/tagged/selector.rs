// verus: proven
//! Physical tagged selector observations and guarded mutations.

#[cfg(verus_keep_ghost)]
use super::super::banks::{selectors, turns};
#[cfg(verus_keep_ghost)]
use super::super::trusted::chain::{ChainEdit, ChainEditResult, OwnedChain, publication_in, top};
#[cfg(verus_keep_ghost)]
use super::super::trusted::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use super::super::trusted::gate_model::{Sealed, acquired, carry_opening, publish_bank};
#[cfg(verus_keep_ghost)]
use super::super::trusted::slot_actors::{RosterAccess, records_order, registered_roster};
#[cfg(verus_keep_ghost)]
use super::super::trusted::tagged_actors::{
    TaggedActorEdit, TaggedActorEffect, apply_tagged_actors,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::tags::{
    self, DependentRead, FrozenObservation, Generations, HeadMark, LatestSample, MarkObservation,
    ReadGuard, TaggedMutation,
};
#[cfg(verus_keep_ghost)]
use super::super::trusted::{Activation, ChainStorage, CohortRoots, HeldActors, StampLog};
#[cfg(verus_keep_ghost)]
use super::super::word::{COHORT, END, FROZEN};
use super::TaggedHead;
#[cfg(verus_keep_ghost)]
use super::{
    Recent, bank_of, generations, in_range, known_bank, register_top, same_bank, tag, valid_step,
};
#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, last_is_unique, last_of};
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl TaggedHead {
    /// The selector has already been observed in this thread. Later
    /// differences at the same location require a later physical write.
    pub(in crate::pool::banked_lifo) closed spec fn selected(
        &self, word: u64, stamp: MarkObservation, view: ThreadView,
    ) -> bool {
        &&& stamp.instance_id() == self.history_id() && stamp.element().1.word == word
        &&& exists|point: AtomicPointsTo<u64>| point.loc() == self.loc()
            && (#[trigger] point.get_timestamp(view)).is_some()
            && stamp.element().0 <= point.get_timestamp(view).unwrap()
    }

    pub(in crate::pool::banked_lifo) proof fn selected_stamp(
        &self, word: u64, stamp: MarkObservation, view: ThreadView,
    )
        requires self.selected(word, stamp, view),
        ensures
            stamp.instance_id() == self.history_id(), stamp.element().1.word == word,
            exists|point: AtomicPointsTo<u64>| point.loc() == self.loc()
                && (#[trigger] point.get_timestamp(view)).is_some()
                && stamp.element().0 <= point.get_timestamp(view).unwrap(),
    {}

    proof fn remember_selection(
        &self, stamp: MarkObservation, point: AtomicPointsTo<u64>, view: ThreadView,
    )
        requires
            stamp.instance_id() == self.history_id(), point.loc() == self.loc(),
            point.get_timestamp(view).is_some(), stamp.element().0 <= point.get_timestamp(view).unwrap(),
        ensures self.selected(stamp.element().1.word, stamp, view),
    {
    }

    pub(in crate::pool::banked_lifo) proof fn carry_selection(
        &self, word: u64, stamp: MarkObservation, before: ThreadView, after: ThreadView,
    )
        requires self.selected(word, stamp, before), after.contains(before),
        ensures self.selected(word, stamp, after), stamp.element().1.word == word,
    {
        let point = choose|point: AtomicPointsTo<u64>| point.loc() == self.loc()
            && (#[trigger] point.get_timestamp(before)).is_some()
            && stamp.element().0 <= point.get_timestamp(before).unwrap();
        point.get_timestamp_monotonic(after, before);
        self.remember_selection(stamp, point, after);
    }

    /// The active permission belongs to the publication still at the
    /// tip. Every closed observation of this gate precedes its opening.
    proof fn moved_after_closed(
        tracked &self, tracked active: &Activation, tracked closed: &Sealed, word: u64,
    )
        requires
            self.wf(), active.instance_id() == bank_of(self.banks(), word),
            closed.instance_id() == active.instance_id(),
        ensures
            active.value().2.is_some(),
            active.value().2.unwrap().0.loc() == closed.element().1,
            closed.element().0 < active.value().2.unwrap().1,
    {
        if tag(word) & 1 == 0 {
            self.models.borrow().0.active_after(active.value(), closed.element(), active, closed);
        } else {
            self.models.borrow().1.active_after(active.value(), closed.element(), active, closed);
        }
    }

    proof fn later_selection(
        tracked &self, tracked earlier: &MarkObservation, tracked ledger: &StampLog::ledger,
        point: AtomicPointsTo<u64>, before: ThreadView, after: ThreadView, at: nat,
        last: nat, tracked recent: &Recent,
    )
        requires
            self.wf(), self.selected(earlier.element().1.word, *earlier, before),
            point.loc() == self.loc(), ledger.instance_id() == self.history_id(),
            tags::valid(ledger.value(), point.hist(), last, generations(*recent)),
            load_timestamp_in_view(point, before, after, at),
            point.hist().contains_timestamp(at),
            turns::ranked(ledger.value(), point.hist(), self.invariant@.constant().1, last),
        ensures
            earlier.element().0 <= at,
            point.hist().value(at) != earlier.element().1.word ==> earlier.element().0 < at,
            turns::follows(earlier.element().1, ledger.value().marks[at]),
            point.hist().contains_timestamp(earlier.element().0),
            point.hist().value(earlier.element().0) == earlier.element().1.word,
    {
        let clock = choose|clock: AtomicPointsTo<u64>| clock.loc() == self.loc()
            && (#[trigger] clock.get_timestamp(before)).is_some()
            && earlier.element().0 <= clock.get_timestamp(before).unwrap();
        clock.get_timestamp_loc(point, before);
        self.stamp_log.borrow().observed(earlier.element().0, earlier.element().1, ledger, earlier);
        assert(ledger.value().marks.dom().contains(earlier.element().0));
        turns::compare(ledger.value(), point.hist(), self.invariant@.constant().1, last, earlier.element().0, at);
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
        model.reader_incarnation(dependency.lease.element(), permit.value().0, permit.value().2, dependency.lease, permit);
        tags::reuse_same_stamp(ledger.value(), before.hist(), last, known, time, last);
    }


    proof fn apply_replacement(
        tracked &self, expected: u64, new: u64, revision: nat, caller: ThreadView,
        loaded: ThreadView, published: ThreadView, tracked edit: ChainEdit,
        tracked actor_edit: TaggedActorEdit<'_>, tracked stored: ChainStorage::state,
        tracked actors: HeldActors, tracked credit: OpenInvariantCredit,
    ) -> (tracked changed: (ChainStorage::state, HeldActors, ChainEditResult, TaggedActorEffect))
        requires
            self.wf(), in_range(expected, self.capacity()),
            matches!(edit, ChainEdit::Detach) ==> expected as u32 != END,
            published.contains(caller), published.contains(loaded),
            stored.instance_id() == self.chain_storage@.id(), stored.value().is_some(),
            stored.value().unwrap().valid(self.directory(), loaded),
            stored.value().unwrap().attached(self.attachment(), self.actor_registration().1, loaded),
            top(stored.value().unwrap().order) == expected as u32,
            edit.valid(self.directory(), caller, expected as u32, new as u32,
                stored.value().unwrap().top_publication()),
            match edit {
                ChainEdit::Push(owner) => owner.attached_to(self.attachment(), new as u32 as nat, self.actor_registration().1, caller),
                _ => true,
            },
            actor_edit.accepts(edit, self.actor_registration().0, self.capacity(), self.namespace(), new as u32),
            actors.1.instance_id() == actors.0.id(),
            actors.1.roster().is_some(), actors.1.lease().is_none(),
            {
                let roster = actors.1.roster().unwrap();
                &&& roster.0.id() == self.actor_registration().0 && roster.0.capacity() == self.capacity()
                &&& registered_roster(roster.0, self.actor_registration().1, self.history_id(), roster.1, roster.2)
                &&& records_order(roster, self.actor_registration().1, stored.value().unwrap().order)
                &&& roster.1.dom().len() == stored.value().unwrap().order.len()
            },
        ensures
            changed.0.instance_id() == stored.instance_id(), changed.0.value().is_some(),
            changed.1.0 == actors.0 && changed.1.1.instance_id() == actors.1.instance_id(),
            changed.1.1.roster().is_some(), changed.1.1.lease().is_none(),
            changed.1.1.closure() == actors.1.closure(),
            ({
                let before = actors.1.roster().unwrap().2.value().transfers;
                let after = changed.1.1.roster().unwrap().2.value().transfers;
                if matches!(edit, ChainEdit::Preserve) { before == after } else { before < after }
            }),
            {
                let chain = changed.0.value().unwrap();
                let roster = changed.1.1.roster().unwrap();
                let successor = chain.top_publication();
                &&& chain.valid(self.directory(), published) && top(chain.order) == new as u32
                &&& chain.attached(self.attachment(), self.actor_registration().1, published)
                &&& publication_in(self.directory(), new as u32, successor)
                &&& successor.is_some() ==> successor.unwrap().seen(published)
                &&& matches!(edit, ChainEdit::Push(_)) ==> successor == match edit {
                    ChainEdit::Push(owner) => Some(owner.publication()),
                    _ => None,
                }
                &&& roster.0.id() == self.actor_registration().0 && roster.0.capacity() == self.capacity()
                &&& registered_roster(roster.0, self.actor_registration().1, self.history_id(), roster.1, roster.2)
                &&& records_order(roster, self.actor_registration().1, chain.order)
                &&& roster.1.dom().len() == chain.order.len()
            },
            changed.2.describes(edit, true, expected as u32, self.directory(), published),
            match edit {
                ChainEdit::Pop(_, _) => changed.2.owner.unwrap().attached_to(
                    self.attachment(), expected as u32 as nat, self.actor_registration().1, published),
                ChainEdit::Detach => changed.2.chain.unwrap().attached(
                    self.attachment(), self.actor_registration().1, published),
                _ => true,
            },
            changed.3.committed(edit, self.actor_registration().0, self.capacity(),
                self.actor_registration().1, self.history_id(), revision, expected as u32, new as u32,
                if changed.2.chain.is_some() { changed.2.chain.unwrap().order } else { Seq::empty() },
                actor_edit.access),
        opens_invariants actor_edit.namespaces()
    {
        reveal(TaggedActorEffect::committed);
        let tracked mut stored = stored;
        let tracked mut actors = actors;
        let shape = stored.value().unwrap();
        shape.preserve_view(self.directory(), loaded, published);
        shape.preserve_attached(self.attachment(), self.actor_registration().1, loaded, published);
        let tracked owners = self.chain_storage.borrow().take(shape, &mut stored);
        let tracked chain = OwnedChain { order: shape.order, owners };
        let original_edit = edit;
        let tracked (applied, effect) = chain.apply(edit, self.directory(), caller, published, new as u32);
        match original_edit {
            ChainEdit::Push(owner) => {
                if shape.order.contains(new as u32) {
                    let i = choose|i: int| 0 <= i < shape.order.len() && shape.order[i] == new as u32;
                    assert(applied.order[i + 1] != applied.order[0]);
                }
                OwnedChain::attached_after_push(
                    shape, applied, owner, new as u32, self.attachment(), self.actor_registration().1, caller, published,
                );
            },
            ChainEdit::Pop(_, _) => {
                OwnedChain::attached_after_pop(
                    shape, applied, effect.owner.unwrap(), self.attachment(), self.actor_registration().1, published,
                );
            },
            _ => {},
        }
        let tracked actor_effect;
        if matches!(original_edit, ChainEdit::Preserve) {
            actor_effect = TaggedActorEffect::lost(actor_edit);
        } else {
            let tracked authority = actor_edit.authority.tracked_unwrap();
            let tracked access = actor_edit.access.tracked_unwrap();
            let tracked (storage, mut roster) = actors;
            let tracked (held, closure) = storage.take(&mut roster);
            let tracked applied_actors;
            open_atomic_invariant_in_proof!(credit => authority.inner() => ledger => {
                applied_actors = apply_tagged_actors(original_edit, self.actor_registration().1,
                    self.history_id(), revision, expected as u32, new as u32, shape.order, applied.order, held, &mut ledger,
                    actor_edit.incoming, access);
            });
            let tracked (next_actors, changed) = applied_actors;
            storage.put(&mut roster, next_actors, closure);
            actors = (storage, roster);
            actor_effect = changed;
        }
        assert(actors.1.roster().unwrap().1.dom().len() == applied.order.len());
        applied.publish_top(self.directory(), published);
        self.chain_storage.borrow().put(applied, &mut stored, applied.owners);
        (stored, actors, effect, actor_effect)
    }
}

} // verus!

#[verus_verify]
impl TaggedHead {
    #[inline]
    #[verus_spec(slot =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(stamp): Tracked<&MarkObservation>,
            Tracked(reference): Tracked<&CohortRoots::messages>
            -> sample: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires
            self.wf(), self.observes(stamp.element().1.word, *stamp, old(vs)@),
            tag(stamp.element().1.word) == COHORT,
            reference.instance_id() == self.record_log_id(), reference.value().inline, reference.value().identity.is_none(),
        ensures
            final(vs)@.contains(old(vs)@), slot == reference.value().tip.0,
            sample@.0.loc() == self.loc(), sample@.1.order == Ordering::Acquire,
            sample@.1.timestamp >= stamp.element().1.revision,
            load_acquire(sample@.0, old(vs)@, final(vs)@, stamp.element().1.word, sample@.1.timestamp, sample@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn inline_slot(&self) -> u32 {
        proof_decl! { let ghost sample; }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((point, (((_, _), ledger), _)), (_, ((_, _), records))), _) = &contents;
                let ghost entered = vs@;
                let (word, Ghost(event)) = self.atomic.load(Ordering::Acquire, Tracked(vs), Tracked(point));
                result = word;
                proof {
                    let last = last_of(*point, self.invariant@.constant().1);
                    let (known, frozen) = stamp.element();
                    self.stamp_log.borrow().observed(known, frozen, ledger, stamp);
                    assert(point.hist().contains_timestamp(known));
                    assert(known <= last);
                    assert(ledger.value().marks[known] == ledger.value().marks[last]);
                    let view = frozen.cohort_view.unwrap();
                    assert(entered.contains(view));
                    assert(point.get_timestamp(view).unwrap() >= frozen.revision);
                    point.get_timestamp_monotonic(entered, view);
                    assert(event.timestamp >= frozen.revision);
                    assert(frozen.revision <= known);
                    assert(point.hist().contains_timestamp(frozen.revision));
                    assert(ledger.value().marks[frozen.revision] == frozen);
                    assert(point.hist().contains_timestamp(event.timestamp));
                    assert(event.timestamp <= last);
                    assert(ledger.value().marks[event.timestamp] == frozen);
                    self.record_roots.borrow().observed_tip(reference.key(), reference.value(), records, reference);
                    assert(reference.value().tip == records.value().inline_tip.unwrap());
                    assert(reference.value().tip == (word as u32, frozen.successor));
                    sample = (*point, event);
                }
            });
            result
        }};
        proof_with! { |= Ghost(sample) }
        word as u32
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(guard): Tracked<Option<ReadGuard<'_>>>,
            Tracked(earlier): Tracked<Option<&MarkObservation>>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, LoadData)>, MarkObservation)>
        requires self.wf(), guard.is_some() ==> self.valid_guard(guard.unwrap(), old(vs)@),
            earlier.is_some() ==> self.selected(earlier.unwrap().element().1.word, *earlier.unwrap(), old(vs)@),
        ensures ({
            let observation = receipt@.0;
            let mark = receipt@.1.element().1;
            &&& in_range(word, self.capacity())
            &&& final(vs)@.contains(old(vs)@)
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.order == Ordering::Acquire
            &&& load_acquire(observation@.0, old(vs)@, final(vs)@, word, observation@.1.timestamp, observation@.1.message_view)
            &&& receipt@.1.instance_id() == self.history_id()
            &&& receipt@.1.element().0 == observation@.1.timestamp
            &&& self.selected(word, receipt@.1, final(vs)@)
            &&& earlier.is_some() ==> earlier.unwrap().element().0 <= observation@.1.timestamp
            &&& earlier.is_some() ==> turns::follows(earlier.unwrap().element().1, mark)
            &&& earlier.is_some() && earlier.unwrap().element().1.word != word ==>
                earlier.unwrap().element().0 < observation@.1.timestamp
            &&& selectors::authentic(mark, self.loc())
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
    pub(in crate::pool::banked_lifo) fn load(&self) -> u64 {
        proof_decl! {
            let ghost point;
            let ghost sample;
            let tracked stamp;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((pt, (((_, recent), ledger), _)), _), _) = &contents;
                let ghost before = vs@;
                let (word, Ghost(event)) = self.atomic.load(
                    Ordering::Acquire, Tracked(vs), Tracked(pt),
                );
                result = word;
                proof {
                    point = *pt;
                    sample = event;
                    let mark = ledger.value().marks[event.timestamp];
                    selectors::recall(ledger.value(), self.loc(), event.timestamp);
                    mark.preserve_links(event.message_view, vs@);
                    stamp = self.stamp_log.borrow().observe(event.timestamp, mark, ledger);
                    self.remember_selection(stamp, *pt, vs@);
                    if let Some(previous) = earlier {
                        let last = last_of(*pt, self.invariant@.constant().1);
                        self.later_selection(previous, ledger, *pt, before, vs@, event.timestamp, last, recent);
                    }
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
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(check): Tracked<Option<&MarkObservation>>,
            Tracked(access): Tracked<&mut Option<RosterAccess>>,
            Tracked(sealed): Tracked<Option<Sealed>>
            -> observation: Tracked<LatestSample>
        requires
            self.wf(),
            sealed.is_some() ==> {
                let read = sealed.unwrap();
                let mark = check.unwrap().element().1;
                &&& check.is_some() && tag(mark.word) < FROZEN
                &&& read.instance_id() == bank_of(self.banks(), mark.word)
                &&& mark.opening.is_some() && mark.opening.unwrap().0.loc() == read.element().1 ==>
                    mark.opening.unwrap().1 <= read.element().0
            },
            check.is_some() ==> self.selected(check.unwrap().element().1.word, *check.unwrap(), old(vs)@),
            old(access).is_some() ==> check.is_some()
                && old(access).unwrap().valid() && old(access).unwrap().id() == self.actor_registration().0,
        ensures
            in_range(word, self.capacity()),
            final(vs)@.contains(old(vs)@),
            observation@.witnessed(self.loc(), self.history_id(), word, old(vs)@, final(vs)@),
            tags::covers_updates(observation@.before.hist(), final(vs)@),
            self.observes(word, observation@.stamp, final(vs)@),
            self.selected(word, observation@.stamp, final(vs)@),
            observation@.stamp.element().1.cohort_view.is_some() == (tag(word) == COHORT),
            check.is_some() && check.unwrap().element().1.word != word ==>
                check.unwrap().element().0 < observation@.update.load_timestamp,
            sealed.is_some() ==> turns::rank(check.unwrap().element().1) < turns::rank(observation@.stamp.element().1),
            check.is_some() ==> turns::follows(check.unwrap().element().1, observation@.stamp.element().1),
            final(access).is_some() == old(access).is_some(),
            old(access).is_some() && old(access).unwrap().private() && tag(word) < FROZEN && word as u32 == END ==>
                old(access).unwrap().count(self.actor_registration().1) == 0,
            old(access).is_some() ==> if tag(word) < FROZEN && word as u32 == END
                && check.unwrap().element().1.word == word {
                old(access).unwrap().after_empty(final(access).unwrap(), self.actor_registration().1)
            } else { *final(access) == *old(access) },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn sample(&self) -> u64 {
        proof_decl! {
            let tracked observation;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((mut pt, ((design, mut ledger), stored)), cohort), actors) = contents;
                let ghost before = pt;
                let ghost caller = vs@;
                let (word, Ghost(step)) = self.atomic.fetch_or(
                    0, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = word;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    assert(word | 0u64 == word) by (bit_vector);
                    advance(before, pt, first, last, word, word, step);
                    selectors::append(before, pt, first, last);
                    tags::preserve_updates(before, pt, step, word);
                    tags::acquire_updates(before.hist(), step.store_message_view, vs@);
                    last_is_unique(pt, first, last + 1);
                    let previous = ledger.value();
                    let mark = previous.marks[last];
                    selectors::recall(previous, self.loc(), last);
                    selectors::remember(previous, self.loc(), last + 1, mark, false);
                    turns::append(previous, before, pt, first, last, mark, false);
                    let known = generations(design.1);
                    ThreadView::contains_strict_contains(step.store_message_view, step.load_message_view);
                    mark.preserve_links(step.load_message_view, step.store_message_view);
                    if stored.value().is_some() {
                        stored.value().unwrap().preserve_view(self.directory(), step.load_message_view, step.store_message_view);
                        stored.value().unwrap().preserve_attached(self.attachment(), self.actor_registration().1, step.load_message_view, step.store_message_view);
                    }
                    if let Some(earlier) = check {
                        self.later_selection(earlier, &ledger, before, caller, vs@, step.load_timestamp, last, &design.1);
                        if sealed.is_some() && earlier.element().1 == mark {
                            self.moved_after_closed(design.0.tracked_borrow(), sealed.tracked_borrow(), word);
                            assert(false);
                        }
                        if access.is_some() && tag(word) < FROZEN && word as u32 == END {
                            let tracked acc = access.tracked_borrow_mut();
                            let tracked held = actors.0.read(&actors.1);
                            assert(stored.value().unwrap().order.len() == 0);
                            if acc.private() {
                                assert(held.1.actors().dom().is_empty());
                                acc.observe_empty(self.actor_registration().1, &held.2);
                            } else if acc.scoped() && earlier.element().1.word == word {
                                acc.sample_empty(self.actor_registration().1, &held.3);
                            }
                        }
                    }
                    tags::append_valid(previous, before.hist(), last, known, mark, step.store_message_view, known, false);
                    register_top(self.directory(), previous, last + 1, mark, false);
                    self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, false), &mut ledger);
                    let tracked stamp = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                    mark.preserve_links(step.store_message_view, vs@);
                    self.remember_selection(stamp, pt, vs@);
                    observation = LatestSample { stamp, before, after: pt, update: step };
                    contents = (((pt, ((design, ledger), stored)), cohort), actors);
                }
            });
            result
        }};
        proof_with! { |= Tracked(observation) }
        word
    }
}

impl TaggedHead {
    #[inline]
    #[verus_verify(rlimit(20))]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(input): Tracked<Option<Activation>>,
            Tracked(dependency): Tracked<Option<DependentRead<'_>>>, Tracked(edit): Tracked<ChainEdit>,
            Tracked(actor_edit): Tracked<TaggedActorEdit<'_>>, Tracked(earlier): Tracked<&MarkObservation>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData, HeadMark)>, Option<Activation>, Option<FrozenObservation>, ChainEditResult, Option<TaggedMutation>, TaggedActorEffect, MarkObservation)>
        requires
            self.wf(), self.selected(expected, *earlier, old(vs)@),
            in_range(new, self.capacity()),
            valid_step(self.banks(), expected, new, input),
            matches!(edit, ChainEdit::Preserve) ==> tag(expected) == FROZEN || tag(new) == COHORT,
            matches!(edit, ChainEdit::Detach) ==> expected as u32 != END,
            input.is_some() ==> acquired(input.unwrap().value().2, old(vs)@),
            actor_edit.accepts(edit, self.actor_registration().0, self.capacity(), self.namespace(), new as u32),
            dependency.is_some() ==> self.valid_dependency(expected, dependency.unwrap()),
            edit.valid(self.directory(), old(vs)@, expected as u32, new as u32,
                if dependency.is_some() { dependency.unwrap().observation.element().1.successor } else { None }),
            match edit {
                ChainEdit::Push(owner) => owner.attached_to(
                    self.attachment(), new as u32 as nat, self.actor_registration().1, old(vs)@),
                _ => true,
            },
        ensures ({
            let observation = receipt@.0;
            let returned = receipt@.1;
            let frozen = receipt@.2;
            let edited = receipt@.3;
            let mutation = receipt@.4;
            &&& mutation.is_some() == result.is_ok()
            &&& self.selected(receipt@.6.element().1.word, receipt@.6, final(vs)@)
            &&& selectors::authentic(receipt@.6.element().1, self.loc())
            &&& turns::rank(earlier.element().1) < turns::rank(receipt@.6.element().1)
            &&& frozen.is_some() == (result.is_ok() && tag(new) == FROZEN)
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.loc() == self.loc()
            &&& final(vs)@.contains(old(vs)@)
            &&& match result {
                Ok(loaded) => {
                    let change = mutation.unwrap();
                    &&& change.during(self.loc(), self.history_id(), old(vs)@, final(vs)@)
                    &&& change.event == observation@.2
                    &&& change.previous.element().1 == observation@.3
                    &&& change.published.element().1.word == new
                    &&& receipt@.6 == change.published
                    &&& tag(new) == FROZEN ==> change.published.element().1.retirement
                        == Some((tag(expected) & 1, returned.unwrap().value().0))
                    &&& tag(expected) == FROZEN && tag(new) < FROZEN ==>
                        change.published.element().1.generation == Some(input.unwrap().value().0)
                    &&& (match edit {
                        ChainEdit::Push(owner) => change.published.element().1.successor == Some(owner.publication()),
                        _ => true,
                    })
                    &&& edited.describes(edit, true, expected as u32, self.directory(), observation@.2.store_message_view)
                    &&& (match edit {
                        ChainEdit::Pop(_, _) => edited.owner.unwrap().attached_to(
                            self.attachment(), expected as u32 as nat, self.actor_registration().1, observation@.2.store_message_view),
                        ChainEdit::Detach => edited.chain.unwrap().attached(
                            self.attachment(), self.actor_registration().1, observation@.2.store_message_view),
                        _ => true,
                    })
                    &&& receipt@.5.committed(edit, self.actor_registration().0, self.capacity(), self.actor_registration().1,
                        self.history_id(), observation@.2.load_timestamp + 1, expected as u32, new as u32,
                        if edited.chain.is_some() { edited.chain.unwrap().order } else { Seq::empty() },
                        actor_edit.access)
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
                    &&& receipt@.5.single == actor_edit.incoming && receipt@.5.batch.is_none()
                    &&& receipt@.5.access == actor_edit.access
                    &&& actual != expected
                    &&& receipt@.6.element().0 == observation@.2.load_timestamp && receipt@.6.element().1.word == actual
                    &&& observation@.2.weak == Some(false)
                    &&& observation@.2.success_order == Ordering::AcqRel && observation@.2.failure_order == Some(Ordering::Acquire)
                    &&& earlier.element().0 < observation@.2.load_timestamp
                    &&& observation@.0.hist().contains_timestamp(earlier.element().0)
                    &&& observation@.0.hist().value(earlier.element().0) == expected
                    &&& in_range(actual, self.capacity())
                    &&& update_fail(observation@.0, observation@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, observation@.2)
                    &&& returned == input
                },
            }
        }),
        opens_invariants iset![self.namespace()].union(actor_edit.namespaces())
        no_unwind
    )]
    pub(in crate::pool::banked_lifo) fn replace(
        &self,
        expected: u64,
        new: u64,
    ) -> Result<u64, u64> {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
            let ghost previous_mark;
            let tracked returned;
            let tracked frozen;
            let tracked edited;
            let tracked mutation;
            let tracked actor_effect;
            let tracked reached;
        }
        let result = verus_exec_expr! {{
            let tracked credit = create_open_invariant_credit();
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (((mut pt, (((mut permit, mut recent), mut ledger), mut stored)), cohort), mut actors) = contents;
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
                        selectors::append(before, pt, first, last);
                        tags::preserve_updates(before, pt, step, new);
                        last_is_unique(pt, first, last + 1);
                        let old_known = generations(recent);
                        let previous = ledger.value();
                        self.later_selection(earlier, &ledger, before, caller, step.intermediate_thread_view, last, last, &recent);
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
                        let former_transfers = actors.1.roster().unwrap().2.value().transfers;
                        let tracked (next_chain, next_actors, chain_effect, roster_effect) =
                            self.apply_replacement(expected, new, last + 1, caller, step.load_message_view,
                                step.store_message_view, edit, actor_edit, stored, actors, credit);
                        let successor = next_chain.value().unwrap().top_publication();
                        stored = next_chain;
                        actors = next_actors;
                        edited = chain_effect;
                        actor_effect = roster_effect;
                        let mark = HeadMark {
                            word: new,
                            opening: if tag(new) < FROZEN { permit.unwrap().value().2 } else { None },
                            generation: if tag(new) < FROZEN { Some(permit.unwrap().value().0) } else { None },
                            revision: last + 1,
                            publication: Some((first, before, pt, step, caller, vs@)),
                            successor,
                            cohort_view: if tag(new) == COHORT { Some(step.store_message_view) } else { None },
                            retirement: if tag(new) == FROZEN {
                                Some((tag(expected) & 1, previous_mark.generation.unwrap()))
                            } else {
                                None
                            },
                        };
                        if mark.opening.is_some() {
                            if tag(expected) == FROZEN {
                                ThreadView::contains_strict_contains(vs@, step.intermediate_thread_view);
                                ThreadView::contains_trans(vs@, step.intermediate_thread_view, caller);
                                ThreadView::contains_trans(step.store_message_view, vs@, caller);
                                carry_opening(mark.opening, caller, step.store_message_view);
                            } else {
                                carry_opening(mark.opening, step.load_message_view, step.store_message_view);
                            }
                        }
                        ThreadView::contains_refl(step.store_message_view);
                        selectors::certify(mark, first, before, pt, step, caller, vs@);
                        selectors::remember(previous, self.loc(), last + 1, mark, true);
                        turns::append(previous, before, pt, first, last, mark, true);
                        super::transfer_mark(previous_mark, mark, former_transfers,
                            actors.1.roster().unwrap().2.value().transfers);
                        let known = generations(recent);
                        tags::new_stamp(previous, before.hist(), last, old_known, mark, known);
                        tags::append_valid(previous, before.hist(), last, old_known, mark, step.store_message_view, known, true);
                        register_top(self.directory(), previous, last + 1, mark, true);
                        let tracked observed = self.stamp_log.borrow().observe(last, previous_mark, &ledger);
                        self.stamp_log.borrow().append(tags::append(previous, last + 1, mark, true), &mut ledger);
                        let tracked published = self.stamp_log.borrow().observe(last + 1, mark, &ledger);
                        self.remember_selection(published, pt, vs@);
                        reached = published.clone();
                        mutation = Some(TaggedMutation {
                            previous: observed, published: published.clone(), before, after: pt,
                            event: step, entered: caller, exited: vs@,
                        });
                        if tag(new) == FROZEN {
                            frozen = Some(FrozenObservation { stamp: published, point: pt });
                        } else {
                            frozen = None;
                        }
                    } else {
                        self.later_selection(earlier, &ledger, before, caller, vs@, step.load_timestamp, last, &recent);
                        let at = step.load_timestamp;
                        selectors::recall(ledger.value(), self.loc(), at);
                        reached = self.stamp_log.borrow().observe(at, ledger.value().marks[at], &ledger);
                        self.remember_selection(reached, pt, vs@);
                        returned = input;
                        frozen = None;
                        edited = ChainEditResult::lost(edit);
                        mutation = None;
                        actor_effect = TaggedActorEffect::lost(actor_edit);
                    }
                    prior = before;
                    post = pt;
                    event = step;
                    contents = (((pt, (((permit, recent), ledger), stored)), cohort), actors);
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((prior, post, event, previous_mark)), returned, frozen, edited, mutation, actor_effect, reached)) }
        result
    }
}
