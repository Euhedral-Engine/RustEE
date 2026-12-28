// verus: proven
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, PAtomicWeakI64, PAtomicWeakU64, StoreData, UpdateData,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    group_view_history, load_acquire, load_relaxed, seqcst_as_acquire, seqcst_as_release,
    store_relaxed, store_release, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

#[cfg(verus_keep_ghost)]
use super::verus::word::{append_retry, earlier_attempts_failed, read_from, retry_chain};

verus! {

broadcast use group_view_history;

pub type LoadWitness<T> = (AtomicPointsTo<T>, LoadData);
pub type StoreWitness<T> = (AtomicPointsTo<T>, AtomicPointsTo<T>, StoreData);
pub type UpdateWitness<T> = (AtomicPointsTo<T>, AtomicPointsTo<T>, UpdateData);

/// A caller can retain one exclusive writer permission per physical array slot.
/// Shared words admit overlapping writes and promise only the observed history.
pub type WordCursors<T> = Map<int, GhostVar<(nat, T)>>;

#[allow(dead_code, reason = "the physical location, slot and owner are used only by proofs")]
pub ghost struct WordKey<T> {
    pub origin: AtomicPointsTo<T>,
    pub index: int,
    pub owner: Option<Loc>,
}

impl<T> WordKey<T> {
    pub open spec fn ordered(self) -> bool { self.owner.is_some() }

    pub open spec fn ready(self, cursors: WordCursors<T>, view: ThreadView) -> bool {
        self.ordered() ==> {
            &&& cursors.dom().contains(self.index)
            &&& cursors[self.index].id() == self.owner.unwrap()
            &&& self.origin.get_timestamp(view).is_some()
            &&& cursors[self.index]@.0 <= self.origin.get_timestamp(view).unwrap()
        }
    }

    pub open spec fn observed(self, cursors: WordCursors<T>, value: T) -> bool {
        self.ordered() ==> cursors[self.index]@.1 == value
    }

    /// A write to a different physical slot leaves this cursor usable.
    pub proof fn preserve(
        self, old_map: WordCursors<T>, new_map: WordCursors<T>, before: ThreadView, after: ThreadView,
    )
        requires
            self.ready(old_map, before), after.contains(before),
            old_map.dom().contains(self.index) ==> {
                &&& new_map.dom().contains(self.index)
                &&& new_map[self.index] == old_map[self.index]
            },
        ensures self.ready(new_map, after),
    {
        self.origin.get_timestamp_monotonic(after, before);
    }

    pub open spec fn wrote(self, before: WordCursors<T>, after: WordCursors<T>, value: T) -> bool {
        if self.ordered() {
            &&& after.dom() == before.dom()
            &&& after.remove(self.index) == before.remove(self.index)
            &&& after[self.index]@.0 > before[self.index]@.0
            &&& after[self.index]@.1 == value
        } else {
            after == before
        }
    }

    pub open spec fn current(self, pt: AtomicPointsTo<T>, auth: GhostVarAuth<(nat, T)>) -> bool {
        &&& pt.loc() == self.origin.loc()
        &&& self.ordered() ==> {
            &&& self.owner == Some(auth.id())
            &&& pt.hist().is_max_timestamp(auth@.0)
            &&& pt.hist().get_value(auth@.0) == Some(auth@.1)
        }
    }

    /// A view containing the exclusive writer's timestamp can only read the tip.
    pub proof fn observe(
        self, pt: AtomicPointsTo<T>, tracked auth: &GhostVarAuth<(nat, T)>,
        tracked cursors: &WordCursors<T>, before: ThreadView, stamp: nat, value: T,
    )
        requires
            self.current(pt, *auth), self.ready(*cursors, before),
            pt.get_timestamp(before).is_some() ==> pt.get_timestamp(before).unwrap() <= stamp,
            pt.hist().get_value(stamp) == Some(value),
        ensures self.observed(*cursors, value),
    {
        if self.ordered() {
            auth.agree(cursors.tracked_borrow(self.index));
            self.origin.get_timestamp_loc(pt, before);
            assert(pt.hist().contains_timestamp(stamp));
            assert(auth@.0 == stamp);
        }
    }

    pub proof fn advance(
        self, old_pt: AtomicPointsTo<T>, new_pt: AtomicPointsTo<T>,
        tracked auth: &mut GhostVarAuth<(nat, T)>, tracked cursors: &mut WordCursors<T>,
        before: ThreadView, after: ThreadView, stamp: nat, value: T, message: ThreadView,
    )
        requires
            self.current(old_pt, *old(auth)), self.ready(*old(cursors), before),
            old_pt.loc() == new_pt.loc(),
            old_pt.get_timestamp(before).is_some() ==> old_pt.get_timestamp(before).unwrap() < stamp,
            new_pt.hist() == old_pt.hist().insert(stamp, value, message),
            new_pt.get_timestamp(after).is_some(),
            stamp <= new_pt.get_timestamp(after).unwrap(),
        ensures
            self.current(new_pt, *final(auth)), self.ready(*final(cursors), after),
            self.wrote(*old(cursors), *final(cursors), value),
    {
        if self.ordered() {
            self.origin.get_timestamp_loc(old_pt, before);
            self.origin.get_timestamp_loc(new_pt, after);
            let tracked mut cursor = cursors.tracked_remove(self.index);
            auth.agree(&cursor);
            assert(auth@.0 < stamp);
            assert forall|t: nat| #[trigger] new_pt.hist().contains_timestamp(t) implies t <= stamp by {
                if t != stamp { assert(old_pt.hist().contains_timestamp(t)); }
            }
            auth.update(&mut cursor, (stamp, value));
            cursors.tracked_insert(self.index, cursor);
            assert(cursors.dom() =~= old(cursors).dom());
            assert(cursors.remove(self.index) =~= old(cursors).remove(self.index));
        }
    }
}

pub struct WordInvariant;

impl<T> InvariantPredicate<(WordKey<T>, nat, T), (AtomicPointsTo<T>, GhostVarAuth<(nat, T)>)> for WordInvariant {
    open spec fn inv(initial: (WordKey<T>, nat, T), state: (AtomicPointsTo<T>, GhostVarAuth<(nat, T)>)) -> bool {
        &&& initial.0.current(state.0, state.1)
        &&& state.0.hist().get_value(initial.1) == Some(initial.2)
    }
}

/// The actual observation, callback operands, and outcome of one attempt.
#[allow(dead_code, reason = "attempt fields are read only by proofs")]
pub ghost struct RetryAttempt<T, W> {
    pub before_load: ThreadView,
    pub before_exchange: ThreadView,
    pub after_exchange: ThreadView,
    pub load: LoadWitness<W>,
    pub previous: T,
    pub next: T,
    pub exchange: UpdateWitness<W>,
    pub outcome: Result<W, W>,
}

/// The callback state and operands from the attempt that actually wrote the new word.
#[allow(dead_code, reason = "receipt fields are read only by proofs")]
pub ghost struct CallbackWitness<T, F> {
    pub attempts: Seq<RetryAttempt<T, T>>,
    pub load: LoadWitness<T>,
    pub before_exchange: ThreadView,
    pub callback: F,
    pub previous: T,
    pub next: T,
    pub exchange: UpdateWitness<T>,
}


} // verus!

macro_rules! define_atomic_word {
    ($name:ident, $state:ident, $native:ident, $value:ty) => {
        verus! {
type $state = ObjectiveInvariant<(WordKey<$value>, nat, $value), (AtomicPointsTo<$value>, GhostVarAuth<(nat, $value)>), WordInvariant>;

/// A word and its proof-only memory history.
pub struct $name {
    atomic: $native,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    inv: Tracked<$state>,
}

impl $name {
    pub closed spec fn location(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn initial_value(&self) -> $value {
        self.inv@.constant().2
    }

    /// The timestamp of the initial message of the word's history, which holds `initial_value`.
    pub closed spec fn first_timestamp(&self) -> nat {
        self.inv@.constant().1
    }

    #[verifier::type_invariant]
    closed spec fn bound_to_location(&self) -> bool {
        self.inv@.constant().0.origin.loc() == self.location()
    }

    pub closed spec fn key(&self) -> WordKey<$value> { self.inv@.constant().0 }

    #[inline]
    pub fn new(
        value: $value, Ghost(namespace): Ghost<int>, Ghost(index): Ghost<int>, Ghost(ordered): Ghost<bool>,
    ) -> ((word, initial, rights): (Self, Tracked<ViewSeen>, Tracked<WordCursors<$value>>))
        ensures
            word.initial_value() == value, word.namespace() == namespace,
            word.key().ordered() == ordered, word.key().index == index,
            word.key().ready(rights@, initial@@), word.key().observed(rights@, value),
            rights@.dom() == if ordered { Set::empty().insert(index) } else { Set::empty() },
    {
        let (atomic, Tracked(permission), initial, Ghost(timestamp)) = $native::new(value);
        let tracked (auth, token) = GhostVarAuth::new((timestamp, value));
        let ghost key = WordKey { origin: permission, index, owner: if ordered { Some(auth.id()) } else { None } };
        let tracked mut rights = Map::tracked_empty();
        proof {
            if ordered { rights.tracked_insert(index, token); }
            assert(permission.hist().is_max_timestamp(timestamp));
        }
        let tracked inv = ObjectiveInvariant::<_, _, WordInvariant>::new(
            (key, timestamp, value), (permission, auth), namespace,
        );
        (Self { atomic, inv: Tracked(inv) }, initial, Tracked(rights))
    }

    #[inline]
    pub fn load(
        &self,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<$value>>,
    ) -> ((value, receipt): ($value, Ghost<LoadWitness<$value>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::Acquire || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            *final(cursors) == *old(cursors), self.key().observed(*old(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.0.hist().get_value(self.first_timestamp()) == Some(self.initial_value()),
            receipt@.1.order == order,
            match seqcst_as_acquire(order) {
                Ordering::Acquire => load_acquire(
                    receipt@.0, old(view)@, final(view)@, value, receipt@.1.timestamp, receipt@.1.message_view,
                ),
                Ordering::Relaxed => load_relaxed(
                    receipt@.0, old(view)@, final(view)@, value, receipt@.1.timestamp, receipt@.1.message_view,
                ),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost entry = view@;
        let value;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (observed, Ghost(data)) = self.atomic.load(order, Tracked(view), Tracked(&state.0));
            value = observed;
            proof {
                self.key().observe(state.0, &state.1, cursors, entry, data.timestamp, observed);
                receipt = (state.0, data);
            }
        });
        (value, Ghost(receipt))
    }

    #[inline]
    pub fn store(
        &self,
        value: $value,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<$value>>,
    ) -> (receipt: Ghost<StoreWitness<$value>>)
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.order == order,
            match seqcst_as_release(order) {
                Ordering::Release => store_release(
                    receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view,
                ),
                Ordering::Relaxed => store_relaxed(
                    receipt@.0, receipt@.1, old(view)@, final(view)@, value, receipt@.2.timestamp, receipt@.2.message_view,
                ),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost entry = view@;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0;
            let Ghost(data) = self.atomic.store(value, order, Tracked(view), Tracked(&mut state.0));
            proof {
                self.key().advance(before, state.0, &mut state.1, cursors, entry, view@, data.timestamp, value, data.message_view);
                receipt = (before, state.0, data);
            }
        });
        Ghost(receipt)
    }

    #[inline]
    pub fn swap(
        &self,
        value: $value,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<$value>>,
    ) -> ((previous, receipt): ($value, Ghost<UpdateWitness<$value>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::AcqRel || order matches Ordering::Acquire
            || order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), previous),
            self.key().wrote(*old(cursors), *final(cursors), value),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == order,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, previous, value, order, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost entry = view@;
        let previous;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0;
            let (observed, Ghost(data)) = self.atomic.swap(value, order, Tracked(view), Tracked(&mut state.0));
            previous = observed;
            proof {
                self.key().observe(before, &state.1, cursors, entry, data.load_timestamp, observed);
                self.key().advance(before, state.0, &mut state.1, cursors, entry, view@,
                    data.load_timestamp + 1, value, data.store_message_view);
                receipt = (before, state.0, data);
            }
        });
        (previous, Ghost(receipt))
    }

    #[inline]
    pub fn compare_exchange<const WEAK: bool>(
        &self,
        current: $value,
        next: $value,
        success: Ordering,
        failure: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<$value>>,
    ) -> ((result, receipt): (Result<$value, $value>, Ghost<UpdateWitness<$value>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            success matches Ordering::AcqRel || success matches Ordering::Acquire
                || success matches Ordering::Release || success matches Ordering::Relaxed || success matches Ordering::SeqCst,
            failure matches Ordering::Acquire || failure matches Ordering::Relaxed || failure matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            match result {
                Ok(previous) => self.key().observed(*old(cursors), previous)
                    && self.key().wrote(*old(cursors), *final(cursors), next),
                Err(previous) => self.key().observed(*old(cursors), previous) && *final(cursors) == *old(cursors),
            },
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == success,
            receipt@.2.failure_order == Some(failure),
            receipt@.2.weak == Some(WEAK),
            match result {
                Ok(value) => value == current && update_success(
                    receipt@.0, receipt@.1, old(view)@, final(view)@, current, next, success, receipt@.2,
                ),
                Err(witness) => (WEAK || witness != current) && update_fail(
                    receipt@.0, receipt@.1, old(view)@, final(view)@, witness, failure, receipt@.2,
                ),
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost entry = view@;
        let result;
        let ghost receipt;
        if WEAK {
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost before = state.0;
                let (outcome, Ghost(data)) = self.atomic.compare_exchange_weak(
                    current, next, success, failure, Tracked(view), Tracked(&mut state.0),
                );
                result = outcome;
                proof {
                    let seen = match outcome { Ok(v) => v, Err(v) => v };
                    self.key().observe(before, &state.1, cursors, entry, data.load_timestamp, seen);
                    if outcome.is_ok() {
                        self.key().advance(before, state.0, &mut state.1, cursors, entry, view@,
                            data.load_timestamp + 1, next, data.store_message_view);
                    }
                    receipt = (before, state.0, data);
                }
            });
        } else {
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost before = state.0;
                let (outcome, Ghost(data)) = self.atomic.compare_exchange(
                    current, next, success, failure, Tracked(view), Tracked(&mut state.0),
                );
                result = outcome;
                proof {
                    let seen = match outcome { Ok(v) => v, Err(v) => v };
                    self.key().observe(before, &state.1, cursors, entry, data.load_timestamp, seen);
                    if outcome.is_ok() {
                        self.key().advance(before, state.0, &mut state.1, cursors, entry, view@,
                            data.load_timestamp + 1, next, data.store_message_view);
                    }
                    receipt = (before, state.0, data);
                }
            });
        }
        (result, Ghost(receipt))
    }


}

        } // verus!
    };
}

define_atomic_word!(AtomicLong, WordState, PAtomicWeakI64, i64);
define_atomic_word!(AtomicBits, BitsState, PAtomicWeakU64, u64);

verus! {

impl AtomicLong {
    #[inline]
    pub fn fetch_add(
        &self,
        delta: i64,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<i64>>,
    ) -> ((previous, receipt): (i64, Ghost<UpdateWitness<i64>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            order matches Ordering::AcqRel || order matches Ordering::Acquire
            || order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), previous),
            self.key().wrote(*old(cursors), *final(cursors), wrapping_add(previous, delta)),
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == order,
            update_success(
                receipt@.0, receipt@.1, old(view)@, final(view)@, previous, wrapping_add(previous, delta),
                order, receipt@.2,
            ),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let ghost entry = view@;
        let previous;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost before = state.0;
            let (observed, Ghost(data)) = self.atomic.fetch_add_wrapping(
                delta, order, Tracked(view), Tracked(&mut state.0),
            );
            previous = observed;
            proof {
                self.key().observe(before, &state.1, cursors, entry, data.load_timestamp, observed);
                self.key().advance(before, state.0, &mut state.1, cursors, entry, view@,
                    data.load_timestamp + 1, wrapping_add(observed, delta), data.store_message_view);
                receipt = (before, state.0, data);
            }
        });
        (previous, Ghost(receipt))
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn transform<const WEAK: bool, F: FnMut(i64) -> i64>(
        &self,
        update: F,
        load_order: Ordering,
        failure_order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<i64>>,
    ) -> ((previous, next, receipt): (i64, i64, Ghost<CallbackWitness<i64, F>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), previous),
            self.key().wrote(*old(cursors), *final(cursors), next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                load_order, failure_order, WEAK, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, load_order),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            receipt@.previous == previous,
            receipt@.next == next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (previous,), next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == load_order,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(failure_order),
            receipt@.exchange.2.weak == Some(WEAK),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, previous, next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    {
        let mut callable = update;
        let ghost entry = view@;
        let ghost mut attempts = Seq::<RetryAttempt<i64, i64>>::empty();
        loop
            invariant
                entry == old(view)@,
                view@.contains(old(view)@),
                *cursors == *old(cursors), self.key().ready(*cursors, view@),
                callable == update,
                retry_chain(attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                    load_order, failure_order, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
                forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        {
            let ghost before_load = view@;
            let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));
            let ghost callback = callable;
            let next = callable(previous);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.compare_exchange::<WEAK>(
                previous, next, Ordering::SeqCst, failure_order, Tracked(&mut *view), Tracked(&mut *cursors),
            );
            proof {
                let attempt = RetryAttempt {
                    before_load, before_exchange, after_exchange: view@,
                    load, previous, next, exchange, outcome,
                };
                append_retry(attempts, attempt, self.location(),
                    |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                    load_order, failure_order, WEAK, entry);
                attempts = attempts.push(attempt);
            }
            if outcome.is_ok() {
                return (previous, next, Ghost(CallbackWitness {
                    attempts, load, before_exchange, callback, previous, next, exchange,
                }));
            }
        }
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn combine<const WEAK: bool, F: FnMut(i64, i64) -> i64>(
        &self,
        value: i64, update: F,
        load_order: Ordering,
        failure_order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(cursors): Tracked<&mut WordCursors<i64>>,
    ) -> ((previous, next, receipt): (i64, i64, Ghost<CallbackWitness<i64, F>>))
        requires
            self.key().ready(*old(cursors), old(view)@),
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
            final(view)@.contains(old(view)@),
            self.key().ready(*final(cursors), final(view)@),
            self.key().observed(*old(cursors), previous),
            self.key().wrote(*old(cursors), *final(cursors), next),
            receipt@.attempts.len() > 0,
            retry_chain(receipt@.attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                load_order, failure_order, WEAK, old(view)@, final(view)@),
            earlier_attempts_failed(receipt@.attempts),
            receipt@.attempts.last().outcome == Ok(receipt@.previous),
            receipt@.attempts.last().load == receipt@.load,
            receipt@.attempts.last().exchange == receipt@.exchange,
            receipt@.attempts.last().previous == receipt@.previous,
            receipt@.attempts.last().next == receipt@.next,
            receipt@.attempts.last().before_exchange == receipt@.before_exchange,
            read_from(receipt@.load, self.location(), receipt@.attempts.last().before_load,
                receipt@.before_exchange, receipt@.previous, load_order),
            receipt@.load.0.hist().contains_timestamp(receipt@.load.1.timestamp),
            receipt@.load.0.hist().value(receipt@.load.1.timestamp) == receipt@.previous,
            receipt@.previous == previous,
            receipt@.next == next,
            receipt@.callback == update,
            call_ensures(receipt@.callback, (previous, value), next),
            receipt@.load.0.loc() == self.location(),
            receipt@.load.1.order == load_order,
            receipt@.exchange.0.loc() == self.location(),
            receipt@.exchange.2.success_order == Ordering::SeqCst,
            receipt@.exchange.2.failure_order == Some(failure_order),
            receipt@.exchange.2.weak == Some(WEAK),
            update_success(
                receipt@.exchange.0, receipt@.exchange.1, receipt@.before_exchange,
                final(view)@, previous, next, Ordering::SeqCst, receipt@.exchange.2,
            ),
    {
        let mut callable = update;
        let ghost entry = view@;
        let ghost mut attempts = Seq::<RetryAttempt<i64, i64>>::empty();
        loop
            invariant
                entry == old(view)@,
                view@.contains(old(view)@),
                *cursors == *old(cursors), self.key().ready(*cursors, view@),
                callable == update,
                retry_chain(attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                    load_order, failure_order, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
                forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        {
            let ghost before_load = view@;
            let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view), Tracked(&mut *cursors));
            let ghost callback = callable;
            let next = callable(previous, value);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.compare_exchange::<WEAK>(
                previous, next, Ordering::SeqCst, failure_order, Tracked(&mut *view), Tracked(&mut *cursors),
            );
            proof {
                let attempt = RetryAttempt {
                    before_load, before_exchange, after_exchange: view@,
                    load, previous, next, exchange, outcome,
                };
                append_retry(attempts, attempt, self.location(),
                    |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                    load_order, failure_order, WEAK, entry);
                attempts = attempts.push(attempt);
            }
            if outcome.is_ok() {
                return (previous, next, Ghost(CallbackWitness {
                    attempts, load, before_exchange, callback, previous, next, exchange,
                }));
            }
        }
    }
}

} // verus!
