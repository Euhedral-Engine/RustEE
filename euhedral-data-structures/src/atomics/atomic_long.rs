// verus: proven
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, PAtomicWeakI64, PAtomicWeakU64, StoreData, UpdateData,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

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

pub struct WordInvariant;

impl<T> InvariantPredicate<(CellId, nat, T), AtomicPointsTo<T>> for WordInvariant {
    open spec fn inv(initial: (CellId, nat, T), points_to: AtomicPointsTo<T>) -> bool {
        &&& points_to.loc() == initial.0
        &&& points_to.hist().get_value(initial.1) == Some(initial.2)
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
type $state = ObjectiveInvariant<(CellId, nat, $value), AtomicPointsTo<$value>, WordInvariant>;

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
        self.inv@.constant().0 == self.location()
    }

    #[inline]
    pub fn new(value: $value, Ghost(namespace): Ghost<int>) -> (word: Self)
        ensures word.initial_value() == value, word.namespace() == namespace,
    {
        let (atomic, Tracked(permission), _, Ghost(timestamp)) = $native::new(value);
        let ghost initial = (atomic.loc(), timestamp, value);
        let tracked inv = ObjectiveInvariant::<_, _, WordInvariant>::new(initial, permission, namespace);
        Self { atomic, inv: Tracked(inv) }
    }

    #[inline]
    pub fn load(
        &self,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((value, receipt): ($value, Ghost<LoadWitness<$value>>))
        requires order matches Ordering::Acquire || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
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
        let value;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => permission => {
            let (observed, Ghost(data)) = self.atomic.load(order, Tracked(view), Tracked(&permission));
            value = observed;
            proof { receipt = (permission, data); }
        });
        (value, Ghost(receipt))
    }

    #[inline]
    pub fn store(
        &self,
        value: $value,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (receipt: Ghost<StoreWitness<$value>>)
        requires order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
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
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => permission => {
            let ghost before = permission;
            let Ghost(data) = self.atomic.store(value, order, Tracked(view), Tracked(&mut permission));
            proof { receipt = (before, permission, data); }
        });
        Ghost(receipt)
    }

    #[inline]
    pub fn swap(
        &self,
        value: $value,
        order: Ordering,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((previous, receipt): ($value, Ghost<UpdateWitness<$value>>))
        requires order matches Ordering::AcqRel || order matches Ordering::Acquire
            || order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
            receipt@.0.loc() == self.location(),
            receipt@.2.success_order == order,
            update_success(receipt@.0, receipt@.1, old(view)@, final(view)@, previous, value, order, receipt@.2),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof { use_type_invariant(self); }
        let previous;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => permission => {
            let ghost before = permission;
            let (observed, Ghost(data)) = self.atomic.swap(value, order, Tracked(view), Tracked(&mut permission));
            previous = observed;
            proof { receipt = (before, permission, data); }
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
    ) -> ((result, receipt): (Result<$value, $value>, Ghost<UpdateWitness<$value>>))
        requires
            success matches Ordering::AcqRel || success matches Ordering::Acquire
                || success matches Ordering::Release || success matches Ordering::Relaxed || success matches Ordering::SeqCst,
            failure matches Ordering::Acquire || failure matches Ordering::Relaxed || failure matches Ordering::SeqCst,
        ensures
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
        let result;
        let ghost receipt;
        if WEAK {
            open_atomic_invariant!(self.inv.borrow().inner() => permission => {
                let ghost before = permission;
                let (outcome, Ghost(data)) = self.atomic.compare_exchange_weak(
                    current, next, success, failure, Tracked(view), Tracked(&mut permission),
                );
                result = outcome;
                proof { receipt = (before, permission, data); }
            });
        } else {
            open_atomic_invariant!(self.inv.borrow().inner() => permission => {
                let ghost before = permission;
                let (outcome, Ghost(data)) = self.atomic.compare_exchange(
                    current, next, success, failure, Tracked(view), Tracked(&mut permission),
                );
                result = outcome;
                proof { receipt = (before, permission, data); }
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
    ) -> ((previous, receipt): (i64, Ghost<UpdateWitness<i64>>))
        requires order matches Ordering::AcqRel || order matches Ordering::Acquire
            || order matches Ordering::Release || order matches Ordering::Relaxed || order matches Ordering::SeqCst,
        ensures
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
        let previous;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => permission => {
            let ghost before = permission;
            let (observed, Ghost(data)) = self.atomic.fetch_add_wrapping(
                delta, order, Tracked(view), Tracked(&mut permission),
            );
            previous = observed;
            proof { receipt = (before, permission, data); }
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
    ) -> ((previous, next, receipt): (i64, i64, Ghost<CallbackWitness<i64, F>>))
        requires
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
            forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        ensures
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
                callable == update,
                retry_chain(attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input,), output),
                    load_order, failure_order, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
                forall|observed: i64| #[trigger] call_requires(update, (observed,)),
        {
            let ghost before_load = view@;
            let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view));
            let ghost callback = callable;
            let next = callable(previous);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.compare_exchange::<WEAK>(
                previous, next, Ordering::SeqCst, failure_order, Tracked(&mut *view),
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
    ) -> ((previous, next, receipt): (i64, i64, Ghost<CallbackWitness<i64, F>>))
        requires
            load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
            failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
            forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        ensures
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
                callable == update,
                retry_chain(attempts, self.location(), |value: i64| value, |input: i64, output: i64| call_ensures(update, (input, value), output),
                    load_order, failure_order, WEAK, entry, view@),
                forall|i: int| 0 <= i < attempts.len() ==> (#[trigger] attempts[i]).outcome.is_err(),
                load_order matches Ordering::Acquire || load_order matches Ordering::SeqCst,
                failure_order matches Ordering::Relaxed || failure_order matches Ordering::SeqCst,
                forall|observed: i64| #[trigger] call_requires(update, (observed, value)),
        {
            let ghost before_load = view@;
            let (previous, Ghost(load)) = self.load(load_order, Tracked(&mut *view));
            let ghost callback = callable;
            let next = callable(previous, value);
            let ghost before_exchange = view@;
            let (outcome, Ghost(exchange)) = self.compare_exchange::<WEAK>(
                previous, next, Ordering::SeqCst, failure_order, Tracked(&mut *view),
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
