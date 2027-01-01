// verus: proven
//! One transferable permission marks the transition to a closed, empty counter.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

#[cfg(verus_keep_ghost)]
#[path = "verus/history.rs"]
mod history;
#[cfg(verus_keep_ghost)]
pub use history::acquires;
#[cfg(verus_keep_ghost)]
use history::{append, chain};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub const CLOSED: usize = 1usize << (usize::BITS - 1);

type Token = GhostVar<()>;
type Key = (CellId, Loc);
type Shared = (AtomicPointsTo<usize>, (Ghost<nat>, Option<Token>));

struct Counter;

impl InvariantPredicate<Key, Shared> for Counter {
    open spec fn inv(key: Key, state: Shared) -> bool {
        let h = state.0.hist();
        let tip = state.1.0@;
        &&& state.0.loc() == key.0
        &&& chain(h, tip)
        &&& state.1.1.is_some() == (h.value(tip) != CLOSED)
        &&& state.1.1 matches Some(t) ==> t.id() == key.1
    }
}

pub struct State {
    word: PAtomicWeakUsize,
    #[allow(dead_code, reason = "erased counter history and drain permission")]
    inv: Tracked<ObjectiveInvariant<Key, Shared, Counter>>,
}

#[allow(dead_code, reason = "only proofs inspect the change receipt")]
pub ghost struct Change {
    pub prior: AtomicPointsTo<usize>,
    pub next: AtomicPointsTo<usize>,
    pub before: ThreadView,
    pub previous: usize,
    pub written: usize,
    pub update: UpdateData,
}

pub type ResultOfChange = (Ghost<Change>, Tracked<Option<Token>>);

impl State {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.inv@.constant().0 == self.word.loc()
    }

    pub closed spec fn location(&self) -> CellId { self.word.loc() }
    pub closed spec fn ticket(&self) -> Loc { self.inv@.constant().1 }

    pub open spec fn changed(&self, c: Change, token: Option<Token>, after: ThreadView) -> bool {
        &&& c.prior.loc() == self.location()
        &&& c.update.success_order == Ordering::AcqRel
        &&& update_success(c.prior, c.next, c.before, after, c.previous, c.written, Ordering::AcqRel, c.update)
        &&& chain(c.prior.hist(), c.update.load_timestamp)
        &&& token.is_some() == (c.previous != CLOSED && c.written == CLOSED)
        &&& token matches Some(t) ==> t.id() == self.ticket()
    }

    #[inline]
    pub const fn new(initial: usize) -> Self {
        let (word, Tracked(pt), _, Ghost(tip)) = PAtomicWeakUsize::new(initial);
        let tracked (_, ticket) = GhostVarAuth::new(());
        let tracked remaining = if initial == CLOSED { None } else { Some(ticket) };
        let tracked inv = ObjectiveInvariant::new((word.loc(), ticket.id()), (pt, (Ghost(tip), remaining)), 0);
        State { word, inv: Tracked(inv) }
    }

    proof fn publish(tracked &self, tracked state: &mut Shared, c: Change, after: ThreadView) -> (tracked token: Option<Token>)
        requires
            Counter::inv(self.inv@.constant(), (c.prior, old(state).1)),
            c.next == old(state).0,
            c.update.success_order == Ordering::AcqRel,
            update_success(c.prior, c.next, c.before, after, c.previous, c.written, Ordering::AcqRel, c.update),
            c.previous == CLOSED ==> c.written == CLOSED,
        ensures
            Counter::inv(self.inv@.constant(), *final(state)),
            self.changed(c, token, after),
    {
        use_type_invariant(self);
        append(c.prior.hist(), state.1.0@, c.update.load_timestamp, c.written, c.update.store_message_view);
        state.1.0 = Ghost(c.update.load_timestamp + 1);
        if c.written == CLOSED && c.previous != CLOSED { Some(state.1.1.tracked_take()) } else { None }
    }

    #[inline]
    fn observe(&self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((value, sample): (usize, Ghost<(AtomicPointsTo<usize>, LoadData)>))
        requires order == Ordering::Acquire || order == Ordering::Relaxed,
        ensures
            sample@.0.loc() == self.location(), sample@.1.order == order,
            final(view)@.contains(old(view)@),
            order == Ordering::Acquire ==> load_acquire(sample@.0, old(view)@, final(view)@,
                value, sample@.1.timestamp, sample@.1.message_view),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (value, Ghost(load)) = self.word.load(order, Tracked(view), Tracked(&state.0));
            result = (value, Ghost((state.0, load)));
        });
        result
    }
}

} // verus!

verus! {

pub type Decision = (Ghost<Result<Change, (AtomicPointsTo<usize>, usize, nat)>>, Tracked<Option<Token>>);

pub open spec fn permitted(current: usize, retire: bool, follow: bool) -> bool {
    if retire { current & !CLOSED != 0 }
    else if follow { current != CLOSED && (current & !CLOSED) < CLOSED - 1 }
    else { current < CLOSED - 1 }
}

impl State {
    pub open spec fn decided(&self, retire: bool, follow: bool, result: Option<usize>,
        witness: Decision, after: ThreadView) -> bool {
        match witness.0@ {
            Ok(c) => {
                &&& self.changed(c, witness.1@, after)
                &&& c.update.weak == Some(true) && c.update.failure_order == Some(Ordering::Acquire)
                &&& result == Some(c.previous)
                &&& permitted(c.previous, retire, follow)
                &&& c.written == if retire { c.previous - 1 } else { c.previous + 1 }
                &&& c.written & CLOSED == c.previous & CLOSED
                &&& witness.1@.is_some() == (retire && c.previous == CLOSED | 1usize)
            },
            Err((pt, value, t)) => {
                &&& result.is_none() && witness.1@.is_none()
                &&& pt.loc() == self.location() && pt.hist().get_value(t) == Some(value)
                &&& after.contains(pt.hist().thread_view(t))
                &&& !permitted(value, retire, follow)
            },
        }
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    fn retry<const RETIRE: bool, const FOLLOW: bool>(&self, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((result, witness): (Option<usize>, Decision))
        ensures
            self.decided(RETIRE, FOLLOW, result, witness, final(view)@),
            final(view)@.contains(old(view)@),
    {
        let (mut current, Ghost(sample)) = self.observe(Ordering::Acquire, Tracked(&mut *view));
        let ghost mut seen = (sample.0, sample.1.timestamp);
        loop
            invariant
                seen.0.loc() == self.location(), seen.0.hist().get_value(seen.1) == Some(current),
                view@.contains(seen.0.hist().thread_view(seen.1)),
                view@.contains(old(view)@),
        {
            assert(CLOSED > 0) by(bit_vector);
            let allowed = if RETIRE { current & !CLOSED != 0 }
                else if FOLLOW { current != CLOSED && (current & !CLOSED) < CLOSED - 1 }
                else { current < CLOSED - 1 };
            if !allowed {
                return (None, (Ghost(Err((seen.0, current, seen.1))), Tracked(None)));
            }
            proof {
                bounds(current, RETIRE, FOLLOW);
                use_type_invariant(self);
            }
            let written = if RETIRE { current - 1 } else { current + 1 };
            let outcome;
            let ghost mut change = None;
            let tracked mut token = None;
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost prior = state.0;
                let ghost before = view@;
                let (cas, Ghost(update)) = self.word.compare_exchange_weak(
                    current, written, Ordering::AcqRel, Ordering::Acquire, Tracked(&mut *view), Tracked(&mut state.0),
                );
                outcome = cas;
                proof {
                    if cas.is_ok() {
                        let c = Change { prior, next: state.0, before, previous: current, written, update };
                        token = self.publish(&mut state, c, view@);
                        change = Some(c);
                    } else {
                        seen = (prior, update.load_timestamp);
                    }
                }
            });
            match outcome {
                Ok(_) => return (Some(current), (Ghost(Ok(change.unwrap())), Tracked(token))),
                Err(now) => current = now,
            }
        }
    }

    #[inline]
    fn seal(&self, Tracked(view): Tracked<&mut ViewSeen>) -> ((closed, witness): (bool, ResultOfChange))
        ensures
            self.changed(witness.0@, witness.1@, final(view)@), witness.0@.before == old(view)@,
            witness.0@.written == witness.0@.previous | CLOSED,
            closed == (witness.0@.previous == 0), closed == witness.1@.is_some(),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let previous;
        let ghost change;
        let ghost entry = view@;
        let tracked ticket;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost prior = state.0;
            let (value, Ghost(update)) = self.word.fetch_or(CLOSED, Ordering::AcqRel, Tracked(&mut *view), Tracked(&mut state.0));
            previous = value;
            proof {
                change = Change { prior, next: state.0, before: entry, previous: value, written: value | CLOSED, update };
                assert((value | CLOSED == CLOSED) == (value == 0 || value == CLOSED)) by(bit_vector);
                assert(value == CLOSED ==> (value | CLOSED) == CLOSED);
                assert(update_success(prior, state.0, entry, view@, value, value | CLOSED, Ordering::AcqRel, update));
                ticket = self.publish(&mut state, change, view@);
                assert(CLOSED > 0) by(bit_vector);
                assert(ticket.is_some() == (value == 0));
            }
        });
        (previous == 0, (Ghost(change), Tracked(ticket)))
    }
}

proof fn bounds(c: usize, retire: bool, follow: bool)
    requires permitted(c, retire, follow),
    ensures
        c != CLOSED,
        retire ==> c > 0 && (((c - 1) as usize) & CLOSED == c & CLOSED) &&
            (c - 1 == CLOSED <==> c == CLOSED | 1usize),
        !retire ==> c < usize::MAX && ((c + 1) as usize) & CLOSED == c & CLOSED && c + 1 != CLOSED,
{
    assert(c & !CLOSED != 0 ==> c != CLOSED && c > 0 && (((c - 1) as usize) & CLOSED == c & CLOSED)
        && (((c - 1) as usize) == CLOSED <==> c == CLOSED | 1usize)) by(bit_vector);
    assert((c < ((CLOSED - 1) as usize) || (c != CLOSED && (c & !CLOSED) < ((CLOSED - 1) as usize)))
        ==> c != CLOSED && c < !0usize && ((c + 1) as usize) & CLOSED == c & CLOSED && ((c + 1) as usize) != CLOSED) by(bit_vector);
}

} // verus!

#[verus_verify]
impl State {
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Decision
        ensures
            self.decided(RETIRE, FOLLOW, result, witness, final(view)@),
            final(view)@.contains(old(view)@),
    )]
    pub fn change<const RETIRE: bool, const FOLLOW: bool>(&self) -> Option<usize> {
        let (result, _witness) = verus_exec_expr! { self.retry::<RETIRE, FOLLOW>(Tracked(view)) };
        proof_with! { |= _witness }
        result
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: ResultOfChange
        ensures
            self.changed(witness.0@, witness.1@, final(view)@), witness.0@.before == old(view)@,
            witness.0@.written == witness.0@.previous | CLOSED,
            result == (witness.0@.previous == 0), result == witness.1@.is_some(),
            final(view)@.contains(old(view)@),
    )]
    pub fn close(&self) -> bool {
        let (closed, _witness) = verus_exec_expr! { self.seal(Tracked(view)) };
        proof_with! { |= _witness }
        closed
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Ghost<(AtomicPointsTo<usize>, LoadData)>
        requires order == Ordering::Acquire || order == Ordering::Relaxed,
        ensures
            witness@.0.loc() == self.location(), witness@.1.order == order,
            final(view)@.contains(old(view)@),
            order == Ordering::Acquire ==> load_acquire(witness@.0, old(view)@, final(view)@,
                result, witness@.1.timestamp, witness@.1.message_view),
    )]
    pub fn read(&self, order: Ordering) -> usize {
        let (value, _witness) = verus_exec_expr! { self.observe(order, Tracked(view)) };
        proof_with! { |= _witness }
        value
    }
}
