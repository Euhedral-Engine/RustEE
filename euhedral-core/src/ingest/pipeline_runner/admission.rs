// verus: proven
//! Entry trades a unit of free capacity for the right to finish a chain.

use super::cancellation::Cancellation;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{Event, sequenced_before};
use euhedral_weak_memory::atomic_weak::std_bool::AtomicBool;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;

verus! {

broadcast use group_view_history;

pub(super) const CLOSED: u64 = 0x8000_0000_0000_0000;
pub(super) struct Units(nat);

impl ResourceAlgebra for Units {
    closed spec fn valid(self) -> bool { self.0 < CLOSED }
    closed spec fn op(a: Self, b: Self) -> Self { Units(a.0 + b.0) }
    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}

pub(super) type Credit = Resource<Units>;
type Balance = (Credit, Credit);
type Key = (CellId, Loc, Loc, nat);
type State = (AtomicPointsTo<u64>, (Ghost<nat>, Balance));
struct Protocol;

pub(super) open spec fn count(word: u64) -> nat {
    if word >= CLOSED { (word - CLOSED) as nat } else { word as nat }
}

spec fn ordered(h: AtomicHistory<u64>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) && h.value(t) >= CLOSED
        ==> h.value(last) >= CLOSED
}

impl InvariantPredicate<Key, State> for Protocol {
    closed spec fn inv(k: Key, s: State) -> bool {
        let h = s.0.hist();
        let t = s.1.0@;
        let b = s.1.1;
        let n = count(h.value(t));
        &&& s.0.loc() == k.0
        &&& ordered(h, k.3, t)
        &&& b.0.loc() == k.1
        &&& b.1.loc() == k.2
        &&& b.0.value().0 == n
        &&& b.1.value().0 + n == CLOSED - 1
    }
}

proof fn append(h: AtomicHistory<u64>, first: nat, last: nat, t: nat, v: u64, m: ThreadView)
    requires
        ordered(h, first, last), h.contains_timestamp(t), !h.contains_timestamp(t + 1),
        h.value(t) >= CLOSED ==> v >= CLOSED,
    ensures ordered(h.insert(t + 1, v, m), first, t + 1), t == last,
{
    let next = h.insert(t + 1, v, m);
    assert(last == t);
    assert forall|u: nat| #[trigger] next.contains_timestamp(u) && next.value(u) >= CLOSED
        implies next.value(t + 1) >= CLOSED by {
        if u != t + 1 {
            assert(h.contains_timestamp(u));
            assert(h.value(u) == next.value(u));
        }
    }
    assert forall|u: nat| #[trigger] next.contains_timestamp(u) <==> first <= u <= t + 1 by {
        assert(next.contains_timestamp(u) == (h.contains_timestamp(u) || u == t + 1));
    }
}

proof fn trade(tracked held: Credit, tracked free: Credit, tracked input: Credit)
    -> (tracked out: (Credit, Credit, Credit))
    requires
        held.loc() == input.loc(), input.value().0 == 1,
        held.value().0 + free.value().0 == CLOSED - 1,
    ensures
        held.value().0 < CLOSED - 1,
        out.0.loc() == held.loc(), out.0.value().0 == held.value().0 + 1,
        out.1.loc() == free.loc(), out.1.value().0 + 1 == free.value().0,
        out.2.loc() == free.loc(), out.2.value().0 == 1,
{
    let tracked joined = held.join(input);
    joined.validate();
    let tracked (remaining, unit) = free.split(Units((free.value().0 - 1) as nat), Units(1));
    (joined, remaining, unit)
}

pub(super) struct Admission {
    word: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased accounting")]
    inv: Tracked<ObjectiveInvariant<Key, State, Protocol>>,
}

impl Admission {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool { self.inv@.constant().0 == self.word.loc() }

    pub(super) closed spec fn capacity(&self, c: Credit, n: nat) -> bool {
        c.loc() == self.inv@.constant().1 && c.value().0 == n
    }

    pub(super) closed spec fn active(&self, c: Credit) -> bool {
        c.loc() == self.inv@.constant().2 && c.value().0 == 1
    }

    pub(super) proof fn split_capacity(&self, tracked available: Credit, n: nat)
        -> (tracked out: (Credit, Credit))
        requires n > 0, self.capacity(available, n),
        ensures self.capacity(out.0, 1), self.capacity(out.1, (n - 1) as nat),
    {
        available.split(Units(1), Units((n - 1) as nat))
    }

    pub(super) fn new() -> (out: (Self, Tracked<Credit>))
        ensures out.0.capacity(out.1@, (CLOSED - 1) as nat),
    {
        let (word, Tracked(points), _, Ghost(first)) = PAtomicWeakU64::new(0);
        let tracked all = Resource::alloc(Units((CLOSED - 1) as nat));
        let tracked (free, held) = all.split(all.value(), Units(0));
        let tracked rights = Resource::alloc(Units((CLOSED - 1) as nat));
        let ghost key = (word.loc(), held.loc(), rights.loc(), first);
        let tracked initial = (points, (Ghost(first), (held, rights)));
        proof {
            let h = points.hist();
            assert forall|t: nat| #[trigger] h.contains_timestamp(t) <==> t == first by {
                assert(h.contains_timestamp(first));
            }
            assert(Protocol::inv(key, initial));
        }
        let tracked inv = ObjectiveInvariant::<_, _, Protocol>::new(key, initial, 0);
        (Self { word, inv: Tracked(inv) }, Tracked(free))
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn try_enter(&self, Tracked(input): Tracked<Credit>,
        Tracked(view): Tracked<&mut ViewSeen>) -> (out: (bool, Tracked<Credit>, Ghost<u64>))
        requires self.capacity(input, 1),
        ensures final(view)@.contains(old(view)@),
            out.0 == (out.2@ < CLOSED),
            out.0 ==> self.active(out.1@) && out.2@ < CLOSED - 1,
            !out.0 ==> out.1@ == input,
    {
        proof { use_type_invariant(self); }
        let tracked mut space = input;
        let mut current;
        open_atomic_invariant!(self.inv.borrow().inner() => inner => {
            let (v, _) = self.word.load(Ordering::Acquire, Tracked(&mut *view), Tracked(&inner.0));
            current = v;
        });
        loop
            invariant self.linked(), view@.contains(old(view)@), self.capacity(space, 1), space == input,
        {
            if current >= CLOSED { return (false, Tracked(space), Ghost(current)); }
            let next = current + 1;
            let result;
            let tracked credit;
            open_atomic_invariant!(self.inv.borrow().inner() => inner => {
                let tracked (mut points, (last, b)) = inner;
                let ghost h = points.hist();
                let ghost key = self.inv@.constant();
                let (observed, Ghost(update)) = self.word.compare_exchange_weak(
                    current, next, Ordering::AcqRel, Ordering::Acquire,
                    Tracked(&mut *view), Tracked(&mut points),
                );
                result = observed;
                proof {
                    if result.is_ok() {
                        let t = update.load_timestamp;
                        assert(h.get(t) == Some((current, update.load_message_view)));
                        assert(h.value(t) == current);
                        append(h, key.3, last@, t, next, update.store_message_view);
                        let tracked (held, remaining, unit) = trade(b.0, b.1, space);
                        credit = unit;
                        inner = (points, (Ghost(t+1), (held, remaining)));
                    } else {
                        credit = space;
                        inner = (points, (last, b));
                    }
                    assert(Protocol::inv(key, inner));
                }
            });
            if result.is_ok() { return (true, Tracked(credit), Ghost(current)); }
            proof { space = credit; }
            current = result.unwrap_err();
        }
    }

    #[inline]
    pub(super) fn reserve(&self, Tracked(input): Tracked<Credit>,
        Tracked(view): Tracked<&mut ViewSeen>) -> (out: ((), Tracked<Credit>, Ghost<u64>))
        requires self.capacity(input, 1),
        ensures final(view)@.contains(old(view)@), self.active(out.1@), count(out.2@) < CLOSED - 1,
    {
        proof { use_type_invariant(self); }
        let tracked credit;
        let ghost prior;
        open_atomic_invariant!(self.inv.borrow().inner() => inner => {
            let tracked (mut points, (last, b)) = inner;
            let ghost h = points.hist();
            let ghost key = self.inv@.constant();
            let (_v, Ghost(update)) = self.word.fetch_add_wrapping(1, Ordering::AcqRel,
                Tracked(&mut *view), Tracked(&mut points));
            proof { prior = _v; }
            proof {
                let t = update.load_timestamp;
                assert(h.get(t) == Some((prior, update.load_message_view)));
                assert(h.value(t) == prior);
                assert(t == last@);
                let tracked (held, remaining, unit) = trade(b.0, b.1, input);
                credit = unit;
                append(h, key.3, last@, t, (prior + 1) as u64, update.store_message_view);
                inner = (points, (Ghost(t+1), (held, remaining)));
                assert(Protocol::inv(key, inner));
            }
        });
        ((), Tracked(credit), Ghost(prior))
    }

    #[inline]
    pub(super) fn finish(&self, Tracked(input): Tracked<Credit>,
        Tracked(view): Tracked<&mut ViewSeen>) -> (out: (bool, Tracked<Credit>, Ghost<u64>))
        requires self.active(input),
        ensures final(view)@.contains(old(view)@), self.capacity(out.1@, 1), count(out.2@) > 0, out.0 == (out.2@ == CLOSED + 1),
    {
        proof { use_type_invariant(self); }
        let tracked credit;
        let prior;
        open_atomic_invariant!(self.inv.borrow().inner() => inner => {
            let tracked (mut points, (last, b)) = inner;
            let ghost h = points.hist();
            let ghost key = self.inv@.constant();
            let (v, Ghost(update)) = self.word.fetch_sub_wrapping(1, Ordering::AcqRel,
                Tracked(&mut *view), Tracked(&mut points));
            prior = v;
            proof {
                let t = update.load_timestamp;
                assert(h.get(t) == Some((prior, update.load_message_view)));
                assert(h.value(t) == prior);
                assert(t == last@);
                let tracked (remaining, held, unit) = trade(b.1, b.0, input);
                credit = unit;
                append(h, key.3, last@, t, (prior - 1) as u64, update.store_message_view);
                inner = (points, (Ghost(t+1), (held, remaining)));
                assert(Protocol::inv(key, inner));
            }
        });
        (prior == CLOSED + 1, Tracked(credit), Ghost(prior))
    }

    #[inline]
    pub(super) fn close(&self, Tracked(held): Tracked<Option<&Credit>>,
        Tracked(view): Tracked<&mut ViewSeen>) -> (out: (bool, Ghost<u64>))
        requires held matches Some(c) ==> self.active(*c),
        ensures final(view)@.contains(old(view)@), out.0 == (count(out.1@) == 0), held.is_some() ==> !out.0,
    {
        proof { use_type_invariant(self); }

        let prior;
        open_atomic_invariant!(self.inv.borrow().inner() => inner => {
            let tracked (mut points, (last, mut b)) = inner;
            let ghost h = points.hist();
            let ghost key = self.inv@.constant();
            let (v, Ghost(update)) = self.word.fetch_or(CLOSED, Ordering::AcqRel,
                Tracked(&mut *view), Tracked(&mut points));
            prior = v;
            proof {
                let t = update.load_timestamp;
                assert(h.get(t) == Some((prior, update.load_message_view)));
                assert(h.value(t) == prior);
                assert(t == last@);
                if let Some(entry) = held {
                    b.1.validate_2(entry);
                    assert(count(prior) > 0);
                }
                assert(prior | CLOSED == if prior < CLOSED { (prior + CLOSED) as u64 } else { prior }) by(bit_vector);

                append(h, key.3, last@, t, prior | CLOSED, update.store_message_view);
                inner = (points, (Ghost(t+1), b));
                assert(Protocol::inv(key, inner));
            }
        });
        (prior == 0 || prior == CLOSED, Ghost(prior))
    }

    #[inline]
    pub(super) fn graceful(&self, end: impl FnOnce()) -> (out: (bool, Ghost<u64>))
        requires end.requires(()),
        ensures out.0 == (count(out.1@) == 0), out.0 ==> end.ensures((), ()),
    {
        let (empty, word) = self.close(Tracked(None), Tracked(&mut ViewSeen::new()));
        if empty { end(); }
        (empty, word)
    }
}

} // verus!

#[verus_verify]
impl Admission {
    #[inline]
    #[verus_spec(
        with Tracked(entry): Tracked<Credit>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Credit>, Ghost<u64>, Ghost<Credit>)
        requires self.active(entry), end.requires(()),
        ensures out.2@ == entry, self.capacity(out.0@, 1), count(out.1@) > 0, final(view)@.contains(old(view)@),
            out.1@ == CLOSED + 1 ==> end.ensures((), ()),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the erased return requires a tail expression"
    )]
    pub(super) fn chain_finished(&self, end: impl FnOnce()) {
        let (last, _space, _word) = self.finish(
            verus_exec_expr! { Tracked(entry) },
            verus_exec_expr! { Tracked(view) },
        );
        if last {
            end();
        }
        proof_with! { |= (_space, _word, Ghost(entry)) }
        ()
    }

    #[verus_spec(result =>
        with Tracked(space): Tracked<Credit>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<Credit>, Ghost<u64>, Ghost<(Event, nat)>, Ghost<(Event, nat)>)
        requires
            self.capacity(space, 1), kill.requires((switch, true, Ordering::SeqCst)), close.requires(()),
            ready.known(old(view)@), cancel.requires(()),
        ensures
            self.capacity(out.0@, 1), final(view)@.contains(old(view)@),
            kill.ensures((switch, true, Ordering::SeqCst), ()),
            ready.published(out.2@.0, out.2@.1), ready.observed(out.3@.0, out.3@.1, true),
            sequenced_before(out.2@.0, out.3@.0),
            close.ensures((), result.0), cancel.ensures((), result.1),
            result.2 == (out.1@ == CLOSED + 1),
    )]
    pub(super) fn cancel<E>(
        &self,
        switch: &AtomicBool,
        kill: impl FnOnce(&AtomicBool, bool, Ordering),
        close: impl FnOnce() -> Result<(), E>,
        ready: &Cancellation,
        cancel: impl FnOnce() -> Result<(), E>,
    ) -> (Result<(), E>, Result<(), E>, bool) {
        kill(switch, true, Ordering::SeqCst);
        let (_, _reservation, _) = self.reserve(
            verus_exec_expr! { Tracked(space) },
            verus_exec_expr! { Tracked(&mut *view) },
        );
        let (_empty, _) = self.close(
            verus_exec_expr! { Tracked(Some(_reservation.borrow())) },
            verus_exec_expr! { Tracked(&mut *view) },
        );
        proof! { ready.known_later(old(view)@, view@); }
        proof! { assert(!_empty); }
        let closed = close();
        let mut order = LocalOrder::begin();
        let (_published, (enabled, _observed, _)) =
            ready.publish_and_check(&mut order, verus_exec_expr! { Tracked(&mut *view) });
        let cancelled = if enabled { cancel() } else { Ok(()) };
        let (last, _free, _word) = self.finish(_reservation, verus_exec_expr! { Tracked(view) });
        proof_with! { |= (_free, _word, _published, _observed) }
        (closed, cancelled, last)
    }
}
