//! A closable count of entries, verified with Verus (see the README for what the proof assumes).

use super::closable_count_machine::*;
use super::padding::*;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::cell::invcell::InvCell;
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::predicate::Predicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use group_view_history;

/// The release view the count's read-modify-writes publish: none beyond their own, as the count carries no data.
proof fn no_release() -> (tracked release: ReleaseViewSeen) {
    ReleaseViewSeen::new()
}

/// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
/// count was open; [`leave`](Self::leave) takes entries off. Once closed it stays closed;
/// [`count`](Self::count) still reports the entries not yet left.
pub struct ClosableCount {
    atomic: CachePadded<PAtomicWeakI64>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<CountMachine::Instance>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    inv: Tracked<ObjectiveInvariant<K, V, Pred>>,
}

impl ClosableCount {
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0 == padded_inner(self.atomic).loc()
        &&& self.inv@.constant().1 == self.instance@.id()
    }

    pub(crate) closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The first timestamp of the atomic's history.
    closed spec fn first(&self) -> nat {
        self.inv@.constant().2
    }

    #[inline]
    pub(crate) fn new_proved() -> (count: Self)
        ensures
            count.wf(),
    {
        let (atomic, Tracked(pt), Tracked(_vs), Ghost(t0)) = PAtomicWeakI64::new(0);
        let tracked (Tracked(instance), Tracked(closed), Tracked(count), _, Tracked(log), _, _) =
            CountMachine::Instance::initialize();
        let ghost k: K = (atomic.loc(), instance.id(), t0);
        proof {
            assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t) <==> (t0 <= t && t <= t0) by {
                if t == t0 {
                }
            }
            assert(contiguous(pt.hist(), k.2, t0));
            assert(sign_monotone(pt.hist()));
            assert(log_ok(pt, log.value()));
        }
        let tracked inv = ObjectiveInvariant::<K, V, Pred>::new(k, (pt, (closed, (count, log))), 0);
        ClosableCount {
            atomic: CachePadded::new(atomic),
            instance: Tracked(instance),
            inv: Tracked(inv),
        }
    }

    /// Counts one entry in; `false` when closed, and that entry still counts. A caller whose view holds a
    /// proof that the count was closed gets `false`, because the read-modify-write reads the newest value.
    #[inline]
    pub(crate) fn enter_proved(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
        Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
    ) -> (entered: (bool, Tracked<CountMachine::entries>))
        requires
            self.wf(),
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
        ensures
            entered.1@.instance_id() == self.id(),
            entered.1@.count() == 1,
            seen is Some ==> !entered.0,
    {
        let tracked mut entry: Option<CountMachine::entries> = None;
        let before: i64;
        let tracked rel = no_release();
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (closed, (mut count, log))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            // Assumption: fewer than 2^63 entries are in at once.
            proof { assume(count.value() < MAX_COUNT); }
            let (b, Tracked(_acq), Ghost(up)) = atomic.fetch_add_wrapping(
                1,
                Ordering::AcqRel,
                Tracked(vs),
                Tracked(rel),
                Tracked(&mut pt),
            );
            before = b;
            proof {
                assert(old_pt.hist().contains_timestamp(up.load_timestamp));
                assert(!old_pt.hist().contains_timestamp(up.load_timestamp + 1));
                assert(up.load_timestamp == tm);
                assert(b as int == encode(closed.value(), count.value()));
                if let Some(sw) = seen {
                    self.instance.borrow().witness_logged(sw.0, sw.1, &log, w.tracked_unwrap());
                    lemma_logged_means_closed(old_pt, log.value(), self.first(), tm, sw);
                    assert(b < 0);
                }
                let tracked e = self.instance.borrow().enter(&mut count);
                entry = Some(e);
                assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_add(b, 1));
                assert(pt.hist().value((tm + 1) as nat) as int == b as int + 1);
                assert(pt.hist().value((tm + 1) as nat) as int == encode(closed.value(), count.value()));
                lemma_extend(
                    old_pt.hist(),
                    pt.hist(),
                    self.first(),
                    tm,
                    pt.hist().value((tm + 1) as nat),
                    up.store_message_view,
                );
                lemma_log_kept(old_pt, pt, log.value());
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        (before >= 0, Tracked(entry.tracked_unwrap()))
    }

    /// Takes off the entries the `held` tokens stand for. Returns the value before, for the caller's
    /// debug check, and a receipt for the entries left, which only a leave makes.
    #[inline]
    pub(crate) fn leave_proved(
        &self,
        entries: u64,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(held): Tracked<CountMachine::entries>,
    ) -> (left: (i64, Tracked<CountMachine::left>))
        requires
            self.wf(),
            held.instance_id() == self.id(),
            held.count() == entries,
        ensures
            left.1@.instance_id() == self.id(),
            left.1@.count() == entries,
    {
        if entries == 0 {
            let tracked receipt = self.instance.borrow().no_left();
            return (0, Tracked(receipt));
        }
        let tracked mut receipt: Option<CountMachine::left> = None;
        let before: i64;
        let tracked rel = no_release();
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (closed, (mut count, log))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            proof { self.instance.borrow().count_covers(held.count(), &count, &held); }
            let (b, Tracked(_acq), Ghost(up)) = atomic.fetch_sub_wrapping(
                entries as i64,
                Ordering::AcqRel,
                Tracked(vs),
                Tracked(rel),
                Tracked(&mut pt),
            );
            before = b;
            proof {
                assert(old_pt.hist().contains_timestamp(up.load_timestamp));
                assert(!old_pt.hist().contains_timestamp(up.load_timestamp + 1));
                assert(up.load_timestamp == tm);
                assert(b as int == encode(closed.value(), count.value()));
                assert(entries as i64 as int == entries as int);
                let tracked r = self.instance.borrow().leave(held.count(), &mut count, held);
                receipt = Some(r);
                assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_sub(b, entries as i64));
                assert(pt.hist().value((tm + 1) as nat) as int == b as int - entries);
                assert(pt.hist().value((tm + 1) as nat) as int == encode(closed.value(), count.value()));
                lemma_extend(
                    old_pt.hist(),
                    pt.hist(),
                    self.first(),
                    tm,
                    pt.hist().value((tm + 1) as nat),
                    up.store_message_view,
                );
                lemma_log_kept(old_pt, pt, log.value());
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        (before, Tracked(receipt.tracked_unwrap()))
    }

    /// Closes the count whatever has entered. Returns a proof that the count was closed, with the timestamp
    /// and the caller's view then: a thread whose view has reached it reads closed.
    #[inline]
    pub(crate) fn close_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (closed: (Ghost<(nat, ThreadView)>, Tracked<CountMachine::closed_at>))
        requires
            self.wf(),
        ensures
            closed.1@.instance_id() == self.id(),
            closed.1@.element() == closed.0@,
            final(vs)@ == closed.0@.1,
    {
        let tracked mut witness: Option<CountMachine::closed_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let tracked rel = no_release();
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (mut closed, (count, mut log))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            #[allow(unused_variables, reason = "read by the proof only")]
            let (b, Tracked(_acq), Ghost(up)) = atomic.fetch_or(
                CLOSED,
                Ordering::SeqCst,
                Tracked(vs),
                Tracked(rel),
                Tracked(&mut pt),
            );
            proof {
                assert(old_pt.hist().contains_timestamp(up.load_timestamp));
                assert(!old_pt.hist().contains_timestamp(up.load_timestamp + 1));
                assert(up.load_timestamp == tm);
                lemma_or_closed(b);
                self.instance.borrow().close(&mut closed);
                lemma_extend(
                    old_pt.hist(),
                    pt.hist(),
                    self.first(),
                    tm,
                    pt.hist().value((tm + 1) as nat),
                    up.store_message_view,
                );
                lemma_log_kept(old_pt, pt, log.value());
                wt = ((tm + 1) as nat, vs@);
                let tracked w = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                witness = Some(w);
                assert(log_ok(pt, log.value()));
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        (Ghost(wt), Tracked(witness.tracked_unwrap()))
    }

    /// A `true` closed the count and returns a proof of it. The state at its point in the modification order was
    /// open and empty. It never closes while `held` stands for an entry that is in, or when `seen` is a proof that the
    /// count was closed. A `false` says only that some visible value was not zero.
    #[allow(clippy::type_complexity, reason = "the result carries the proof pieces of the specification")]
    #[inline]
    pub(crate) fn close_if_empty_proved(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(held): Tracked<Option<&CountMachine::entries>>,
        Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
        Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
    ) -> (closed: (
        bool,
        Tracked<Option<CountMachine::closed_at>>,
        Ghost<(bool, nat)>,
        Ghost<(nat, ThreadView)>,
    ))
        requires
            self.wf(),
            held is Some ==> held->0.instance_id() == self.id(),
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
        ensures
            closed.0 ==> closed.2@ == (false, 0nat),
            closed.0 ==> closed.1@ is Some && closed.1@->0.instance_id() == self.id()
                && closed.1@->0.element() == closed.3@ && final(vs)@ == closed.3@.1,
            held is Some && held->0.count() > 0 ==> !closed.0,
            seen is Some ==> !closed.0,
    {
        let tracked mut witness: Option<CountMachine::closed_at> = None;
        let ghost mut before: (bool, nat) = (true, 0);
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let tracked rel = no_release();
        let ok: Result<i64, i64>;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (mut closed, (count, mut log))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            proof {
                if let Some(h) = held {
                    self.instance.borrow().count_covers(h.count(), &count, h);
                }
                if let Some(sw) = seen {
                    self.instance.borrow().witness_logged(sw.0, sw.1, &log, w.tracked_unwrap());
                    lemma_logged_means_closed(old_pt, log.value(), self.first(), tm, sw);
                }
            }
            let (res, Tracked(_acq), Ghost(up)) = atomic.compare_exchange(
                0,
                CLOSED,
                Ordering::SeqCst,
                Ordering::SeqCst,
                Tracked(vs),
                Tracked(rel),
                Tracked(&mut pt),
            );
            ok = res;
            proof {
                if res is Ok {
                    assert(old_pt.hist().contains_timestamp(up.load_timestamp));
                    assert(!old_pt.hist().contains_timestamp(up.load_timestamp + 1));
                    assert(up.load_timestamp == tm);
                    assert(encode(closed.value(), count.value()) == 0);
                    before = (closed.value(), count.value());
                    self.instance.borrow().close_if_empty(&mut closed, &count);
                    assert(pt.hist().value((tm + 1) as nat) == CLOSED);
                    assert(pt.hist().value((tm + 1) as nat) as int == encode(closed.value(), count.value()));
                    lemma_extend(
                        old_pt.hist(),
                        pt.hist(),
                        self.first(),
                        tm,
                        pt.hist().value((tm + 1) as nat),
                        up.store_message_view,
                    );
                    lemma_log_kept(old_pt, pt, log.value());
                    wt = ((tm + 1) as nat, vs@);
                    let tracked nw = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                    witness = Some(nw);
                    let ghost tn = (tm + 1) as nat;
                    assert(contiguous(pt.hist(), self.first(), tn) && pt.hist().value(tn) as int == encode(closed.value(), count.value()));
                    lemma_inv_intro(self.inv@.constant(), &pt, &closed, &count, &log, tn);
                } else {
                    assert(pt == old_pt);
                    assert(Pred::inv(self.inv@.constant(), (pt, (closed, (count, log)))));
                }
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        (ok.is_ok(), Tracked(witness), Ghost(before), Ghost(wt))
    }

    /// A `true` returns a proof that the count was closed, with the caller's view then. A caller whose view has
    /// reached a proof that the count was closed gets `true`.
    #[inline]
    pub(crate) fn is_closed_proved(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
        Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
    ) -> (closed: (bool, Ghost<(nat, ThreadView)>, Tracked<Option<CountMachine::closed_at>>))
        requires
            self.wf(),
            seen is Some ==> {
                &&& w is Some
                &&& w->0.instance_id() == self.id()
                &&& w->0.element() == seen->0
                &&& old(vs)@.contains(seen.unwrap().1)
            },
        ensures
            seen is Some ==> closed.0,
            closed.0 ==> closed.2@ is Some && closed.2@->0.instance_id() == self.id()
                && closed.2@->0.element() == closed.1@ && final(vs)@ == closed.1@.1,
    {
        let tracked mut out: Option<CountMachine::closed_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (pt, (closed, (count, mut log))) = g;
            let ghost old_vs = vs@;
            proof {
                if let Some(s) = seen {
                    self.instance.borrow().witness_logged(s.0, s.1, &log, w.tracked_unwrap());
                    pt.get_timestamp_monotonic(old_vs, s.1);
                }
            }
            let (x, Tracked(_acq), Ghost(ld)) = atomic.load(
                Ordering::Acquire,
                Tracked(vs),
                Tracked(&pt),
            );
            v = x;
            proof {
                if let Some(s) = seen {
                    assert(pt.hist().contains_timestamp(s.0));
                    assert(pt.hist().value(s.0) < 0);
                    assert(s.0 <= ld.timestamp);
                    assert(pt.hist().value(ld.timestamp) < 0);
                }
                if x < 0 {
                    wt = (ld.timestamp, vs@);
                    let tracked nw = self.instance.borrow().record_closed(ld.timestamp, vs@, &mut log);
                    out = Some(nw);
                }
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        (v < 0, Ghost(wt), Tracked(out))
    }

    /// The entries not yet left, with the closed bit masked off, so below 2^63. A closed reading returns a proof
    /// that the count was closed, with the caller's view then.
    #[allow(clippy::type_complexity, reason = "the result carries the proof pieces of the specification")]
    #[inline]
    pub(crate) fn count_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (count: (u64, bool, Ghost<(nat, ThreadView)>, Tracked<Option<CountMachine::closed_at>>))
        requires
            self.wf(),
        ensures
            count.0 <= MAX_COUNT,
            count.1 ==> count.3@ is Some && count.3@->0.instance_id() == self.id()
                && count.3@->0.element() == count.2@ && final(vs)@ == count.2@.1,
    {
        let tracked mut out: Option<CountMachine::closed_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (pt, (closed, (count, mut log))) = g;
            let (x, Tracked(_acq), Ghost(ld)) = atomic.load(
                Ordering::SeqCst,
                Tracked(vs),
                Tracked(&pt),
            );
            v = x;
            proof {
                if x < 0 {
                    wt = (ld.timestamp, vs@);
                    let tracked nw = self.instance.borrow().record_closed(ld.timestamp, vs@, &mut log);
                    out = Some(nw);
                }
            }
            proof { g = (pt, (closed, (count, log))); }
        });
        let masked = (v & i64::MAX) as u64;
        proof {
            assert((v & i64::MAX) >= 0) by (bit_vector);
        }
        (masked, v < 0, Ghost(wt), Tracked(out))
    }

    pub(crate) proof fn no_entries(tracked &self) -> (tracked entries: CountMachine::entries)
        ensures
            entries.instance_id() == self.id(),
            entries.count() == 0,
    {
        self.instance.borrow().no_entries()
    }
}

/// The entries a [`Leaving`] holds, with the tokens that stand for them.
pub(crate) struct HeldEntries {
    pub n: u64,
    pub tokens: Tracked<CountMachine::entries>,
}

#[allow(dead_code, reason = "read only by the proofs")]
pub(crate) struct HeldPred {
    pub id: InstanceId,
}

impl Predicate<HeldEntries> for HeldPred {
    closed spec fn predicate(&self, held: HeldEntries) -> bool {
        &&& held.tokens@.instance_id() == self.id
        &&& held.tokens@.count() == held.n
    }
}

/// Leaves a [`ClosableCount`] for the entries it holds, once, when dropped: also when the holder unwinds. Add
/// entries as they are taken, so a panic in between still leaves them. It belongs to one thread (it is not `Sync`).
pub struct Leaving<'a> {
    count: &'a ClosableCount,
    held: InvCell<HeldEntries, HeldPred>,
}

impl<'a> Leaving<'a> {
    pub(crate) closed spec fn id(&self) -> InstanceId {
        self.count.id()
    }

    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.count.wf()
        &&& self.held.predicate() == HeldPred { id: self.count.id() }
    }

    #[inline]
    pub(crate) fn new_proved(count: &'a ClosableCount) -> (leaving: Self)
        requires
            count.wf(),
        ensures
            leaving.wf(),
            leaving.id() == count.id(),
    {
        let tracked none = count.instance.borrow().no_entries();
        let held = InvCell::new(
            HeldEntries { n: 0, tokens: Tracked(none) },
            Ghost(HeldPred { id: count.id() }),
        );
        Leaving { count, held }
    }

    /// Holds `entries` more, with the tokens that stand for them.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn add_proved(&self, entries: u64, Tracked(more): Tracked<CountMachine::entries>)
        requires
            self.wf(),
            more.instance_id() == self.id(),
            more.count() == entries,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(mut tokens) } = old;
        proof {
            tokens.join(more);
            self.count.instance.borrow().entries_bounded(tokens.count(), &tokens);
        }
        self.held.set(HeldEntries { n: n + entries, tokens: Tracked(tokens) });
    }

    #[inline]
    pub(crate) fn held_proved(&self) -> (entries: u64)
        requires
            self.wf(),
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let entries = old.n;
        self.held.set(old);
        entries
    }

    /// Leaves exactly the entries held, with their tokens, and holds none. Returns the entries left and
    /// the count's value before, for the caller's debug check, with the receipt for them.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn leave_now_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (left: (u64, i64, Tracked<CountMachine::left>))
        requires
            self.wf(),
        ensures
            left.2@.instance_id() == self.id(),
            left.2@.count() == left.0,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(tokens) } = old;
        let (before, receipt) = self.count.leave_proved(n, Tracked(vs), Tracked(tokens));
        (n, before, receipt)
    }

    /// Holds none and hands the entries held, with their tokens, to the caller: they are not left.
    #[inline]
    #[allow(
        non_shorthand_field_patterns,
        reason = "the verus macro writes struct patterns out in full"
    )]
    pub(crate) fn keep_proved(&self) -> (kept: (u64, Tracked<CountMachine::entries>))
        requires
            self.wf(),
        ensures
            kept.1@.instance_id() == self.id(),
            kept.1@.count() == kept.0,
    {
        let tracked none = self.count.instance.borrow().no_entries();
        let old = self.held.replace(HeldEntries { n: 0, tokens: Tracked(none) });
        let HeldEntries { n, tokens: Tracked(tokens) } = old;
        (n, Tracked(tokens))
    }
}

} // verus!

/// Debug check that `entries` were in the count (whose value was `before`) when they left.
#[inline]
fn check_left(before: i64, entries: u64) {
    debug_assert!(
        (before & i64::MAX) as u64 >= entries,
        "left more entries than entered"
    );
}

impl ClosableCount {
    /// Creates an open count of zero.
    pub fn new() -> Self {
        Self::new_proved()
    }

    /// Counts one entry in. `false` when the count is closed; that entry is not undone.
    #[inline]
    pub fn enter(&self) -> bool {
        self.enter_proved(
            Tracked::assume_new(),
            Ghost::assume_new(),
            Tracked::assume_new(),
        )
        .0
    }

    /// Takes `entries` off the count: at most the entries in.
    #[inline]
    pub fn leave(&self, entries: u64) {
        // Caller rule: it leaves at most what it entered, which this debug check tests. The proof takes the entries'
        // tokens from the caller; a caller outside the proof has none, so it gets them here.
        let held = Tracked::<CountMachine::entries>::assume_new();
        let (before, _) = self.leave_proved(entries, Tracked::assume_new(), held);
        check_left(before, entries);
    }

    /// Closes the count whatever has entered.
    pub fn close(&self) {
        let _ = self.close_proved(Tracked::assume_new());
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    pub fn close_if_empty(&self) -> bool {
        self.close_if_empty_proved(
            Tracked::assume_new(),
            Tracked::assume_new(),
            Ghost::assume_new(),
            Tracked::assume_new(),
        )
        .0
    }

    /// Whether the count is closed.
    #[inline]
    pub fn is_closed(&self) -> bool {
        self.is_closed_proved(
            Tracked::assume_new(),
            Ghost::assume_new(),
            Tracked::assume_new(),
        )
        .0
    }

    /// The entries not yet left, whether or not the count is closed.
    #[inline]
    pub fn count(&self) -> u64 {
        self.count_proved(Tracked::assume_new()).0
    }
}

impl Default for ClosableCount {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> Leaving<'a> {
    /// Holds no entries yet.
    pub fn new(count: &'a ClosableCount) -> Self {
        Self::new_proved(count)
    }

    /// Holds `entries` more.
    #[inline]
    pub fn add(&self, entries: u64) {
        // Caller rule: it adds only entries it entered, once each. The proof takes the entries' tokens from the
        // caller; a caller outside the proof has none, so it gets them here.
        let more = Tracked::<CountMachine::entries>::assume_new();
        self.add_proved(entries, more);
    }

    /// The entries held and not yet left.
    #[inline]
    pub fn held(&self) -> u64 {
        self.held_proved()
    }

    /// Leaves the held entries now and holds none, so the drop leaves nothing more.
    #[inline]
    pub fn leave_now(&self) {
        let (entries, before, _) = self.leave_now_proved(Tracked::assume_new());
        check_left(before, entries);
    }

    /// Holds none: the held entries stay in the count.
    #[inline]
    pub fn keep(&self) {
        let _ = self.keep_proved();
    }
}

impl Drop for Leaving<'_> {
    // Assumption: the compiler runs this exactly once, also when the holder unwinds.
    fn drop(&mut self) {
        self.leave_now();
    }
}
