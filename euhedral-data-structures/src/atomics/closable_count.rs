//! A closable count of entries, verified with Verus (see the README for what the proof assumes).

use super::padding::*;
use super::verus::closable_count::*;
use super::verus::padding::*;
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

// The proved methods are public where Verus builds the crate, so verified callers in other crates can use them, and
// crate-private in the plain build, whose public API they would otherwise change.
macro_rules! closable_count {
    ($($vis:tt)*) => {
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
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    authority: Tracked<ObjectiveInvariant<InstanceId, CountMachine::authority, AuthorityPred>>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    issuer: Tracked<ObjectiveInvariant<InstanceId, CountMachine::right_issuer, IssuerPred>>,
}

impl ClosableCount {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0 == padded_inner(self.atomic).loc()
        &&& self.inv@.constant().1 == self.instance@.id()
        &&& self.authority@.constant() == self.instance@.id()
        &&& self.issuer@.constant() == self.instance@.id()
        &&& self.inv@.namespace() != self.authority@.namespace()
        &&& self.inv@.namespace() != self.issuer@.namespace()
        &&& self.authority@.namespace() != self.issuer@.namespace()
    }

    /// The namespace of the count's invariant, the only one its proved calls other than `close_proved` and
    /// `close_if_empty_right` open.
    $($vis)* closed spec fn count_ns(&self) -> int {
        self.inv@.namespace()
    }

    /// The namespace of the invariant that keeps the count's authority to close.
    $($vis)* closed spec fn authority_ns(&self) -> int {
        self.authority@.namespace()
    }

    /// The namespace of the invariant that keeps the count's authority to issue rights to close if empty.
    $($vis)* closed spec fn issuer_ns(&self) -> int {
        self.issuer@.namespace()
    }

    $($vis)* closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The first timestamp of the atomic's history.
    closed spec fn first(&self) -> nat {
        self.inv@.constant().2
    }

    /// An open count of zero whose three invariants are in the namespaces given.
    #[inline]
    $($vis)* fn new_proved(
        Ghost(count_ns): Ghost<int>,
        Ghost(authority_ns): Ghost<int>,
        Ghost(issuer_ns): Ghost<int>,
    ) -> (count: Self)
        requires
            count_ns != authority_ns,
            count_ns != issuer_ns,
            authority_ns != issuer_ns,
        ensures
            count.wf(),
            count.count_ns() == count_ns,
            count.authority_ns() == authority_ns,
            count.issuer_ns() == issuer_ns,
    {
        let (atomic, Tracked(pt), Tracked(_vs), Ghost(t0)) = PAtomicWeakI64::new(0);
        let tracked (
            Tracked(instance),
            Tracked(closed),
            Tracked(count),
            _,
            Tracked(log),
            _,
            _,
            Tracked(slog),
            _,
            _,
            Tracked(authority),
            Tracked(issuer),
            _,
            _,
        ) = CountMachine::Instance::initialize(t0);
        let ghost k: K = (atomic.loc(), instance.id(), t0);
        proof {
            assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t) <==> (t0 <= t && t <= t0) by {
                if t == t0 {
                }
            }
            assert(contiguous(pt.hist(), k.2, t0));
            assert(sign_monotone(pt.hist()));
            assert(log_ok(pt, log.value()));
            assert(slog.value().contains((t0, false, 0nat)));
            assert(states_total(pt.hist(), slog.value()));
            assert(states_match(pt.hist(), slog.value()));
        }
        let tracked inv = ObjectiveInvariant::<K, V, Pred>::new(
            k,
            (pt, (closed, (count, (log, slog)))),
            count_ns,
        );
        let tracked authority = ObjectiveInvariant::<InstanceId, CountMachine::authority, AuthorityPred>::new(
            instance.id(),
            authority,
            authority_ns,
        );
        let tracked issuer = ObjectiveInvariant::<InstanceId, CountMachine::right_issuer, IssuerPred>::new(
            instance.id(),
            issuer,
            issuer_ns,
        );
        ClosableCount {
            atomic: CachePadded::new(atomic),
            instance: Tracked(instance),
            inv: Tracked(inv),
            authority: Tracked(authority),
            issuer: Tracked(issuer),
        }
    }

    /// Counts one entry in; `false` when closed, and that entry still counts. The `joined` token is the state this
    /// call's increment left, which only that increment makes: the result says whether it is closed. A caller whose
    /// view holds a proof that the count was closed gets `false`, because the read-modify-write reads the newest value.
    #[inline]
    $($vis)* fn enter_proved(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
        Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
    ) -> (entered: (bool, Tracked<CountMachine::entries>, Tracked<CountMachine::joined>))
        requires
            self.wf(),
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
        ensures
            entered.1@.instance_id() == self.id(),
            entered.1@.count() == 1,
            entered.2@.instance_id() == self.id(),
            entered.0 == !entered.2@.element().1,
            seen is Some ==> !entered.0,
        opens_invariants [self.count_ns()]
    {
        let tracked mut entry: Option<CountMachine::entries> = None;
        let tracked mut state: Option<CountMachine::joined> = None;
        let before: i64;
        let tracked rel = no_release();
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (closed, (mut count, (log, mut slog)))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            let ghost old_slog = slog.value();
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
                lemma_newest(old_pt.hist(), self.first(), tm, up.load_timestamp);
                assert(b as int == encode(closed.value(), count.value()));
                lemma_decode(closed.value(), count.value(), b);
                if let Some(sw) = seen {
                    self.instance.borrow().witness_logged(sw.0, sw.1, &log, w.tracked_unwrap());
                    lemma_logged_means_closed(old_pt, log.value(), self.first(), tm, sw);
                }
                lemma_after_all(old_pt.hist(), old_slog, self.first(), tm);
                let tracked (Tracked(e), Tracked(j)) = self.instance.borrow().enter((tm + 1) as nat, &closed, &mut count, &mut slog);
                entry = Some(e);
                state = Some(j);
                lemma_log_kept(old_pt, pt, log.value());
                assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_add(b, 1));
                lemma_modify(
                    self.inv@.constant(), old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                    up.store_message_view,
                );
            }
            proof { g = (pt, (closed, (count, (log, slog)))); }
        });
        (before >= 0, Tracked(entry.tracked_unwrap()), Tracked(state.tracked_unwrap()))
    }

    /// Takes off the entries the `held` tokens stand for. Returns the value before, for the caller's
    /// debug check, and a receipt for the entries left, which only a leave makes.
    #[inline]
    $($vis)* fn leave_proved(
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
        opens_invariants [self.count_ns()]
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
            let tracked (mut pt, (closed, (mut count, (log, mut slog)))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            let ghost old_slog = slog.value();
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
                lemma_newest(old_pt.hist(), self.first(), tm, up.load_timestamp);
                assert(b as int == encode(closed.value(), count.value()));
                assert(entries as i64 as int == entries as int);
                lemma_after_all(old_pt.hist(), old_slog, self.first(), tm);
                let tracked r = self.instance.borrow().leave(held.count(), (tm + 1) as nat, &closed, &mut count, held, &mut slog);
                receipt = Some(r);
                lemma_log_kept(old_pt, pt, log.value());
                assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_sub(b, entries as i64));
                lemma_modify(
                    self.inv@.constant(), old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                    up.store_message_view,
                );
            }
            proof { g = (pt, (closed, (count, (log, slog)))); }
        });
        (before, Tracked(receipt.tracked_unwrap()))
    }

    /// Closes the count whatever has entered. Returns a proof that the count was closed, with the timestamp
    /// and the caller's view then: a thread whose view has reached it reads closed.
    #[inline]
    $($vis)* fn close_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (closed: (Ghost<(nat, ThreadView)>, Tracked<CountMachine::closed_at>))
        requires
            self.wf(),
        ensures
            closed.1@.instance_id() == self.id(),
            closed.1@.element() == closed.0@,
            final(vs)@ == closed.0@.1,
        opens_invariants [self.count_ns(), self.authority_ns()]
    {
        let tracked mut witness: Option<CountMachine::closed_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let tracked rel = no_release();
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.authority.borrow().inner() => authority => {
            open_atomic_invariant!(self.inv.borrow().inner() => g => {
                let tracked (mut pt, (mut closed, (count, (mut log, mut slog)))) = g;
                let ghost tm = choose|tm: nat|
                    contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
                let ghost old_pt = pt;
                let ghost old_slog = slog.value();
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
                    lemma_newest(old_pt.hist(), self.first(), tm, up.load_timestamp);
                    lemma_or_closed(b);
                    lemma_after_all(old_pt.hist(), old_slog, self.first(), tm);
                    self.instance.borrow().close((tm + 1) as nat, &mut closed, &count, &mut slog, &mut authority);
                    lemma_log_kept(old_pt, pt, log.value());
                    wt = ((tm + 1) as nat, vs@);
                    let tracked w = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                    witness = Some(w);
                    assert(log_ok(pt, log.value()));
                    lemma_modify(
                        self.inv@.constant(), old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                        up.store_message_view,
                    );
                }
                proof { g = (pt, (closed, (count, (log, slog)))); }
            });
        });
        (Ghost(wt), Tracked(witness.tracked_unwrap()))
    }

    /// Closes the count if the value it reads is zero, spending `right`. `true` hands back the token for the right
    /// spent, which only closing an open, empty count makes; `false` hands back the right unspent, and as the call has
    /// no other right and cannot close whatever has entered, it closed nothing. The state token is a state the count
    /// was in: open and empty for `true`, closed or not empty for `false`. It never closes while `held` stands for an
    /// entry that is in, or when `seen` is a proof that the count was closed.
    #[allow(clippy::type_complexity, reason = "the result carries the proof pieces of the specification")]
    #[inline]
    $($vis)* fn close_if_empty_proved(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(held): Tracked<Option<&CountMachine::entries>>,
        Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
        Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
        Tracked(right): Tracked<CountMachine::close_if_empty_rights>,
    ) -> (closed: (
        bool,
        Tracked<Option<CountMachine::closed_at>>,
        Ghost<(nat, ThreadView)>,
        Tracked<CountMachine::state_at>,
        Tracked<Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>>,
    ))
        requires
            self.wf(),
            held is Some ==> held->0.instance_id() == self.id(),
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
            right.instance_id() == self.id(),
            right.count() == 1,
        ensures
            closed.0 ==> closed.4@ is Ok && closed.4@->Ok_0.instance_id() == self.id()
                && closed.4@->Ok_0.count() == 1,
            !closed.0 ==> closed.4@ is Err && closed.4@->Err_0.instance_id() == self.id()
                && closed.4@->Err_0.count() == 1,
            closed.3@.instance_id() == self.id(),
            closed.0 <==> (!closed.3@.element().1 && closed.3@.element().2 == 0),
            closed.0 ==> closed.1@ is Some && closed.1@->0.instance_id() == self.id()
                && closed.1@->0.element() == closed.2@ && final(vs)@ == closed.2@.1,
            held is Some && held->0.count() > 0 ==> !closed.0,
            seen is Some ==> !closed.0,
        opens_invariants [self.count_ns()]
    {
        let tracked mut witness: Option<CountMachine::closed_at> = None;
        let tracked mut state: Option<CountMachine::state_at> = None;
        let tracked mut spent: Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights> = Err(right);
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let tracked rel = no_release();
        let ok: Result<i64, i64>;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (mut pt, (mut closed, (count, (mut log, mut slog)))) = g;
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm) && pt.hist().value(tm) as int == encode(closed.value(), count.value());
            let ghost old_pt = pt;
            let ghost old_slog = slog.value();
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
                    lemma_newest(old_pt.hist(), self.first(), tm, up.load_timestamp);
                    assert(encode(closed.value(), count.value()) == 0);
                    lemma_logged_state(old_pt.hist(), old_slog, tm, closed.value(), count.value());
                    let tracked st = self.instance.borrow().witness_state((tm, closed.value(), count.value()), &slog);
                    state = Some(st);
                    lemma_after_all(old_pt.hist(), old_slog, self.first(), tm);
                    let tracked unspent = spent.tracked_unwrap_err();
                    let tracked done = self.instance.borrow().close_if_empty((tm + 1) as nat, &mut closed, &count, &mut slog, unspent);
                    spent = Ok(done);
                    assert(pt.hist().value((tm + 1) as nat) == CLOSED);
                    lemma_log_kept(old_pt, pt, log.value());
                    wt = ((tm + 1) as nat, vs@);
                    let tracked nw = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                    witness = Some(nw);
                    assert(log_ok(pt, log.value()));
                    lemma_modify(
                        self.inv@.constant(), old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                        up.store_message_view,
                    );
                } else {
                    assert(pt == old_pt);
                    let lt = up.load_timestamp;
                    let v = res->Err_0;
                    assert(old_pt.hist().contains_timestamp(lt));
                    assert(old_pt.hist().value(lt) == v);
                    assert(v != 0);
                    let (c, n) = choose|c: bool, n: nat|
                        #[trigger] old_slog.contains((lt, c, n)) && old_pt.hist().value(lt) as int == encode(c, n)
                            && n <= MAX_COUNT;
                    let tracked st = self.instance.borrow().witness_state((lt, c, n), &slog);
                    state = Some(st);
                }
            }
            proof { g = (pt, (closed, (count, (log, slog)))); }
        });
        #[allow(
            clippy::redundant_pattern_matching,
            reason = "Verus has no specification of the invariants `is_ok` opens"
        )]
        let closed = match ok {
            Ok(_) => true,
            Err(_) => false,
        };
        (closed, Tracked(witness), Ghost(wt), Tracked(state.tracked_unwrap()), Tracked(spent))
    }

    /// A `true` returns a proof that the count was closed, with the caller's view then. A caller whose view has
    /// reached a proof that the count was closed gets `true`.
    #[inline]
    $($vis)* fn is_closed_proved(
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
        opens_invariants [self.count_ns()]
    {
        let tracked mut out: Option<CountMachine::closed_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (pt, (closed, (count, (mut log, slog)))) = g;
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
            proof { g = (pt, (closed, (count, (log, slog)))); }
        });
        (v < 0, Ghost(wt), Tracked(out))
    }

    /// The entries not yet left, with the closed bit masked off. The state token is the state the count read
    /// stands for, at its point in the modification order: the count returned is that state's count, which is
    /// below 2^63, and a closed state hands out a proof that the count was closed, with the caller's view then.
    #[allow(clippy::type_complexity, reason = "the result carries the proof pieces of the specification")]
    #[inline]
    $($vis)* fn count_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
        -> (count: (u64, Ghost<(nat, ThreadView)>, Tracked<Option<CountMachine::closed_at>>, Tracked<CountMachine::state_at>))
        requires
            self.wf(),
        ensures
            count.3@.instance_id() == self.id(),
            count.0 as nat == count.3@.element().2,
            count.3@.element().2 <= MAX_COUNT,
            count.3@.element().1 ==> count.2@ is Some && count.2@->0.instance_id() == self.id()
                && count.2@->0.element() == count.1@ && final(vs)@ == count.1@.1,
        opens_invariants [self.count_ns()]
    {
        let tracked mut out: Option<CountMachine::closed_at> = None;
        let tracked mut state: Option<CountMachine::state_at> = None;
        let ghost mut wt: (nat, ThreadView) = (0, ThreadView::empty());
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked (pt, (closed, (count, (mut log, slog)))) = g;
            let (x, Tracked(_acq), Ghost(ld)) = atomic.load(
                Ordering::SeqCst,
                Tracked(vs),
                Tracked(&pt),
            );
            v = x;
            proof {
                assert(pt.hist().contains_timestamp(ld.timestamp));
                assert(pt.hist().value(ld.timestamp) == x);
                let (c, n) = choose|c: bool, n: nat|
                    #[trigger] slog.value().contains((ld.timestamp, c, n)) && pt.hist().value(ld.timestamp) as int == encode(c, n)
                        && n <= MAX_COUNT;
                lemma_decode(c, n, x);
                let tracked st = self.instance.borrow().witness_state((ld.timestamp, c, n), &slog);
                state = Some(st);
                if x < 0 {
                    wt = (ld.timestamp, vs@);
                    let tracked nw = self.instance.borrow().record_closed(ld.timestamp, vs@, &mut log);
                    out = Some(nw);
                }
            }
            proof { g = (pt, (closed, (count, (log, slog)))); }
        });
        let masked = (v & i64::MAX) as u64;
        (masked, Ghost(wt), Tracked(out), Tracked(state.tracked_unwrap()))
    }

    /// A right to close if empty, for one call of `close_if_empty_proved`.
    #[inline]
    $($vis)* fn close_if_empty_right(&self) -> (right: Tracked<CountMachine::close_if_empty_rights>)
        requires
            self.wf(),
        ensures
            right@.instance_id() == self.id(),
            right@.count() == 1,
        opens_invariants [self.issuer_ns()]
    {
        let tracked mut right: Option<CountMachine::close_if_empty_rights> = None;
        open_atomic_invariant!(self.issuer.borrow().inner() => issuer => {
            proof {
                let tracked r = self.instance.borrow().issue_close_if_empty_right(&mut issuer);
                right = Some(r);
            }
        });
        Tracked(right.tracked_unwrap())
    }

    $($vis)* proof fn no_entries(tracked &self) -> (tracked entries: CountMachine::entries)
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
    $($vis)* closed spec fn id(&self) -> InstanceId {
        self.count.id()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.count.wf()
        &&& self.held.predicate() == HeldPred { id: self.count.id() }
    }

    #[inline]
    $($vis)* fn new_proved(count: &'a ClosableCount) -> (leaving: Self)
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
    $($vis)* fn add_proved(&self, entries: u64, Tracked(more): Tracked<CountMachine::entries>)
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
            // The tokens stand for entries that are in, and fewer than 2^63 are, so the sum fits.
            self.count.instance.borrow().entries_bounded(tokens.count(), &tokens);
        }
        let sum = n + entries;
        self.held.set(HeldEntries { n: sum, tokens: Tracked(tokens) });
    }

    #[inline]
    $($vis)* fn held_proved(&self) -> (entries: u64)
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
    $($vis)* fn leave_now_proved(&self, Tracked(vs): Tracked<&mut ViewSeen>)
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
    $($vis)* fn keep_proved(&self) -> (kept: (u64, Tracked<CountMachine::entries>))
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

/// Debug check that `entries` were in the count (whose value was `before`) when they left.
#[verifier::external_body]
#[inline]
fn check_left(before: i64, entries: u64) {
    debug_assert!(
        (before & i64::MAX) as u64 >= entries,
        "left more entries than entered"
    );
}

// The public methods forward to the proved ones. Their results carry no specification, as they return no tokens to
// tie them to a state; a verified caller uses the proved methods instead. Each opens only the invariants its proved
// methods open, so `close_if_empty` cannot close whatever has entered.
impl ClosableCount {
    /// Creates an open count of zero.
    pub fn new() -> (count: Self)
        ensures
            count.wf(),
            count.count_ns() == 0,
            count.authority_ns() == 1,
            count.issuer_ns() == 2,
    {
        Self::new_proved(Ghost(0), Ghost(1), Ghost(2))
    }

    /// Counts one entry in. `false` when the count is closed; that entry is not undone.
    #[inline]
    pub fn enter(&self) -> bool
        requires
            self.wf(),
        opens_invariants [self.count_ns()]
    {
        let tracked mut vs = ViewSeen::new();
        let (entered, _, _) = self.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None));
        entered
    }

    /// Takes `entries` off the count: at most the entries in.
    #[inline]
    pub fn leave(&self, entries: u64)
        requires
            // Only callers outside the proof call it, as a verified caller cannot prove `false`: they have no entry
            // tokens to show, so the caller rule (it leaves at most what it entered) stands for them, and the debug
            // check tests it. A verified caller uses `leave_proved` with the tokens of its entries.
            false,
    {
        let tracked held = proof_from_false();
        let tracked mut vs = ViewSeen::new();
        let (before, _) = self.leave_proved(entries, Tracked(&mut vs), Tracked(held));
        check_left(before, entries);
    }

    /// Closes the count whatever has entered.
    pub fn close(&self)
        requires
            self.wf(),
        opens_invariants [self.count_ns(), self.authority_ns()]
    {
        let tracked mut vs = ViewSeen::new();
        let _ = self.close_proved(Tracked(&mut vs));
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    pub fn close_if_empty(&self) -> bool
        requires
            self.wf(),
        opens_invariants [self.count_ns(), self.issuer_ns()]
    {
        let tracked mut vs = ViewSeen::new();
        let right = self.close_if_empty_right();
        let (closed, _, _, _, _) = self.close_if_empty_proved(
            Tracked(&mut vs),
            Tracked(None),
            Ghost(None),
            Tracked(None),
            right,
        );
        closed
    }

    /// Whether the count is closed.
    #[inline]
    pub fn is_closed(&self) -> bool
        requires
            self.wf(),
        opens_invariants [self.count_ns()]
    {
        let tracked mut vs = ViewSeen::new();
        let (closed, _, _) = self.is_closed_proved(Tracked(&mut vs), Ghost(None), Tracked(None));
        closed
    }

    /// The entries not yet left, whether or not the count is closed.
    #[inline]
    pub fn count(&self) -> (count: u64)
        requires
            self.wf(),
        ensures
            count <= i64::MAX,
        opens_invariants [self.count_ns()]
    {
        let tracked mut vs = ViewSeen::new();
        let (count, _, _, _) = self.count_proved(Tracked(&mut vs));
        count
    }
}

impl<'a> Leaving<'a> {
    /// Holds no entries yet.
    pub fn new(count: &'a ClosableCount) -> (leaving: Self)
        requires
            count.wf(),
        ensures
            leaving.wf(),
            leaving.id() == count.id(),
    {
        Self::new_proved(count)
    }

    /// Holds `entries` more.
    #[inline]
    pub fn add(&self, entries: u64)
        requires
            // Only callers outside the proof call it (see `ClosableCount::leave`): their rule is that they add only
            // entries they entered, once each. A verified caller uses `add_proved` with the tokens of its entries.
            false,
    {
        let tracked more = proof_from_false();
        self.add_proved(entries, Tracked(more));
    }

    /// The entries held and not yet left.
    #[inline]
    pub fn held(&self) -> u64
        requires
            self.wf(),
    {
        self.held_proved()
    }

    /// Leaves the held entries now and holds none, so the drop leaves nothing more.
    #[inline]
    pub fn leave_now(&self)
        requires
            self.wf(),
    {
        let tracked mut vs = ViewSeen::new();
        let (entries, before, _) = self.leave_now_proved(Tracked(&mut vs));
        check_left(before, entries);
    }

    /// Holds none: the held entries stay in the count.
    #[inline]
    pub fn keep(&self)
        requires
            self.wf(),
    {
        let _ = self.keep_proved();
    }
}

} // verus!
    };
}

#[cfg(verus_keep_ghost)]
closable_count!(pub);
#[cfg(not(verus_keep_ghost))]
closable_count!(pub(crate));

impl Default for ClosableCount {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Leaving<'_> {
    // Assumption: the compiler runs this exactly once, also when the holder unwinds.
    fn drop(&mut self) {
        self.leave_now();
    }
}
