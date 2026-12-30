// verus: proven
//! A closable count of entries, verified with Verus (see PROOFS.md for what the proof assumes).

use super::padding::*;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::{NamespacedCell, ObjectiveInvariant};
use trusted::*;
use vstd::open_atomic_invariant;
use vstd::predicate::Predicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::tokens::InstanceId;

mod trusted;

verus! {

broadcast use group_view_history;

/// A caller can retain a cursor to rule out intervening modifications.
/// It records the latest timestamp, close bit and outstanding count.
pub type CountCursor = GhostVar<Option<(nat, bool, nat)>>;


/// The sign bit of the count: set once the count is closed.
pub(crate) const CLOSED: i64 = i64::MIN;

/// A thread-safe count of entries that can be closed. [`enter`](Self::enter) adds one and reports whether the
/// count was open; [`leave`](Self::leave) takes entries off. Once closed it stays closed;
/// [`count`](Self::count) still reports the entries not yet left.
pub struct ClosableCount {
    atomic: CachePadded<PAtomicWeakI64>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<CountMachine::Instance>,
    #[allow(dead_code, reason = "ghost cursor retained after sharing")]
    shared: Tracked<Option<CountCursor>>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    inv: Tracked<ObjectiveInvariant<K, V, Pred>>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    authority: Tracked<ObjectiveInvariant<InstanceId, CountMachine::authority, AuthorityPred>>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    issuer: Tracked<ObjectiveInvariant<InstanceId, CountMachine::right_issuer, IssuerPred>>,
}

impl ClosableCount {
    pub closed spec fn wf(&self) -> bool {
        &&& self.inv@.constant().0.0 == padded_inner(self.atomic).loc()
        &&& self.inv@.constant().0.1 == self.instance@.id()
        &&& self.instance@.atomic().loc() == padded_inner(self.atomic).loc()
        &&& self.authority@.constant() == self.instance@.id()
        &&& self.issuer@.constant() == self.instance@.id()
        &&& self.inv@.namespace() != self.authority@.namespace()
        &&& self.inv@.namespace() != self.issuer@.namespace()
        &&& self.authority@.namespace() != self.issuer@.namespace()
    }


    pub closed spec fn shared(&self) -> bool {
        &&& self.shared@.is_some()
        &&& self.shared@.unwrap().id() == self.inv@.constant().1
        &&& self.shared@.unwrap()@.is_none()
    }

    pub closed spec fn permits(&self, cursor: Option<CountCursor>, view: ThreadView) -> bool {
        if let Some(current) = cursor {
            &&& current.id() == self.inv@.constant().1
            &&& current@.is_some()
            &&& self.instance@.atomic().get_timestamp(view).is_some()
            &&& current@.unwrap().0 <= self.instance@.atomic().get_timestamp(view).unwrap()
        } else {
            self.shared()
        }
    }

    pub proof fn shared_access(&self, view: ThreadView)
        requires self.shared(),
        ensures self.permits(None, view),
    {}

    proof fn agree(tracked &self, tracked auth: &CountAuthority, tracked cursor: &Option<CountCursor>, view: ThreadView)
        requires self.permits(*cursor, view), auth.id() == self.inv@.constant().1,
        ensures
            cursor.is_some() ==> auth@.is_some() && auth@ == cursor.unwrap()@,
            cursor.is_none() ==> auth@.is_none(),
    {
        if cursor.is_some() {
            auth.agree(cursor.tracked_borrow());
        } else {
            auth.agree(self.shared.borrow().tracked_borrow());
        }
    }

    /// Allow concurrent updates after returning the unique cursor.
    pub proof fn share(tracked &mut self, tracked credit: OpenInvariantCredit, tracked cursor: CountCursor, view: ThreadView)
        requires old(self).wf(), old(self).permits(Some(cursor), view),
        ensures
            final(self).wf(), final(self).shared(),
            final(self).id() == old(self).id(),
            final(self).first() == old(self).first(),
            final(self).count_ns() == old(self).count_ns(),
            final(self).issuer_ns() == old(self).issuer_ns(),
            final(self).authority_ns() == old(self).authority_ns(),
            forall|v: ThreadView| #[trigger] final(self).permits(None, v),
        opens_invariants [old(self).count_ns()]
    {
        let tracked mut right = cursor;
        open_atomic_invariant_in_proof!(credit => self.inv.borrow().inner() => state => {
            state.1.update(&mut right, None);
        });
        *self.shared.borrow_mut() = Some(right);
    }

    /// The namespace of the count's invariant, the only one its methods other than `close`, `enter_right` and
    /// `close_if_empty_right` open.
    pub closed spec fn count_ns(&self) -> int {
        self.inv@.namespace()
    }

    /// The namespace of the invariant that keeps the count's authority to close.
    pub closed spec fn authority_ns(&self) -> int {
        self.authority@.namespace()
    }

    /// The namespace of the invariant that keeps the count's authority to issue rights.
    pub closed spec fn issuer_ns(&self) -> int {
        self.issuer@.namespace()
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// The first timestamp of the atomic's history, the one that holds the initial open count of zero.
    pub closed spec fn first(&self) -> nat {
        self.inv@.constant().0.2
    }

    /// A right to enter, for one call of `enter`: a call that cannot issue one cannot enter twice. Opening the
    /// issuer's invariant takes a credit, which only executable code makes.
    pub proof fn enter_right(tracked &self, tracked credit: OpenInvariantCredit)
        -> (tracked right: CountMachine::enter_rights)
        requires
            self.wf(),
        ensures
            right.instance_id() == self.id(),
            right.count() == 1,
        opens_invariants [self.issuer_ns()]
    {
        let tracked mut out: Option<CountMachine::enter_rights> = None;
        open_atomic_invariant_in_proof!(credit => self.issuer.borrow().inner() => issuer => {
            let tracked r = self.instance.borrow().issue_enter_right(&mut issuer);
            out = Some(r);
        });
        out.tracked_unwrap()
    }

    /// A right to close if empty, for one call of `close_if_empty`.
    pub proof fn close_if_empty_right(tracked &self, tracked credit: OpenInvariantCredit)
        -> (tracked right: CountMachine::close_if_empty_rights)
        requires
            self.wf(),
        ensures
            right.instance_id() == self.id(),
            right.count() == 1,
        opens_invariants [self.issuer_ns()]
    {
        let tracked mut out: Option<CountMachine::close_if_empty_rights> = None;
        open_atomic_invariant_in_proof!(credit => self.issuer.borrow().inner() => issuer => {
            let tracked r = self.instance.borrow().issue_close_if_empty_right(&mut issuer);
            out = Some(r);
        });
        out.tracked_unwrap()
    }

    /// Two proofs of the count's states at one timestamp are proofs of one state.
    pub proof fn states_agree(
        tracked &self,
        tracked a: &CountMachine::state_at,
        tracked b: &CountMachine::state_at,
    )
        requires
            a.instance_id() == self.id(),
            b.instance_id() == self.id(),
            a.element().0 == b.element().0,
        ensures
            a.element() == b.element(),
    {
        self.instance.borrow().states_agree(a.element(), b.element(), a, b);
    }

    /// A state that is open is earlier than any state that is closed: a sampled count that is open was taken
    /// before the close that a closed one saw.
    pub proof fn open_precedes_closed(
        tracked &self,
        tracked a: &CountMachine::state_at,
        tracked b: &CountMachine::state_at,
    )
        requires
            a.instance_id() == self.id(),
            b.instance_id() == self.id(),
            !a.element().1,
            b.element().1,
        ensures
            a.element().0 < b.element().0,
    {
        self.instance.borrow().open_precedes_closed(a.element(), b.element(), a, b);
    }

    /// A sampled state counts every held entry whose timestamp is at most the sample's.
    pub proof fn sample_counts(
        tracked &self,
        tracked held: &CountMachine::entries_multiset,
        tracked s: &CountMachine::state_at,
    )
        requires
            held.instance_id() == self.id(),
            s.instance_id() == self.id(),
            forall|e: Entry| #[trigger] held.multiset().count(e) > 0 ==> e.0 <= s.element().0,
        ensures
            s.element().2 >= held.multiset().len(),
    {
        self.instance.borrow().sample_counts(held.multiset(), s.element(), held, s);
    }

    pub proof fn no_entries(tracked &self) -> (tracked entries: CountMachine::entries_multiset)
        ensures
            entries.instance_id() == self.id(),
            entries.multiset() == Multiset::<Entry>::empty(),
    {
        self.instance.borrow().no_entries()
    }
}

/// What a [`Leaving`]'s cell holds: as many entry tokens as the entries it counts.
#[allow(dead_code, reason = "read only by the proofs")]
pub(crate) struct HeldPred {
    pub id: InstanceId,
}

impl Predicate<(u64, CountMachine::entries_multiset)> for HeldPred {
    closed spec fn predicate(&self, held: (u64, CountMachine::entries_multiset)) -> bool {
        &&& held.1.instance_id() == self.id
        &&& held.1.multiset().len() == held.0
    }
}

/// Leaves a [`ClosableCount`] for the entries it holds, once, when dropped: also when the holder unwinds. Add
/// entries as they are taken, so a panic in between still leaves them. It belongs to one thread (it is not `Sync`).
pub struct Leaving<'a> {
    count: &'a ClosableCount,
    held: NamespacedCell<u64, CountMachine::entries_multiset, HeldPred>,
}

impl<'a> Leaving<'a> {
    pub closed spec fn id(&self) -> InstanceId {
        self.count.id()
    }

    /// The namespace of the invariant that keeps the entries held, the only one the guard opens besides the count's.
    pub closed spec fn held_ns(&self) -> int {
        self.held.namespace()
    }

    /// The namespace of the count's invariant.
    pub closed spec fn count_ns(&self) -> int {
        self.count.count_ns()
    }

    /// The id of the handle that holds the number of entries held and their tokens.
    pub closed spec fn handle_id(&self) -> Loc {
        self.held.handle_id()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.count.wf() && self.count.shared()
        &&& self.held.predicate() == HeldPred { id: self.count.id() }
        &&& self.held.namespace() != self.count.count_ns()
        &&& self.held.namespace() != self.count.authority_ns()
        &&& self.held.namespace() != self.count.issuer_ns()
    }
}

} // verus!

// Each method's `verus_spec` is its proved specification: a verified caller passes the ghost inputs named after `with`
// and takes the ghost outputs with `proof_with!`. The plain build compiles the same body without its ghost code.
#[verus_verify]
impl ClosableCount {
    /// Creates an open count of zero.
    #[verus_spec(count =>
        with Ghost(count_ns): Ghost<int>, Ghost(authority_ns): Ghost<int>, Ghost(issuer_ns): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(CountMachine::state_at, ViewSeen, Option<CountCursor>)>
        requires
            count_ns != authority_ns,
            count_ns != issuer_ns,
            authority_ns != issuer_ns,
        ensures
            count.wf(),
            count.count_ns() == count_ns,
            count.authority_ns() == authority_ns,
            count.issuer_ns() == issuer_ns,
            initial@.0.instance_id() == count.id(),
            initial@.0.element() == (count.first(), false, 0nat),
            initial@.2.is_some() == ordered, count.shared() == !ordered,
            count.permits(initial@.2, initial@.1@),
            ordered ==> initial@.2.unwrap()@ == Some((count.first(), false, 0nat)),
    )]
    pub fn new() -> Self {
        let (atomic, _pt, _vs, _t0) = PAtomicWeakI64::new(0);
        proof_decl! {
            let tracked pt = _pt.get();
            let ghost t0 = _t0@;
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
                _,
            ) = CountMachine::Instance::initialize(t0, pt);
            let ghost k: HistoryKey = (atomic.loc(), instance.id(), t0);
        }
        proof! {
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
        proof_decl! {
            let tracked initial = instance.witness_state((t0, false, 0nat), &slog);
        }
        proof_decl! {
            let tracked (current, cursor) = CountAuthority::new(if ordered { Some((t0, false, 0nat)) } else { None });
            let tracked (shared, retained) = if ordered { (None, Some(cursor)) } else { (Some(cursor), None) };
            let tracked inv = ObjectiveInvariant::<K, V, Pred>::new(
                (k, current.id()),
                ((pt, (closed, (count, (log, slog)))), current),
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
        }
        let count = verus_exec_expr! {
            ClosableCount {
                atomic: CachePadded::new(atomic),
                instance: Tracked(instance),
                shared: Tracked(shared),
                inv: Tracked(inv),
                authority: Tracked(authority),
                issuer: Tracked(issuer),
            }
        };
        proof_decl! { let tracked start = (initial, _vs.get(), retained); }
        proof_with! { |= Tracked(start) }
        count
    }

    /// Counts one entry in. `false` when the count is closed; that entry is not undone.
    #[verus_spec(entered =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
            Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
            Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
            Tracked(right): Tracked<CountMachine::enter_rights>
            -> tokens: Tracked<(CountMachine::entries_multiset, CountMachine::joined)>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
            right.instance_id() == self.id(),
            right.count() == 1,
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            old(cursor).is_some() ==> {
                let prior = old(cursor).unwrap()@.unwrap();
                &&& entered == !prior.1
                &&& tokens@.1.element() == (prior.0 + 1, prior.1, prior.2 + 1)
                &&& final(cursor).unwrap()@ == Some(tokens@.1.element())
            },
            final(vs)@.contains(old(vs)@),
            tokens@.0.instance_id() == self.id(),
            tokens@.0.multiset() == Multiset::singleton((tokens@.1.element().0, final(vs)@)),
            tokens@.1.instance_id() == self.id(),
            entered == !tokens@.1.element().1,
            seen is Some ==> !entered,
        opens_invariants [self.count_ns()]
        no_unwind
    )]
    #[inline]
    pub fn enter(&self) -> bool {
        proof_decl! {
            let tracked mut entry: Option<CountMachine::entries_multiset> = None;
            let tracked mut state: Option<CountMachine::joined> = None;
        }
        let before: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked ((mut pt, (closed, (mut count, (log, mut slog)))), mut current) = g;
            proof {
                self.agree(&current, &*cursor, vs@);
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
            }
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm)
                    && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
            proof {
                if current@.is_some() {
                    assert(pt.hist().contains_timestamp(tm));
                    assert(pt.hist().contains_timestamp(current@.unwrap().0));
                    assert(tm == current@.unwrap().0);
                }
            }
            let ghost old_pt = pt;
            let ghost old_slog = slog.value();
            proof { axiom_fewer_than_max_entries(&count); }
            let (b, Ghost(up)) = atomic.fetch_add_wrapping(
                1,
                Ordering::AcqRel,
                Tracked(vs),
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
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
                assert(seen_by(self.instance@.atomic(), ((tm + 1) as nat, vs@)));
                let tracked (Tracked(e), Tracked(j)) = self.instance.borrow().enter(
                    (tm + 1) as nat, vs@, &closed, &mut count, &mut slog, right,
                );
                entry = Some(e);
                state = Some(j);
                lemma_log_kept(old_pt, pt, log.value());
                assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_add(b, 1));
                lemma_modify(
                    self.inv@.constant().0, old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                    up.store_message_view,
                );
            }
            proof {
                if cursor.is_some() {
                    current.update(cursor.tracked_borrow_mut(), Some((tm + 1, closed.value(), count.value())));
                }
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
                g = ((pt, (closed, (count, (log, slog)))), current);
            }
        });
        proof_decl! { let tracked tokens = (entry.tracked_unwrap(), state.tracked_unwrap()); }
        proof_with! { |= Tracked(tokens) }
        before >= 0
    }

    /// Takes `entries` off the count: at most the entries in.
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>, Tracked(held): Tracked<CountMachine::entries_multiset>
            -> receipt: Tracked<CountMachine::left>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
            held.instance_id() == self.id(),
            held.multiset().len() == entries,
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            old(cursor).is_some() ==> {
                let prior = old(cursor).unwrap()@.unwrap();
                &&& prior.2 >= entries
                &&& final(cursor).unwrap()@ == Some((if entries > 0 { prior.0 + 1 } else { prior.0 },
                    prior.1, (prior.2 - entries) as nat))
            },
            final(vs)@.contains(old(vs)@),
            receipt@.instance_id() == self.id(),
            receipt@.count() == entries,
        opens_invariants [self.count_ns()]
        no_unwind
    )]
    // Not under rustdoc, so the documented API stays the plain one.
    #[cfg_attr(
        not(doc),
        allow(
            clippy::unused_unit,
            reason = "Verus returns the ghost output beside this unit, which needs the tail expression"
        )
    )]
    #[inline]
    pub fn leave(&self, entries: u64) {
        proof_decl! { let tracked mut receipt: Option<CountMachine::left> = None; }
        if entries > 0 {
            let before: i64;
            let atomic = padded_get(&self.atomic);
            open_atomic_invariant!(self.inv.borrow().inner() => g => {
                let tracked ((mut pt, (closed, (mut count, (log, mut slog)))), mut current) = g;
                proof {
                    self.agree(&current, &*cursor, vs@);
                    self.instance@.atomic().get_timestamp_loc(pt, vs@);
                }
                let ghost tm = choose|tm: nat|
                    contiguous(pt.hist(), self.first(), tm)
                        && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
                proof {
                    if current@.is_some() {
                        assert(pt.hist().contains_timestamp(tm));
                        assert(pt.hist().contains_timestamp(current@.unwrap().0));
                        assert(tm == current@.unwrap().0);
                    }
                }
                let ghost old_pt = pt;
                let ghost old_slog = slog.value();
                proof { self.instance.borrow().count_covers(held.multiset(), &count, &held); }
                let (b, Ghost(up)) = atomic.fetch_sub_wrapping(
                    entries as i64,
                    Ordering::AcqRel,
                    Tracked(vs),
                    Tracked(&mut pt),
                );
                before = b;
                proof {
                    assert(old_pt.hist().contains_timestamp(up.load_timestamp));
                    assert(!old_pt.hist().contains_timestamp(up.load_timestamp + 1));
                    lemma_newest(old_pt.hist(), self.first(), tm, up.load_timestamp);
                    assert(b as int == encode(closed.value(), count.value()));
                    lemma_decode(closed.value(), count.value(), b);
                    assert(entries as i64 as int == entries as int);
                    lemma_after_all(old_pt.hist(), old_slog, self.first(), tm);
                    let tracked r = self.instance.borrow().leave(held.multiset(), (tm + 1) as nat, &closed, &mut count, held, &mut slog);
                    receipt = Some(r);
                    lemma_log_kept(old_pt, pt, log.value());
                    assert(pt.hist().value((tm + 1) as nat) == vstd::wrapping::i64_specs::wrapping_sub(b, entries as i64));
                    lemma_modify(
                        self.inv@.constant().0, old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                        up.store_message_view,
                    );
                }
                proof {
                    if cursor.is_some() {
                        current.update(cursor.tracked_borrow_mut(), Some((tm + 1, closed.value(), count.value())));
                    }
                    self.instance@.atomic().get_timestamp_loc(pt, vs@);
                    g = ((pt, (closed, (count, (log, slog)))), current);
                }
            });
            check_left(before, entries);
        }
        proof! {
            if entries == 0 {
                receipt = Some(self.instance.borrow().no_left());
            }
        }
        proof_decl! { let tracked receipt = receipt.tracked_unwrap(); }
        proof_with! { |= Tracked(receipt) }
        ()
    }

    /// Closes the count whatever has entered.
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>> -> witness: Tracked<CountMachine::closed_at>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            old(cursor).is_some() ==> {
                let prior = old(cursor).unwrap()@.unwrap();
                &&& final(cursor).unwrap()@ == Some((prior.0 + 1, true, prior.2))
                &&& witness@.element().0 == prior.0 + 1
            },
            final(vs)@.contains(old(vs)@),
            witness@.instance_id() == self.id(),
            final(vs)@ == witness@.element().1,
        opens_invariants [self.count_ns(), self.authority_ns()]
        no_unwind
    )]
    // Not under rustdoc, so the documented API stays the plain one.
    #[cfg_attr(
        not(doc),
        allow(
            clippy::unused_unit,
            reason = "Verus returns the ghost output beside this unit, which needs the tail expression"
        )
    )]
    pub fn close(&self) {
        proof_decl! {
            let tracked mut witness: Option<CountMachine::closed_at> = None;
        }
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.authority.borrow().inner() => authority => {
            open_atomic_invariant!(self.inv.borrow().inner() => g => {
                let tracked ((mut pt, (mut closed, (count, (mut log, mut slog)))), mut current) = g;
                proof {
                    self.agree(&current, &*cursor, vs@);
                    self.instance@.atomic().get_timestamp_loc(pt, vs@);
                }
                let ghost tm = choose|tm: nat|
                    contiguous(pt.hist(), self.first(), tm)
                        && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
                proof {
                    if current@.is_some() {
                        assert(pt.hist().contains_timestamp(tm));
                        assert(pt.hist().contains_timestamp(current@.unwrap().0));
                        assert(tm == current@.unwrap().0);
                    }
                }
                let ghost old_pt = pt;
                let ghost old_slog = slog.value();
                #[allow(unused_variables, reason = "read by the proof only")]
                let (b, Ghost(up)) = atomic.fetch_or(
                    CLOSED,
                    Ordering::SeqCst,
                    Tracked(vs),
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
                    let tracked w = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                    witness = Some(w);
                    assert(log_ok(pt, log.value()));
                    lemma_modify(
                        self.inv@.constant().0, old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                        up.store_message_view,
                    );
                }
                proof {
                    if cursor.is_some() {
                        current.update(cursor.tracked_borrow_mut(), Some((tm + 1, closed.value(), count.value())));
                    }
                    self.instance@.atomic().get_timestamp_loc(pt, vs@);
                    g = ((pt, (closed, (count, (log, slog)))), current);
                }
            });
        });
        proof_decl! { let tracked witness = witness.tracked_unwrap(); }
        proof_with! { |= Tracked(witness) }
        ()
    }

    /// Closes the count if no entry is in; `false` when one is, or the count is already closed.
    #[verus_spec(closed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
            Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
            Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
            Tracked(held): Tracked<Option<&CountMachine::entries_multiset>>,
            Tracked(right): Tracked<CountMachine::close_if_empty_rights>
            -> out: Tracked<(
                CountMachine::state_at,
                Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
                Option<CountMachine::closed_at>,
            )>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
            held is Some ==> held->0.instance_id() == self.id(),
            seen is Some ==> w is Some && w->0.instance_id() == self.id() && w->0.element() == seen->0,
            right.instance_id() == self.id(),
            right.count() == 1,
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            old(cursor).is_some() ==> {
                let prior = old(cursor).unwrap()@.unwrap();
                &&& out@.0.element() == prior
                &&& closed == (!prior.1 && prior.2 == 0)
                &&& final(cursor).unwrap()@ == if closed { Some((prior.0 + 1, true, 0nat)) } else { Some(prior) }
            },
            final(vs)@.contains(old(vs)@),
            out@.0.instance_id() == self.id(),
            closed <==> (!out@.0.element().1 && out@.0.element().2 == 0),
            closed ==> out@.1 is Ok && out@.1->Ok_0.instance_id() == self.id() && out@.1->Ok_0.count() == 1,
            !closed ==> out@.1 is Err && out@.1->Err_0.instance_id() == self.id() && out@.1->Err_0.count() == 1,
            closed ==> out@.2 is Some && out@.2->0.instance_id() == self.id()
                && final(vs)@ == out@.2->0.element().1,
            held is Some && held->0.multiset().len() > 0 ==> !closed,
            seen is Some ==> !closed,
        opens_invariants [self.count_ns()]
        no_unwind
    )]
    pub fn close_if_empty(&self) -> bool {
        proof_decl! {
            let tracked mut witness: Option<CountMachine::closed_at> = None;
            let tracked mut state: Option<CountMachine::state_at> = None;
            let tracked mut spent: Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights> = Err(right);
        }
        let ok: Result<i64, i64>;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked ((mut pt, (mut closed, (count, (mut log, mut slog)))), mut current) = g;
            proof {
                self.agree(&current, &*cursor, vs@);
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
            }
            let ghost tm = choose|tm: nat|
                contiguous(pt.hist(), self.first(), tm)
                    && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
            proof {
                if current@.is_some() {
                    assert(pt.hist().contains_timestamp(tm));
                    assert(pt.hist().contains_timestamp(current@.unwrap().0));
                    assert(tm == current@.unwrap().0);
                }
            }
            let ghost old_pt = pt;
            let ghost old_slog = slog.value();
            proof {
                if let Some(h) = held {
                    self.instance.borrow().count_covers(h.multiset(), &count, h);
                }
                if let Some(sw) = seen {
                    self.instance.borrow().witness_logged(sw.0, sw.1, &log, w.tracked_unwrap());
                    lemma_logged_means_closed(old_pt, log.value(), self.first(), tm, sw);
                }
            }
            let (res, Ghost(up)) = atomic.compare_exchange(
                0,
                CLOSED,
                Ordering::SeqCst,
                Ordering::SeqCst,
                Tracked(vs),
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
                    let tracked nw = self.instance.borrow().record_closed((tm + 1) as nat, vs@, &mut log);
                    witness = Some(nw);
                    assert(log_ok(pt, log.value()));
                    lemma_modify(
                        self.inv@.constant().0, old_pt, old_slog, &pt, &closed, &count, &log, &slog, tm,
                        up.store_message_view,
                    );
                } else {
                    assert(pt == old_pt);
                    let lt = up.load_timestamp;
                    let v = res->Err_0;
                    assert(old_pt.hist().contains_timestamp(lt));
                    assert(old_pt.hist().value(lt) == v);
                    assert(v != 0);
                    if current@.is_some() {
                        assert(lt == tm);
                    }
                    let (c, n) = choose|c: bool, n: nat|
                        #[trigger] old_slog.contains((lt, c, n)) && old_pt.hist().value(lt) as int == encode(c, n)
                            && n <= MAX_COUNT;
                    if current@.is_some() {
                        lemma_encode_inj(c, n, closed.value(), count.value());
                    }
                    let tracked st = self.instance.borrow().witness_state((lt, c, n), &slog);
                    state = Some(st);
                }
            }
            proof {
                if cursor.is_some() && res.is_ok() {
                    current.update(cursor.tracked_borrow_mut(), Some((tm + 1, closed.value(), count.value())));
                }
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
                g = ((pt, (closed, (count, (log, slog)))), current);
            }
        });
        proof_decl! { let tracked out = (state.tracked_unwrap(), spent, witness); }
        proof_with! { |= Tracked(out) }
        #[allow(
            clippy::redundant_pattern_matching,
            reason = "Verus has no specification of the invariants `is_ok` opens"
        )]
        match ok {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    /// Whether the count is closed.
    #[verus_spec(closed =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
            Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
            Tracked(w): Tracked<Option<&CountMachine::closed_at>>
            -> witness: Tracked<Option<CountMachine::closed_at>>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
            seen is Some ==> {
                &&& w is Some
                &&& w->0.instance_id() == self.id()
                &&& w->0.element() == seen->0
                &&& old(vs)@.contains(seen.unwrap().1)
            },
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            *final(cursor) == *old(cursor),
            old(cursor).is_some() ==> closed == old(cursor).unwrap()@.unwrap().1,
            final(vs)@.contains(old(vs)@),
            seen is Some ==> closed,
            closed ==> witness@ is Some && witness@->0.instance_id() == self.id()
                && final(vs)@ == witness@->0.element().1,
        opens_invariants [self.count_ns()]
        no_unwind
    )]
    #[inline]
    pub fn is_closed(&self) -> bool {
        proof_decl! { let tracked mut out: Option<CountMachine::closed_at> = None; }
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked ((pt, (closed, (count, (mut log, slog)))), current) = g;
            proof {
                self.agree(&current, &*cursor, vs@);
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
            }
            let ghost old_vs = vs@;
            proof {
                if let Some(s) = seen {
                    self.instance.borrow().witness_logged(s.0, s.1, &log, w.tracked_unwrap());
                    pt.get_timestamp_monotonic(old_vs, s.1);
                }
            }
            let (x, Ghost(ld)) = atomic.load(
                Ordering::Acquire,
                Tracked(vs),
                Tracked(&pt),
            );
            v = x;
            proof {
                if current@.is_some() {
                    let frame = current@.unwrap();
                    assert(pt.hist().contains_timestamp(ld.timestamp));
                    assert(ld.timestamp == frame.0);
                    let tm = choose|tm: nat|
                        contiguous(pt.hist(), self.first(), tm)
                            && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
                    assert(pt.hist().contains_timestamp(tm));
                    assert(tm == ld.timestamp);
                    lemma_decode(closed.value(), count.value(), x);
                }
                if let Some(s) = seen {
                    assert(pt.hist().contains_timestamp(s.0));
                    assert(pt.hist().value(s.0) < 0);
                    assert(s.0 <= ld.timestamp);
                    assert(pt.hist().value(ld.timestamp) < 0);
                }
                if x < 0 {
                    let tracked nw = self.instance.borrow().record_closed(ld.timestamp, vs@, &mut log);
                    out = Some(nw);
                }
            }
            proof {
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
                g = ((pt, (closed, (count, (log, slog)))), current);
            }
        });
        proof_with! { |= Tracked(out) }
        v < 0
    }

    /// The entries not yet left, whether or not the count is closed.
    #[verus_spec(count =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(cursor): Tracked<&mut Option<CountCursor>>,
            Ghost(seen): Ghost<Option<(nat, ThreadView)>>,
            Tracked(w): Tracked<Option<&CountMachine::closed_at>>,
            Tracked(held): Tracked<Option<&CountMachine::entries_multiset>>
            -> state: Tracked<(CountMachine::state_at, Option<CountMachine::closed_at>)>
        requires
            self.wf(), self.permits(*old(cursor), old(vs)@),
            seen is Some ==> {
                &&& w is Some
                &&& w->0.instance_id() == self.id()
                &&& w->0.element() == seen->0
                &&& old(vs)@.contains(seen.unwrap().1)
            },
            held is Some ==> held->0.instance_id() == self.id()
                && forall|e: Entry| #[trigger] held->0.multiset().count(e) > 0 ==> old(vs)@.contains(e.1),
        ensures
            self.permits(*final(cursor), final(vs)@),
            final(cursor).is_some() == old(cursor).is_some(),
            old(cursor).is_some() ==> final(cursor).unwrap().id() == old(cursor).unwrap().id(),
            *final(cursor) == *old(cursor),
            old(cursor).is_some() ==> state@.0.element() == old(cursor).unwrap()@.unwrap(),
            final(vs)@.contains(old(vs)@),
            state@.0.instance_id() == self.id(),
            count as nat == state@.0.element().2,
            held is Some ==> count >= held->0.multiset().len(),
            seen is Some ==> state@.0.element().1,
            seen is Some ==> seen.unwrap().0 <= state@.0.element().0,
            held is Some ==> forall|e: Entry| #[trigger] held->0.multiset().count(e) > 0
                ==> e.0 <= state@.0.element().0,
            self.first() <= state@.0.element().0,
            state@.0.element().2 <= MAX_COUNT,
            state@.0.element().1 ==> state@.1 is Some && state@.1->0.instance_id() == self.id()
                && final(vs)@ == state@.1->0.element().1
                && state@.1->0.element().0 == state@.0.element().0,
        opens_invariants [self.count_ns()]
        no_unwind
    )]
    #[inline]
    pub fn count(&self) -> u64 {
        proof_decl! {
            let tracked mut out: Option<CountMachine::closed_at> = None;
            let tracked mut state: Option<CountMachine::state_at> = None;
        }
        let v: i64;
        let atomic = padded_get(&self.atomic);
        open_atomic_invariant!(self.inv.borrow().inner() => g => {
            let tracked ((pt, (closed, (count, (mut log, slog)))), current) = g;
            proof {
                self.agree(&current, &*cursor, vs@);
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
            }
            let ghost old_vs = vs@;
            proof {
                if let Some(s) = seen {
                    self.instance.borrow().witness_logged(s.0, s.1, &log, w.tracked_unwrap());
                    pt.get_timestamp_monotonic(old_vs, s.1);
                }
            }
            let (x, Ghost(ld)) = atomic.load(
                Ordering::SeqCst,
                Tracked(vs),
                Tracked(&pt),
            );
            v = x;
            proof {
                if current@.is_some() {
                    let frame = current@.unwrap();
                    assert(pt.hist().contains_timestamp(ld.timestamp));
                    assert(ld.timestamp == frame.0);
                    let tm = choose|tm: nat|
                        contiguous(pt.hist(), self.first(), tm)
                            && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
                    assert(pt.hist().contains_timestamp(tm));
                    assert(tm == ld.timestamp);
                    lemma_decode(closed.value(), count.value(), x);
                }
                assert(pt.hist().contains_timestamp(ld.timestamp));
                assert(pt.hist().value(ld.timestamp) == x);
                let (c, n) = choose|c: bool, n: nat|
                    #[trigger] slog.value().contains((ld.timestamp, c, n)) && pt.hist().value(ld.timestamp) as int == encode(c, n)
                        && n <= MAX_COUNT;
                lemma_decode(c, n, x);
                if current@.is_some() {
                    lemma_encode_inj(c, n, closed.value(), count.value());
                }
                if let Some(s) = seen {
                    assert(pt.hist().contains_timestamp(s.0));
                    assert(pt.hist().value(s.0) < 0);
                    assert(s.0 <= ld.timestamp);
                    assert(pt.hist().value(ld.timestamp) < 0);
                }
                if let Some(h) = held {
                    self.instance.borrow().entries_seen(h.multiset(), h);
                    assert forall|e: Entry| #[trigger] h.multiset().count(e) > 0 implies e.0 <= ld.timestamp by {
                        self.instance@.atomic().get_timestamp_loc(pt, e.1);
                        pt.get_timestamp_monotonic(old_vs, e.1);
                    }
                    self.instance.borrow().count_sees(h.multiset(), (ld.timestamp, c, n), h, &slog);
                }
                let tracked st = self.instance.borrow().witness_state((ld.timestamp, c, n), &slog);
                state = Some(st);
                let ghost tm = choose|tm: nat|
                    contiguous(pt.hist(), self.first(), tm)
                        && #[trigger] pt.hist().value(tm) as int == encode(closed.value(), count.value());
                assert(self.first() <= ld.timestamp);
                if x < 0 {
                    let tracked nw = self.instance.borrow().record_closed(ld.timestamp, vs@, &mut log);
                    out = Some(nw);
                }
            }
            proof {
                self.instance@.atomic().get_timestamp_loc(pt, vs@);
                g = ((pt, (closed, (count, (log, slog)))), current);
            }
        });
        proof_decl! { let tracked state = (state.tracked_unwrap(), out); }
        proof_with! { |= Tracked(state) }
        (v & i64::MAX) as u64
    }
}

#[verus_verify]
impl<'a> Leaving<'a> {
    /// Holds no entries yet.
    #[verus_spec(leaving =>
        with Ghost(held_ns): Ghost<int> -> handle: Tracked<LeavingHandle>
        requires
            count.wf(), count.shared(),
            held_ns != count.count_ns(),
            held_ns != count.authority_ns(),
            held_ns != count.issuer_ns(),
        ensures
            leaving.wf(),
            leaving.id() == count.id(),
            leaving.held_ns() == held_ns,
            leaving.count_ns() == count.count_ns(),
            handle@.id() == leaving.handle_id(),
            handle@@.0 == 0,
            handle@@.1.instance_id() == count.id(),
            handle@@.1.multiset() == Multiset::<Entry>::empty(),
        opens_invariants none
        no_unwind
    )]
    pub fn new(count: &'a ClosableCount) -> Self {
        proof_decl! { let tracked none = count.no_entries(); }
        let (held, _handle) = verus_exec_expr! {
            NamespacedCell::new(0, Tracked(none), Ghost(HeldPred { id: count.id() }), Ghost(held_ns))
        };
        proof_with! { |= _handle }
        Leaving { count, held }
    }

    /// Holds `entries` more.
    #[verus_spec(
        with Tracked(more): Tracked<CountMachine::entries_multiset>, Tracked(handle): Tracked<&mut LeavingHandle>
        requires
            self.wf(),
            more.instance_id() == self.id(),
            more.multiset().len() == entries,
            old(handle).id() == self.handle_id(),
        ensures
            final(handle).id() == old(handle).id(),
            final(handle)@.0 == old(handle)@.0 + entries,
            final(handle)@.0 == final(handle)@.1.multiset().len(),
            final(handle)@.1.instance_id() == self.id(),
            final(handle)@.1.multiset() == old(handle)@.1.multiset().add(more.multiset()),
        opens_invariants [self.held_ns()]
        no_unwind
    )]
    #[inline]
    pub fn add(&self, entries: u64) {
        proof_decl! { let tracked none = self.count.no_entries(); }
        let (n, _tokens) =
            verus_exec_expr! { self.held.replace(0, Tracked(none), Tracked(&mut *handle)) };
        proof_decl! {
            let tracked tokens = _tokens.get();
            let tracked tokens = self.count.instance.borrow().join_entries(tokens.multiset(), more.multiset(), tokens, more);
        }
        // The tokens stand for entries that are in, and fewer than 2^63 are, so the sum fits.
        proof! { self.count.instance.borrow().entries_bounded(tokens.multiset(), &tokens); }
        let _ = verus_exec_expr! { self.held.replace(n + entries, Tracked(tokens), Tracked(&mut *handle)) };
    }

    /// The entries held and not yet left.
    #[verus_spec(n =>
        with Tracked(handle): Tracked<&LeavingHandle>
        requires
            self.wf(),
            handle.id() == self.handle_id(),
        ensures
            n == handle@.0,
            n == handle@.1.multiset().len(),
        opens_invariants [self.held_ns()]
        no_unwind
    )]
    #[inline]
    pub fn held(&self) -> u64 {
        verus_exec_expr! { self.held.get(Tracked(handle)) }
    }

    /// Leaves the held entries now and holds none, so the drop leaves nothing more.
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(handle): Tracked<&mut LeavingHandle>
            -> receipt: Tracked<CountMachine::left>
        requires
            self.wf(),
            old(handle).id() == self.handle_id(),
        ensures
            final(vs)@.contains(old(vs)@),
            receipt@.instance_id() == self.id(),
            receipt@.count() == old(handle)@.0,
            receipt@.count() <= MAX_COUNT,
            receipt@.count() == old(handle)@.1.multiset().len(),
            final(handle)@.0 == 0,
            final(handle)@.1.multiset() == Multiset::<Entry>::empty(),
            final(handle).id() == old(handle).id(),
        opens_invariants [self.held_ns(), self.count_ns()]
        no_unwind
    )]
    // Not under rustdoc, so the documented API stays the plain one.
    #[cfg_attr(
        not(doc),
        allow(
            clippy::unused_unit,
            reason = "Verus returns the ghost output beside this unit, which needs the tail expression"
        )
    )]
    #[inline]
    pub fn leave_now(&self) {
        proof_decl! {
            let tracked none = self.count.no_entries();
            let tracked receipt: CountMachine::left;
        }
        let (n, _tokens) =
            verus_exec_expr! { self.held.replace(0, Tracked(none), Tracked(&mut *handle)) };
        proof! { self.count.instance.borrow().entries_bounded(_tokens@.multiset(), _tokens.borrow()); }
        proof_with! { Tracked(vs), Tracked(&mut None), _tokens => Tracked(receipt) }
        self.count.leave(n);
        proof_with! { |= Tracked(receipt) }
        ()
    }

    /// Holds none: the held entries stay in the count.
    #[verus_spec(
        with Tracked(handle): Tracked<&mut LeavingHandle> -> kept: Tracked<CountMachine::entries_multiset>
        requires
            self.wf(),
            old(handle).id() == self.handle_id(),
        ensures
            kept@.instance_id() == self.id(),
            kept@ == old(handle)@.1,
            kept@.multiset().len() == old(handle)@.0,
            final(handle)@.0 == 0,
            final(handle)@.1.multiset() == Multiset::<Entry>::empty(),
            final(handle).id() == old(handle).id(),
        opens_invariants [self.held_ns()]
        no_unwind
    )]
    // Not under rustdoc, so the documented API stays the plain one.
    #[cfg_attr(
        not(doc),
        allow(
            clippy::unused_unit,
            reason = "Verus returns the ghost output beside this unit, which needs the tail expression"
        )
    )]
    #[inline]
    pub fn keep(&self) {
        proof_decl! { let tracked none = self.count.no_entries(); }
        let (_, _kept) =
            verus_exec_expr! { self.held.replace(0, Tracked(none), Tracked(&mut *handle)) };
        proof_with! { |= _kept }
        ()
    }
}

#[verus_verify]
impl Default for ClosableCount {
    #[verus_spec(count =>
        ensures
            count.wf(),
            count.count_ns() == 0,
            count.authority_ns() == 1,
            count.issuer_ns() == 2, count.shared(),
    )]
    fn default() -> Self {
        proof_with! { Ghost(0), Ghost(1), Ghost(2), Ghost(false) => _ }
        Self::new()
    }
}
