// verus: proven
//! A queue holder takes a pending drain with one read-modify-write.

#[cfg(verus_keep_ghost)]
use super::contracts::history::{advance, append, authority, chained, save, snapshot};
use core::sync::atomic::Ordering;
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{ReleaseOwner, claim_history};
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::exclusive::ExclusiveRA;
use vstd::thread::IsThread;

verus! {

broadcast use {group_view_history,
euhedral_weak_memory::thread_view::group_thread_view_axioms};

pub type History = AtomicHistory<bool>;
type Current = Option<ExclusiveRA<History>>;
pub type Record = Resource<Ledger>;

/// The invariant owns the current history. Publishers and consumers retain
/// snapshots that must agree with it at all shared timestamps.
#[allow(dead_code, reason = "only the erased signal ledger reads these fields")]
pub ghost struct Ledger {
    pub current: Current,
    pub saved: Set<History>,
}

pub open spec fn extends(history: History, earlier: History) -> bool {
    forall|t: nat| #[trigger] earlier.get(t).is_some() ==> history.get(t) == earlier.get(t)
}

impl ResourceAlgebra for Ledger {
    open spec fn valid(self) -> bool {
        match self.current {
            None => true,
            Some(ExclusiveRA::Invalid) => false,
            Some(ExclusiveRA::Exclusive(h)) =>
                forall|s: History| #[trigger] self.saved.contains(s) ==> extends(h, s),
        }
    }

    open spec fn op(a: Self, b: Self) -> Self {
        Self { current: Current::op(a.current, b.current), saved: a.saved.union(b.saved) }
    }

    proof fn commutative(a: Self, b: Self) {
        Current::commutative(a.current, b.current);
        assert(a.saved.union(b.saved) =~= b.saved.union(a.saved));
    }

    proof fn associative(a: Self, b: Self, c: Self) {
        Current::associative(a.current, b.current, c.current);
        assert(a.saved.union(b.saved.union(c.saved)) =~= a.saved.union(b.saved).union(c.saved));
    }

    proof fn valid_op(a: Self, b: Self) {
        if let Some(ExclusiveRA::Exclusive(h)) = a.current {
            assert(b.current.is_none());
            assert forall|s: History| #[trigger] a.saved.contains(s) implies extends(h, s) by {
                assert(Self::op(a,b).saved.contains(s));
            }
        }
    }
}

type Key = (AtomicPointsTo<bool>, Loc, bool);
type State = (AtomicPointsTo<bool>, Record);

struct Pending;

impl InvariantPredicate<Key, State> for Pending {
    open spec fn inv(key: Key, state: State) -> bool {
        &&& state.0.loc() == key.0.loc()
        &&& state.1.loc() == key.1
        &&& key.2 ==> chained(state.0.hist())
        &&& state.1.value() == authority(state.0.hist())
    }
}

pub(super) struct DrainSignal<const CHAIN: bool = false> {
    flag: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased access to the flag history")]
    invariant: Tracked<ObjectiveInvariant<Key, State, Pending>>,
}

pub(super) type Read = (Event, nat, bool, AtomicHistory<bool>);
pub(super) type Poll = (Read, Option<Event>, Option<(History, (nat, bool))>);
pub(super) type Exchange = (bool, Ghost<(Event, UpdateData, AtomicHistory<bool>)>, Tracked<Record>);
pub(super) type Start<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<(Option<Event>, Poll, ThreadView)>, Tracked<Option<Record>>);
pub(super) type Retry<'a, T> = (Option<ClaimGuard<'a, T>>, Ghost<(Event, Event, Poll)>);
pub(super) type Prior = (Ghost<Event>, IsThread);

impl<const CHAIN: bool> DrainSignal<CHAIN> {
    pub(super) closed spec fn timestamp(&self, view: ThreadView) -> Option<nat> {
        self.invariant@.constant().0.get_timestamp(view)
    }

    pub(super) closed spec fn id(&self) -> Loc {
        self.invariant@.constant().1
    }

    pub(super) open spec fn recorded(&self, saved: Record, t: nat, value: bool, msg: ThreadView) -> bool {
        &&& saved.loc() == self.id()
        &&& exists|h: History| saved.value() == #[trigger] snapshot(h) && h.get(t) == Some((value, msg))
    }

    /// The posted snapshot belongs to the history before this exchange.
    /// A gap after the read would contradict the chain of exchanges.
    proof fn post_precedes_swap(
        &self, tracked log: &mut Record, tracked record: &Record,
        history: History, t: nat, msg: ThreadView, source: nat,
    )
        requires
            old(log).loc() == self.id(), old(log).value() == authority(history),
            self.recorded(*record, t, true, msg), chained(history),
            history.get(source).is_some(), !history.contains_timestamp(source + 1),
        ensures *final(log) == *old(log), t <= source,
    {
        let h = choose|h: History| record.value() == #[trigger] snapshot(h)
            && h.get(t) == Some((true, msg));
        log.validate_2(record);
        assert(Ledger::op(log.value(), record.value()).saved.contains(h));
        assert(extends(history, h));
        assert(history.get(t).is_some());
        if source < t { assert(history.get(source + 1).is_some()); }
    }

    pub(super) proof fn acquires(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked posted: &Record, tracked taken: &Record,
        t: nat, msg: ThreadView, history: History, source: nat,
    )
        requires CHAIN || t == source, self.recorded(*posted, t, true, msg),
            taken.loc() == self.id(), taken.value() == snapshot(history),
            t <= source, history.get(source).is_some(),
        ensures history.thread_view(source).contains(msg),
            t == source ==> history.get(source) == Some((true, msg)),
        opens_invariants any
    {
        use_type_invariant(self);
        let earlier = choose|h: History| posted.value() == #[trigger] snapshot(h) && h.get(t) == Some((true, msg));
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => state => {
            state.1.validate_2(posted);
            state.1.validate_2(taken);
            assert(Ledger::op(state.1.value(), posted.value()).saved.contains(earlier));
            assert(Ledger::op(state.1.value(), taken.value()).saved.contains(history));
            assert(extends(state.0.hist(), earlier));
            assert(extends(state.0.hist(), history));
            assert(state.0.hist().get(t).is_some() && state.0.hist().get(source).is_some());
        });
    }

    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.invariant@.constant().0.loc() == self.flag.loc() && self.invariant@.constant().2 == CHAIN
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.flag.loc()
    }

    #[inline]
    pub(super) fn new() -> Self {
        let (flag, Tracked(points), _, _) = PAtomicWeakBool::new(false);
        let tracked log = Record::alloc(authority(points.hist()));
        let tracked invariant = ObjectiveInvariant::<_, _, Pending>::new((points, log.loc(), CHAIN), (points, log), 0);
        DrainSignal { flag, invariant: Tracked(invariant) }
    }

    #[inline]
    pub(super) fn observe(
        &self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((value, read, thread): (bool, Ghost<Read>, Tracked<IsThread>))
        ensures
            read@.0.kind() == (EventKind::Load { location: self.loc(), source: read@.1 }),
            self.timestamp(old(view)@) matches Some(time) ==> time <= read@.1,
            read@.2 == value,
            read@.3.get_value(read@.1) == Some(value),
            records(*old(order), *final(order), thread@, read@.0),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let value;
        let ghost receipt;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (pending, Ghost(load), Ghost(event), Tracked(id)) =
                self.flag.load_sc_event(order, Tracked(view), Tracked(&state.0));
            value = pending;
            proof {
                receipt = (event, load.timestamp, pending, state.0.hist());
                thread = id;
            }
        });
        (value, Ghost(receipt), Tracked(thread))
    }

    #[inline]
    pub(super) fn post(
        &self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((event, thread, saved): (Ghost<Event>, Tracked<IsThread>, Tracked<Record>))
        requires !CHAIN,
        ensures
            records(*old(order), *final(order), thread@, event@),

            event@.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == self.loc() && seq_cst
                && self.recorded(saved@, timestamp, true, final(view)@)
                && self.timestamp(final(view)@).is_some()
                && timestamp <= self.timestamp(final(view)@).unwrap(),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let ghost receipt;
        let tracked thread;
        let tracked saved;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost prior_hist = state.0.hist();
            let (_, Ghost(event), Tracked(id)) = self.flag.store_event(
                true, Ordering::SeqCst, order, Tracked(view), Tracked(&mut state.0),
            );
            proof {
                advance(&mut state.1, prior_hist, state.0.hist());
                saved = save(&mut state.1, state.0.hist());
                receipt = event;
                thread = id;
            }
        });
        (Ghost(receipt), Tracked(thread), Tracked(saved))
    }

    pub(super) open spec fn observed<'a, T>(
        &self, slot: &ClaimCell<T>, prior: Option<Event>, next: Option<ClaimGuard<'a, T>>, poll: Poll,
    ) -> bool {
        let (read, attempt, failure) = poll;
        &&& read.0.occurred() && read.0.execution() == execution()
        &&& read.0.kind() == (EventKind::Load { location: self.loc(), source: read.1 })
        &&& read.3.get_value(read.1) == Some(read.2)
        &&& attempt.is_some() == read.2
        &&& prior.is_some() ==> sequenced_before(prior.unwrap(), read.0)
        &&& next.is_some() ==> read.2 && next.unwrap().active()
            && next.unwrap().cell() == slot && slot.valid(*next.unwrap().payload_value())
        &&& attempt matches Some(event) ==> {
            &&& event.occurred() && event.execution() == execution()
            &&& sequenced_before(read.0, event)
            &&& prior.is_some() ==> sequenced_before(prior.unwrap(), event)
            &&& next.is_none() ==> (event.kind() matches EventKind::FailedCas { location, source }
                && location == slot.location()
                && failure.is_some()
                && claim_history(failure.unwrap().0, failure.unwrap().1)
                && failure.unwrap().0.get_value(source) == Some(true))
        }
    }

    #[inline]
    fn poll<'a, T, A: FnOnce()>(
        &self, slot: &'a ClaimCell<T>, prepare: impl FnOnce() -> A, order: &mut LocalOrder,
        Tracked(prior): Tracked<Option<Prior>>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((next, poll): (Option<ClaimGuard<'a, T>>, Ghost<Poll>))
        requires
            slot.wf(), slot.shared_access(),
            prior matches Some((event, thread)) ==> old(order).last() == Some(event@)
                && event@.thread() == thread@,
            prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
        ensures
            final(view)@.contains(old(view)@),
            self.timestamp(old(view)@) matches Some(time) ==> time <= poll@.0.1,
            self.observed(slot, if prior.is_some() { Some(prior.unwrap().0@) } else { None }, next, poll@),
    {
        let (pending, Ghost(read), Tracked(reader)) = self.observe(order, Tracked(view));
        proof {
            if prior.is_some() {
                prior.tracked_unwrap().1.agrees(reader);
            }
        }
        if !pending {
            return (None, Ghost((read, None, None)));
        }
        let after = prepare();
        let (guard, Ghost(attempt), Tracked(contender), Tracked(failed)) =
            slot.try_claim_event(order, Tracked(view));
        let ghost mut failure = None;
        proof {
            if failed.is_some() {
                slot.failure_witness_identity(failed.unwrap(), attempt);
                failure = Some(slot.read_failed_source(
                    create_open_invariant_credit(), failed.tracked_borrow(), attempt,
                ));
            }
            reader.agrees(contender);
            if prior.is_some() {
                sequenced_before_transitive(prior.unwrap().0@, read.0, attempt);
            }
        }
        if guard.is_some() { after(); }
        (guard, Ghost((read, Some(attempt), failure)))
    }

}

}

#[verus_verify]
impl<const CHAIN: bool> DrainSignal<CHAIN> {
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(posted): Tracked<Option<(&Record, Ghost<nat>, Ghost<ThreadView>)>>
        requires
            posted matches Some((record, t, msg)) ==> CHAIN && self.recorded(*record, t@, true, msg@),
        ensures
            posted matches Some((_, t, _)) ==> t@ <= result.1@.1.load_timestamp,
            result.2@.loc() == self.id(), result.2@.value() == snapshot(result.1@.2),
            self.recorded(result.2@, result.1@.1.load_timestamp + 1, value, result.1@.1.store_message_view),
            self.timestamp(final(view)@).is_some(),
            self.timestamp(final(view)@).unwrap() >= result.1@.1.load_timestamp + 1,
            final(view)@.contains(old(view)@),
            final(view)@.contains(result.1@.1.load_message_view),
            result.1@.1.store_message_view.contains(old(view)@),
            result.1@.2.get(result.1@.1.load_timestamp) == Some((result.0, result.1@.1.load_message_view)),
            result.1@.2.get(result.1@.1.load_timestamp + 1) == Some((value, result.1@.1.store_message_view)),
            result.1@.0.occurred(), result.1@.0.execution() == execution(),
            result.1@.0.kind() == (EventKind::Write {
                location: self.loc(), timestamp: result.1@.1.load_timestamp + 1, seq_cst: true,
            }),
            result.1@.2.get_value(result.1@.1.load_timestamp) == Some(result.0),
            result.1@.2.get_value(result.1@.1.load_timestamp + 1) == Some(value),
            result.1@.1.store_message_view.contains_strict(result.1@.1.load_message_view),
    )]
    #[inline]
    pub(super) fn exchange(&self, value: bool) -> Exchange {
        verus_exec_expr! {{
            proof { use_type_invariant(self); }
            let previous;
            let mut order = LocalOrder::begin();
            let ghost receipt;
            let tracked saved;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let ghost prior_hist = state.0.hist();
                let (prior, Ghost(update), Ghost(event), _) =
                    self.flag.swap_sc_event(value, &mut order, Tracked(&mut *view), Tracked(&mut state.0));
                previous = prior;
                proof {
                    if posted.is_some() {
                        let tracked (record, t, msg) = posted.tracked_unwrap();
                        self.post_precedes_swap(&mut state.1, record, prior_hist, t@, msg@, update.load_timestamp);
                    }
                    if CHAIN {
                        append(prior_hist, update.load_timestamp, value, update.store_message_view);
                    }
                    advance(&mut state.1, prior_hist, state.0.hist());
                    receipt = (event, update, state.0.hist());
                    saved = save(&mut state.1, state.0.hist());
                }
            });
            (previous, Ghost(receipt), Tracked(saved))
        }}
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            !CHAIN,
            slot.wf(), slot.shared_access(),
            prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
        ensures
            final(view)@.contains(old(view)@),
            self.observed(slot, result.1@.0, result.0, result.1@.1),
            result.1@.0.is_some() == post,
            result.1@.2.contains(old(view)@),
            result.1@.0 matches Some(event) ==> event.occurred() && event.execution() == execution()
                && (event.kind() matches EventKind::Write { location, timestamp, seq_cst }
                    && location == self.loc() && seq_cst && timestamp <= result.1@.1.0.1
                    && result.2@.is_some() && self.recorded(result.2@.unwrap(), timestamp, true, result.1@.2)),
    )]
    #[inline]
    pub(super) fn start<'a, T, A: FnOnce()>(
        &self,
        slot: &'a ClaimCell<T>,
        post: bool,
        prepare: impl FnOnce() -> A,
    ) -> Start<'a, T> {
        verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let tracked mut saved = None;
            let tracked mut prior = None;
            let ghost mut written = None;
            if post {
                let (_event, Tracked(id), Tracked(record)) = self.post(&mut order, Tracked(&mut *view));
                proof { saved = Some(record); prior = Some((_event, id)); written = Some(_event@); }
            }
            let ghost sent = view@;
            let (guard, Ghost(poll)) = self.poll(slot, prepare, &mut order, Tracked(prior), Tracked(&mut *view));
            (guard, Ghost((written, poll, sent)), Tracked(saved))
        }}
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            released.requires(()), prepare.requires(()),
            forall|a: A| #[trigger] prepare.ensures((), a) ==> a.requires(()),
            slot.wf(), slot.shared_access(), held.active(), held.cell() == slot,
            slot.valid(*held.payload_value()),
            slot.valid_release(*held.payload_value(), Some(ReleaseOwner::standalone())),
        ensures
            final(view)@.contains(old(view)@),
            released.ensures((), ()),
            self.observed(slot, Some(result.1@.1), result.0, result.1@.2),
            self.timestamp(old(view)@) matches Some(t) ==> t <= result.1@.2.0.1,
            result.1@.0.occurred(), result.1@.1.occurred(),
            result.1@.0.execution() == execution(), result.1@.1.execution() == execution(),
            result.1@.1.kind() == EventKind::Fence,
            sequenced_before(result.1@.0, result.1@.1),
            result.1@.0.kind() matches EventKind::Write { location, timestamp, seq_cst }
                && location == slot.location() && held.claim_timestamp() < timestamp && !seq_cst
                && (result.1@.2.0.2 && result.0.is_none() ==> {
                    let cut = result.1@.2.2.unwrap().1;
                    cut.1 || timestamp < cut.0
                }),
    )]
    #[inline]
    pub(super) fn retry<'a, T, A: FnOnce()>(
        &self,
        slot: &'a ClaimCell<T>,
        held: ClaimGuard<'a, T>,
        released: impl FnOnce(),
        prepare: impl FnOnce() -> A,
    ) -> Retry<'a, T> {
        verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let (Ghost(unlock), _fence, Tracked(id), Tracked(release_view), _) =
                held.release_seq_cst_event(&mut order);
            proof { *view = view.join(release_view); }
            released();
            let (guard, Ghost(poll)) = self.poll(slot, prepare, &mut order,
                Tracked(Some((_fence, id))), Tracked(&mut *view));
            proof {
                if poll.0.2 && guard.is_none() {
                    if let EventKind::Write { timestamp, .. } = unlock.kind() {
                        let (claims, cut) = poll.2.unwrap();
                        if !cut.1 && cut.0 <= timestamp {
                            if let EventKind::FailedCas { source, .. } = poll.1.unwrap().kind() {
                                euhedral_data_structures::sync::failure_precedes_free_tip(claims, cut.0, source);
                                retry_after_fence(unlock, _fence@, poll.1.unwrap(), slot.location(), timestamp, source);
                            }
                        }
                    }
                }
            }
            (guard, Ghost((unlock, _fence@, poll)))
        }}
    }
}
