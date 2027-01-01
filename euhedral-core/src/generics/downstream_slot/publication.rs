// verus: proven
//! One writer publishes an immutable receiver. One successful clear owns notification.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::thread::IsThread;

#[cfg(verus_keep_ghost)]
#[path = "verus/order.rs"]
pub mod order;

verus! {

broadcast use group_view_history;

type Point = AtomicPointsTo<bool>;
type Posted = Option<(nat, ThreadView)>;
pub type Writer = GhostVar<Posted>;
pub type Notice = GhostVar<()>;
type First = (CellId, nat, Loc);
type Entry = (Point, Option<Writer>);

struct Admission;

impl InvariantPredicate<First, Entry> for Admission {
    open spec fn inv(key: First, state: Entry) -> bool {
        let h = state.0.hist();
        &&& state.0.loc() == key.0
        &&& h.get_value(key.1) == Some(false)
        &&& forall|t: nat| #[trigger] h.get_value(t) == Some(false) ==> t == key.1
        &&& state.1.is_some() == !h.contains_timestamp(key.1 + 1)
        &&& state.1 matches Some(w) ==> w.id() == key.2 && w@.is_none()
    }
}

struct Once {
    word: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased one-shot permission")]
    inv: Tracked<ObjectiveInvariant<First, Entry, Admission>>,
}

type Attempt = (bool, Ghost<Event>, Tracked<IsThread>, Tracked<Option<Writer>>);

impl Once {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool { self.inv@.constant().0 == self.word.loc() }

    const fn new(Tracked(writer): Tracked<Writer>) -> (out: Self)
        requires writer@.is_none(),
        ensures out.inv@.constant().2 == writer.id(),
    {
        let (word, Tracked(pt), _, Ghost(first)) = PAtomicWeakBool::new(false);
        let tracked inv = ObjectiveInvariant::new((word.loc(), first, writer.id()), (pt, Some(writer)), 0);
        Once { word, inv: Tracked(inv) }
    }

    #[inline]
    fn win(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((success, event, thread, permit): Attempt)
        ensures
            records(*old(order), *final(order), thread@, event@),
            final(view)@.contains(old(view)@),
            success == permit@.is_some(),
            permit@ matches Some(w) ==> w.id() == self.inv@.constant().2 && w@.is_none(),
            success ==> event@.kind() == (EventKind::Write {
                location: self.word.loc(), timestamp: self.inv@.constant().1 + 1, seq_cst: true,
            }),
            !success ==> (event@.kind() matches EventKind::FailedCas { location, source }
                && location == self.word.loc() && source != self.inv@.constant().1),
    {
        proof { use_type_invariant(self); }
        let outcome;
        let ghost event;
        let tracked thread;
        let tracked permit;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost h = state.0.hist();
            let (cas, Ghost(up), Ghost(e), Tracked(id)) = self.word.compare_exchange_sc_event(
                false, true, order, Tracked(view), Tracked(&mut state.0),
            );
            outcome = cas;
            proof {
                event = e;
                thread = id;
                let t = up.load_timestamp;
                if cas.is_ok() {
                    assert(h.get_value(t) == Some(false));
                    assert forall|s: nat| #[trigger] state.0.hist().get_value(s) == Some(false)
                        implies s == self.inv@.constant().1 by {
                        assert(h.get_value(s) == Some(false));
                    }
                    permit = Some(state.1.tracked_take());
                } else {
                    assert(h.get_value(t) == Some(true));
                    permit = None;
                }
            }
        });
        (outcome.is_ok(), Ghost(event), Tracked(thread), Tracked(permit))
    }

    #[inline]
    fn read(&self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>) -> ((value, receipt): (bool, Ghost<(Point, LoadData)>))
        requires order == Ordering::Acquire || order == Ordering::Relaxed,
        ensures receipt@.0.loc() == self.word.loc(), receipt@.1.order == order,
            order == Ordering::Acquire ==> load_acquire(receipt@.0, old(view)@, final(view)@,
                value, receipt@.1.timestamp, receipt@.1.message_view),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (v, Ghost(r)) = self.word.load(order, Tracked(view), Tracked(&state.0));
            result = (v, Ghost((state.0, r)));
        });
        result
    }
}

#[allow(dead_code, reason = "only the erased publication stamp uses these states")]
pub ghost enum Seal {
    Fresh,
    Published(nat, ThreadView),
    Invalid,
}

/// The only update changes an exclusive blank stamp to a persistent agreement.
impl ResourceAlgebra for Seal {
    open spec fn valid(self) -> bool { !(self is Invalid) }

    open spec fn op(a: Self, b: Self) -> Self {
        if a is Published && a == b { a } else { Seal::Invalid }
    }

    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}

pub type Stamp = Resource<Seal>;
type LiveKey = (CellId, Loc, Loc, Loc, nat);
type LiveState = (Point, (GhostVarAuth<Posted>, (Option<Notice>, Stamp)));

struct Published;

impl InvariantPredicate<LiveKey, LiveState> for Published {
    open spec fn inv(key: LiveKey, state: LiveState) -> bool {
        let h = state.0.hist();
        &&& state.0.loc() == key.0 && state.1.0.id() == key.1
        &&& h.get_value(key.4) == Some(false)
        &&& state.1.1.1.loc() == key.3
        &&& state.1.1.1.value() == order::seal(state.1.0@)
        &&& state.1.1.0 matches Some(n) ==> n.id() == key.2
        &&& forall|t: nat| #[trigger] h.get_value(t) == Some(true) ==> {
            &&& state.1.0@ == Some((t, h.thread_view(t)))
            &&& !h.contains_timestamp(t + 1) ==> state.1.1.0.is_some()
        }
        &&& state.1.0@.is_none() ==> state.1.1.0.is_some()
    }
}

pub struct Publication {
    attached: Once,
    complete: Once,
    live: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased publication history")]
    inv: Tracked<ObjectiveInvariant<LiveKey, LiveState, Published>>,
}

#[allow(dead_code, reason = "used only in erased receipts")]
pub type Access = (Event, AtomicHistory<bool>);
#[allow(dead_code, reason = "used only in erased receipts")]
pub type Post = (Access, Event, bool, Option<Access>, ThreadView);
#[allow(dead_code, reason = "used only in erased receipts")]
pub type Finish = (Event, Option<Access>, Option<ThreadView>);
type Clear = (bool, Ghost<(Access, Option<ThreadView>)>, Tracked<Option<Notice>>, Tracked<IsThread>, Tracked<Option<Stamp>>);
type Observation = (Ghost<(Point, LoadData, Posted)>, Tracked<Option<Stamp>>);

pub open spec fn actual(event: Event) -> bool {
    event.occurred() && event.execution() == execution()
}

pub open spec fn sc_write(event: Event, loc: CellId) -> bool {
    actual(event) && (event.kind() matches EventKind::Write { location, timestamp, seq_cst }
        && location == loc && seq_cst)
}

impl Publication {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.inv@.constant().0 == self.live.loc() && self.inv@.constant().1 == self.attached.inv@.constant().2
    }

    pub closed spec fn attachment(&self) -> CellId { self.attached.word.loc() }
    pub closed spec fn completion(&self) -> CellId { self.complete.word.loc() }
    pub closed spec fn live_location(&self) -> CellId { self.live.loc() }
    pub closed spec fn writer(&self) -> Loc { self.inv@.constant().1 }
    pub closed spec fn notice(&self) -> Loc { self.inv@.constant().2 }

    pub closed spec fn publication(&self) -> Loc { self.inv@.constant().3 }
    pub closed spec fn live_start(&self) -> nat { self.inv@.constant().4 }
    pub closed spec fn completion_start(&self) -> nat { self.complete.inv@.constant().1 }

    pub const fn new() -> Self {
        let tracked (authority, writer) = GhostVarAuth::<Posted>::new(None);
        let tracked (_, closer) = GhostVarAuth::<Posted>::new(None);
        let tracked (_, notice) = GhostVarAuth::new(());
        let tracked stamp = order::fresh();
        let attached = Once::new(Tracked(writer));
        let complete = Once::new(Tracked(closer));
        let (live, Tracked(pt), _, Ghost(first)) = PAtomicWeakBool::new(false);
        let tracked inv = ObjectiveInvariant::new(
            (live.loc(), authority.id(), notice.id(), stamp.loc(), first),
            (pt, (authority, (Some(notice), stamp))), 0,
        );
        Publication { attached, complete, live, inv: Tracked(inv) }
    }

    #[inline]
    fn install(&self, order: &mut LocalOrder, Tracked(writer): Tracked<Writer>, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((access, thread, stamp): (Ghost<Access>, Tracked<IsThread>, Tracked<Stamp>))
        requires writer.id() == self.writer(), writer@.is_none(),
        ensures
            records(*old(order), *final(order), thread@, access@.0), sc_write(access@.0, self.live_location()),
            access@.1.get(order::written(access@.0)) == Some((true, final(view)@)),
            stamp@.loc() == self.publication(), stamp@.value() == Seal::Published(order::written(access@.0), final(view)@),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let ghost access;
        let tracked stamp;
        let tracked thread;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost h = state.0.hist();
            let (Ghost(write), Ghost(e), Tracked(id)) = self.live.store_event(true, Ordering::SeqCst, order, Tracked(view), Tracked(&mut state.0));
            proof {
                access = (e, state.0.hist());
                thread = id;
                state.1.0.agree(&writer);
                let tracked mut right = writer;
                state.1.0.update(&mut right, Some((write.timestamp, view@)));
                stamp = order::publish(&mut state.1.1.1, write.timestamp, view@);
                assert forall|t: nat| #[trigger] state.0.hist().get_value(t) == Some(true) implies t == write.timestamp by {
                    if t != write.timestamp { assert(h.get_value(t) == Some(true)); }
                }
            }
        });
        (Ghost(access), Tracked(thread), Tracked(stamp))
    }

    #[inline]
    fn recheck(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((done, event, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        ensures
            final(view)@.contains(old(view)@),
            records(*old(order), *final(order), thread@, event@),
            event@.kind() matches EventKind::Load { location, source }
                && location == self.completion() && done == (source != self.completion_start()),
    {
        proof { use_type_invariant(&self.complete); }
        let out;
        open_atomic_invariant!(self.complete.inv.borrow().inner() => state => {
            let (done, Ghost(load), event, thread) = self.complete.word.load_sc_event(order, Tracked(view), Tracked(&state.0));
            proof { assert(state.0.hist().get_value(load.timestamp) == Some(done)); }
            out = (done, event, thread);
        });
        out
    }

    proof fn transfer(tracked &self, prior: LiveState, tracked state: &mut LiveState, hit: bool, up: UpdateData,
        before: ThreadView, after: ThreadView) -> (tracked token: Option<Notice>)
        requires
            Published::inv(self.inv@.constant(), prior), old(state).1.0 == prior.1.0,
            old(state).1.1.0 == prior.1.1.0, old(state).1.1.1 == prior.1.1.1,
            update_success(prior.0, old(state).0, before, after, hit, false, Ordering::SeqCst, up),
        ensures
            Published::inv(self.inv@.constant(), *final(state)),
            token.is_some() == hit,
            token matches Some(n) ==> n.id() == self.notice() && after.contains(up.load_message_view),
            hit ==> final(state).1.1.1.loc() == self.publication()
                && final(state).1.1.1.value() == Seal::Published(up.load_timestamp, up.load_message_view),
    {
        let t = up.load_timestamp;
        let h = prior.0.hist();
        let tracked notice = if hit {
            assert(h.get_value(t) == Some(true));
            assert(!h.contains_timestamp(t + 1));
            Some(state.1.1.0.tracked_take())
        } else { None };
        assert forall|s: nat| #[trigger] state.0.hist().get_value(s) == Some(true) implies {
            &&& state.1.0@ == Some((s, state.0.hist().thread_view(s)))
            &&& !state.0.hist().contains_timestamp(s + 1) ==> state.1.1.0.is_some()
        } by {
            assert(h.get_value(s) == Some(true));
            if hit { assert(s == t); }
        }
        notice
    }

    pub open spec fn cleared(&self, read: Access, notify: bool, swap: bool) -> bool {
        &&& actual(read.0)
        &&& read.1.get_value(self.live_start()) == Some(false)
        &&& read.1.get_value(order::source(read.0)) == Some(notify)
        &&& swap || notify ==> sc_write(read.0, self.live_location())
            && read.1.get_value(order::written(read.0)) == Some(false)
        &&& !swap && !notify ==> (read.0.kind() matches EventKind::FailedCas { location, source }
            && location == self.live_location())
    }

    #[inline]
    fn clear<const SWAP: bool>(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((notify, read, notice, thread, stamp): Clear)
        ensures
            final(view)@.contains(old(view)@),
            records(*old(order), *final(order), thread@, read@.0.0),
            self.cleared(read@.0, notify, SWAP),
            notify == stamp@.is_some(),
            stamp@ matches Some(r) ==> r.loc() == self.publication()
                && r.value() == Seal::Published(order::source(read@.0.0), read@.1.unwrap()),
            notify == notice@.is_some(), notify == read@.1.is_some(),
            notice@ matches Some(n) ==> n.id() == self.notice() && final(view)@.contains(read@.1.unwrap()),
    {
        proof { use_type_invariant(self); }
        let notify;
        let ghost event;
        let ghost message;
        let tracked stamp;
        let tracked notice;
        let tracked thread;
        if SWAP {
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost prior = state;
                let (hit, Ghost(up), Ghost(e), Tracked(id)) =
                    self.live.swap_sc_event(false, order, Tracked(&mut *view), Tracked(&mut state.0));
                notify = hit;
                proof {
                    event = (e, state.0.hist());
                    thread = id;
                    notice = self.transfer(prior, &mut state, hit, up, old(view)@, view@);
                    stamp = if hit { Some(order::copy(&state.1.1.1)) } else { None };
                    message = if hit { Some(up.load_message_view) } else { None };
                }
            });
        } else {
            let result;
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost prior = state;
                let (cas, Ghost(up), Ghost(e), Tracked(id)) =
                    self.live.compare_exchange_sc_event(true, false, order, Tracked(&mut *view), Tracked(&mut state.0));
                result = cas;
                proof {
                    event = (e, state.0.hist());
                    thread = id;
                    if cas.is_ok() {
                        notice = self.transfer(prior, &mut state, true, up, old(view)@, view@);
                        stamp = Some(order::copy(&state.1.1.1));
                        message = Some(up.load_message_view);
                    } else {
                        notice = None;
                        stamp = None;
                        message = None;
                    }
                }
            });
            notify = result.is_ok();
        }
        (notify, Ghost((event, message)), Tracked(notice), Tracked(thread), Tracked(stamp))
    }
}

} // verus!

verus! {

impl Publication {
    pub open spec fn posted(&self, post: Post, notify: bool) -> bool {
        &&& sc_write(post.0.0, self.live_location())
        &&& post.0.1.get(order::written(post.0.0)) == Some((true, post.4))
        &&& actual(post.1) && sequenced_before(post.0.0, post.1)
        &&& post.1.kind() matches EventKind::Load { location, source } && location == self.completion()
            && post.2 == (source != self.completion_start())
        &&& post.2 == post.3.is_some()
        &&& notify ==> post.2
        &&& post.3 matches Some(event) ==> {
            &&& sequenced_before(post.1, event.0)
            &&& self.cleared(event, notify, false)
        }
    }

    pub open spec fn finished(&self, finish: Finish, result: Option<bool>) -> bool {
        &&& actual(finish.0)
        &&& result.is_some() == finish.1.is_some()
        &&& result == Some(true) <==> finish.2.is_some()
        &&& result.is_none() ==> (finish.0.kind() matches EventKind::FailedCas { location, source }
            && location == self.completion())
        &&& finish.1 matches Some(swap) ==> sc_write(finish.0, self.completion())
            && order::written(finish.0) == self.completion_start() + 1
            && self.cleared(swap, result.unwrap(), true) && sequenced_before(finish.0, swap.0)
    }

    #[inline]
    fn read_live(&self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((value, receipt): (bool, Observation))
        requires order == Ordering::Acquire || order == Ordering::Relaxed,
        ensures receipt.0@.0.loc() == self.live_location(), receipt.0@.1.order == order,
            order == Ordering::Acquire ==> load_acquire(receipt.0@.0, old(view)@, final(view)@,
                value, receipt.0@.1.timestamp, receipt.0@.1.message_view),
            value == receipt.1@.is_some(),
            receipt.1@ matches Some(r) ==> r.loc() == self.publication() && r.value() == order::seal(receipt.0@.2),
            value ==> receipt.0@.2 == Some((receipt.0@.1.timestamp, receipt.0@.1.message_view)),
    {
        proof { use_type_invariant(self); }
        let out;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (value, Ghost(read)) = self.live.load(order, Tracked(view), Tracked(&state.0));
            proof { assert(state.0.hist().get_value(read.timestamp) == Some(value)); }
            let tracked stamp = if value { Some(order::copy(&state.1.1.1)) } else { None };
            out = (value, (Ghost((state.0, read, state.1.0@)), Tracked(stamp)));
        });
        out
    }
}

} // verus!

#[verus_verify]
impl Publication {
    #[inline]
    #[verus_spec(won =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: (Ghost<Event>, Tracked<Option<Writer>>)
        ensures
            final(view)@.contains(old(view)@),
            actual(receipt.0@),
            won == receipt.1@.is_some(),
            won ==> sc_write(receipt.0@, self.attachment()),
            !won ==> (receipt.0@.kind() matches EventKind::FailedCas { location, source } && location == self.attachment()),
            receipt.1@ matches Some(w) ==> w.id() == self.writer() && w@.is_none(),
    )]
    pub fn reserve(&self) -> bool {
        proof! { use_type_invariant(self); }
        let mut order = LocalOrder::begin();
        let (won, _event, _, _permit) =
            verus_exec_expr! { self.attached.win(&mut order, Tracked(view)) };
        proof_with! { |= (_event, _permit) }
        won
    }

    #[inline]
    #[verus_spec(done =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<(Point, LoadData)>
        ensures
            receipt@.0.loc() == self.completion(), receipt@.1.order == Ordering::Acquire,
            load_acquire(receipt@.0, old(view)@, final(view)@, done, receipt@.1.timestamp, receipt@.1.message_view),
    )]
    pub fn is_complete(&self) -> bool {
        let (done, _receipt) =
            verus_exec_expr! { self.complete.read(Ordering::Acquire, Tracked(view)) };
        proof_with! { |= _receipt }
        done
    }

    #[inline]
    #[verus_spec(live =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Observation
        ensures
            receipt.0@.0.loc() == self.live_location(), receipt.0@.1.order == Ordering::Acquire,
            load_acquire(receipt.0@.0, old(view)@, final(view)@, live, receipt.0@.1.timestamp, receipt.0@.1.message_view),
            live == receipt.1@.is_some(),
            receipt.1@ matches Some(r) ==> r.loc() == self.publication() && r.value() == order::seal(receipt.0@.2),
            live ==> receipt.0@.2 == Some((receipt.0@.1.timestamp, receipt.0@.1.message_view))
                && final(view)@.contains(receipt.0@.1.message_view),
    )]
    pub fn observe(&self) -> bool {
        let (live, _receipt) =
            verus_exec_expr! { self.read_live(Ordering::Acquire, Tracked(view)) };
        proof_with! { |= _receipt }
        live
    }

    #[inline]
    #[verus_spec(notify =>
        with Tracked(writer): Tracked<Writer>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: (Ghost<Post>, Tracked<Option<Notice>>, Tracked<Stamp>)
        requires writer.id() == self.writer(), writer@.is_none(),
        ensures self.posted(receipt.0@, notify), notify == receipt.1@.is_some(),
            receipt.1@ matches Some(n) ==> n.id() == self.notice(),
            receipt.2@.loc() == self.publication(), receipt.2@.value() == Seal::Published(order::written(receipt.0@.0.0), receipt.0@.4),
            receipt.0@.4.contains(old(view)@), final(view)@.contains(receipt.0@.4),
    )]
    pub fn publish(&self) -> bool {
        let (notify, _receipt) = verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let (Ghost(store), Tracked(publisher), stamp) = self.install(&mut order, Tracked(writer), Tracked(&mut *view));
            let ghost sent = view@;
            let (done, Ghost(check), Tracked(reader)) = self.recheck(&mut order, Tracked(&mut *view));
            proof { publisher.agrees(reader); }
            if done {
                let (won, Ghost(clear), notice, Tracked(contender), _) = self.clear::<false>(&mut order, Tracked(view));
                proof { reader.agrees(contender); }
                (won, (Ghost((store, check, true, Some(clear.0), sent)), notice, stamp))
            } else {
                (false, (Ghost((store, check, false, None, sent)), Tracked(None), stamp))
            }
        }};
        proof_with! { |= _receipt }
        notify
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: (Ghost<Finish>, Tracked<Option<Notice>>, Tracked<Option<Stamp>>)
        ensures self.finished(receipt.0@, result), (result == Some(true)) == receipt.1@.is_some(),
            (result == Some(true)) == receipt.2@.is_some(),
            receipt.2@ matches Some(r) ==> r.loc() == self.publication()
                && r.value() == Seal::Published(order::source(receipt.0@.1.unwrap().0), receipt.0@.2.unwrap()),
            receipt.1@ matches Some(n) ==> n.id() == self.notice() && final(view)@.contains(receipt.0@.2.unwrap()),
            final(view)@.contains(old(view)@),
    )]
    pub fn finish(&self) -> Option<bool> {
        let (result, _receipt) = verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let (won, Ghost(close), Tracked(closer), _) = self.complete.win(&mut order, Tracked(&mut *view));
            if won {
                let (notify, Ghost(clear), notice, Tracked(reader), stamp) = self.clear::<true>(&mut order, Tracked(view));
                proof { closer.agrees(reader); }
                (Some(notify), (Ghost((close, Some(clear.0), clear.1)), notice, stamp))
            } else {
                (None, (Ghost((close, None, None)), Tracked(None), Tracked(None)))
            }
        }};
        proof_with! { |= _receipt }
        result
    }

    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>
    )]
    pub fn snapshot(&self) -> (bool, bool, bool) {
        verus_exec_expr! {{
            let (attached, _) = self.attached.read(Ordering::Relaxed, Tracked(&mut *view));
            let (done, _) = self.complete.read(Ordering::Relaxed, Tracked(&mut *view));
            let (live, _) = self.read_live(Ordering::Relaxed, Tracked(view));
            (attached, done, live)
        }}
    }
}
