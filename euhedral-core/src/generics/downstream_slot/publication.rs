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

type LiveKey = (CellId, Loc, Loc);
type LiveState = (Point, (GhostVarAuth<Posted>, Option<Notice>));

struct Published;

impl InvariantPredicate<LiveKey, LiveState> for Published {
    open spec fn inv(key: LiveKey, state: LiveState) -> bool {
        let h = state.0.hist();
        &&& state.0.loc() == key.0 && state.1.0.id() == key.1
        &&& state.1.1 matches Some(n) ==> n.id() == key.2
        &&& forall|t: nat| #[trigger] h.get_value(t) == Some(true) ==> {
            &&& state.1.0@ == Some((t, h.thread_view(t)))
            &&& !h.contains_timestamp(t + 1) ==> state.1.1.is_some()
        }
        &&& state.1.0@.is_none() ==> state.1.1.is_some()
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
pub type Post = (Event, Event, bool, Option<Event>, ThreadView);
#[allow(dead_code, reason = "used only in erased receipts")]
pub type Finish = (Event, Option<Event>, Option<ThreadView>);
type Clear = (bool, Ghost<(Event, Option<ThreadView>)>, Tracked<Option<Notice>>, Tracked<IsThread>);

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

    pub const fn new() -> Self {
        let tracked (authority, writer) = GhostVarAuth::<Posted>::new(None);
        let tracked (_, closer) = GhostVarAuth::<Posted>::new(None);
        let tracked (_, notice) = GhostVarAuth::new(());
        let attached = Once::new(Tracked(writer));
        let complete = Once::new(Tracked(closer));
        let (live, Tracked(pt), _, Ghost(first)) = PAtomicWeakBool::new(false);
        let tracked inv = ObjectiveInvariant::new(
            (live.loc(), authority.id(), notice.id()), (pt, (authority, Some(notice))), 0,
        );
        Publication { attached, complete, live, inv: Tracked(inv) }
    }

    #[inline]
    fn install(&self, order: &mut LocalOrder, Tracked(writer): Tracked<Writer>, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((event, thread): (Ghost<Event>, Tracked<IsThread>))
        requires writer.id() == self.writer(), writer@.is_none(),
        ensures
            records(*old(order), *final(order), thread@, event@), sc_write(event@, self.live_location()),
            final(view)@.contains(old(view)@),
    {
        proof { use_type_invariant(self); }
        let ghost event;
        let tracked thread;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let ghost h = state.0.hist();
            let (Ghost(write), Ghost(e), Tracked(id)) = self.live.store_event(true, Ordering::SeqCst, order, Tracked(view), Tracked(&mut state.0));
            proof {
                event = e;
                thread = id;
                state.1.0.agree(&writer);
                let tracked mut right = writer;
                state.1.0.update(&mut right, Some((write.timestamp, view@)));
                assert forall|t: nat| #[trigger] state.0.hist().get_value(t) == Some(true) implies t == write.timestamp by {
                    if t != write.timestamp { assert(h.get_value(t) == Some(true)); }
                }
            }
        });
        (Ghost(event), Tracked(thread))
    }

    #[inline]
    fn recheck(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((done, event, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        ensures
            final(view)@.contains(old(view)@),
            records(*old(order), *final(order), thread@, event@),
            event@.kind() matches EventKind::Load { location, source } && location == self.completion(),
    {
        proof { use_type_invariant(&self.complete); }
        let out;
        open_atomic_invariant!(self.complete.inv.borrow().inner() => state => {
            let (done, _, event, thread) = self.complete.word.load_sc_event(order, Tracked(view), Tracked(&state.0));
            out = (done, event, thread);
        });
        out
    }

    proof fn transfer(tracked &self, prior: LiveState, tracked state: &mut LiveState, hit: bool, up: UpdateData,
        before: ThreadView, after: ThreadView) -> (tracked token: Option<Notice>)
        requires
            Published::inv(self.inv@.constant(), prior), old(state).1 == prior.1,
            update_success(prior.0, old(state).0, before, after, hit, false, Ordering::SeqCst, up),
        ensures
            Published::inv(self.inv@.constant(), *final(state)),
            token.is_some() == hit,
            token matches Some(n) ==> n.id() == self.notice() && after.contains(up.load_message_view),
    {
        let t = up.load_timestamp;
        let h = prior.0.hist();
        let tracked notice = if hit {
            assert(h.get_value(t) == Some(true));
            assert(!h.contains_timestamp(t + 1));
            Some(state.1.1.tracked_take())
        } else { None };
        assert forall|s: nat| #[trigger] state.0.hist().get_value(s) == Some(true) implies {
            &&& state.1.0@ == Some((s, state.0.hist().thread_view(s)))
            &&& !state.0.hist().contains_timestamp(s + 1) ==> state.1.1.is_some()
        } by {
            assert(h.get_value(s) == Some(true));
            if hit { assert(s == t); }
        }
        notice
    }

    #[inline]
    fn clear<const SWAP: bool>(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((notify, read, notice, thread): Clear)
        ensures
            final(view)@.contains(old(view)@),
            records(*old(order), *final(order), thread@, read@.0),
            SWAP || notify ==> sc_write(read@.0, self.live_location()),
            !SWAP && !notify ==> (read@.0.kind() matches EventKind::FailedCas { location, source } && location == self.live_location()),
            notify == notice@.is_some(), notify == read@.1.is_some(),
            notice@ matches Some(n) ==> n.id() == self.notice() && final(view)@.contains(read@.1.unwrap()),
    {
        proof { use_type_invariant(self); }
        let notify;
        let ghost event;
        let ghost message;
        let tracked notice;
        let tracked thread;
        if SWAP {
            open_atomic_invariant!(self.inv.borrow().inner() => state => {
                let ghost prior = state;
                let (hit, Ghost(up), Ghost(e), Tracked(id)) =
                    self.live.swap_sc_event(false, order, Tracked(&mut *view), Tracked(&mut state.0));
                notify = hit;
                proof {
                    event = e;
                    thread = id;
                    notice = self.transfer(prior, &mut state, hit, up, old(view)@, view@);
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
                    event = e;
                    thread = id;
                    if cas.is_ok() {
                        notice = self.transfer(prior, &mut state, true, up, old(view)@, view@);
                        message = Some(up.load_message_view);
                    } else {
                        notice = None;
                        message = None;
                    }
                }
            });
            notify = result.is_ok();
        }
        (notify, Ghost((event, message)), Tracked(notice), Tracked(thread))
    }
}

} // verus!

verus! {

impl Publication {
    pub open spec fn posted(&self, post: Post, notify: bool) -> bool {
        &&& sc_write(post.0, self.live_location())
        &&& actual(post.1) && sequenced_before(post.0, post.1)
        &&& post.1.kind() matches EventKind::Load { location, source } && location == self.completion()
        &&& post.2 == post.3.is_some()
        &&& notify ==> post.2
        &&& post.3 matches Some(event) ==> {
            &&& actual(event) && sequenced_before(post.1, event)
            &&& notify ==> sc_write(event, self.live_location())
            &&& !notify ==> (event.kind() matches EventKind::FailedCas { location, source } && location == self.live_location())
        }
    }

    pub open spec fn finished(&self, finish: Finish, result: Option<bool>) -> bool {
        &&& actual(finish.0)
        &&& result.is_some() == finish.1.is_some()
        &&& result == Some(true) <==> finish.2.is_some()
        &&& result.is_none() ==> (finish.0.kind() matches EventKind::FailedCas { location, source }
            && location == self.completion())
        &&& finish.1 matches Some(swap) ==> sc_write(finish.0, self.completion())
            && sc_write(swap, self.live_location()) && sequenced_before(finish.0, swap)
    }

    #[inline]
    fn read_live(&self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((value, receipt): (bool, Ghost<(Point, LoadData, Posted)>))
        requires order == Ordering::Acquire || order == Ordering::Relaxed,
        ensures receipt@.0.loc() == self.live_location(), receipt@.1.order == order,
            order == Ordering::Acquire ==> load_acquire(receipt@.0, old(view)@, final(view)@,
                value, receipt@.1.timestamp, receipt@.1.message_view),
            value ==> receipt@.2 == Some((receipt@.1.timestamp, receipt@.1.message_view)),
    {
        proof { use_type_invariant(self); }
        let out;
        open_atomic_invariant!(self.inv.borrow().inner() => state => {
            let (value, Ghost(read)) = self.live.load(order, Tracked(view), Tracked(&state.0));
            proof { assert(state.0.hist().get_value(read.timestamp) == Some(value)); }
            out = (value, Ghost((state.0, read, state.1.0@)));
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
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<(Point, LoadData, Posted)>
        ensures
            receipt@.0.loc() == self.live_location(), receipt@.1.order == Ordering::Acquire,
            load_acquire(receipt@.0, old(view)@, final(view)@, live, receipt@.1.timestamp, receipt@.1.message_view),
            live ==> receipt@.2 == Some((receipt@.1.timestamp, receipt@.1.message_view))
                && final(view)@.contains(receipt@.1.message_view),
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
            -> receipt: (Ghost<Post>, Tracked<Option<Notice>>)
        requires writer.id() == self.writer(), writer@.is_none(),
        ensures self.posted(receipt.0@, notify), notify == receipt.1@.is_some(),
            receipt.1@ matches Some(n) ==> n.id() == self.notice(),
            receipt.0@.4.contains(old(view)@), final(view)@.contains(receipt.0@.4),
    )]
    pub fn publish(&self) -> bool {
        let (notify, _receipt) = verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let (Ghost(store), Tracked(publisher)) = self.install(&mut order, Tracked(writer), Tracked(&mut *view));
            let ghost sent = view@;
            let (done, Ghost(check), Tracked(reader)) = self.recheck(&mut order, Tracked(&mut *view));
            proof { publisher.agrees(reader); }
            if done {
                let (won, Ghost(clear), notice, Tracked(contender)) = self.clear::<false>(&mut order, Tracked(view));
                proof { reader.agrees(contender); }
                (won, (Ghost((store, check, true, Some(clear.0), sent)), notice))
            } else {
                (false, (Ghost((store, check, false, None, sent)), Tracked(None)))
            }
        }};
        proof_with! { |= _receipt }
        notify
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: (Ghost<Finish>, Tracked<Option<Notice>>)
        ensures self.finished(receipt.0@, result), (result == Some(true)) == receipt.1@.is_some(),
            receipt.1@ matches Some(n) ==> n.id() == self.notice() && final(view)@.contains(receipt.0@.2.unwrap()),
            final(view)@.contains(old(view)@),
    )]
    pub fn finish(&self) -> Option<bool> {
        let (result, _receipt) = verus_exec_expr! {{
            let mut order = LocalOrder::begin();
            let (won, Ghost(close), Tracked(closer), _) = self.complete.win(&mut order, Tracked(&mut *view));
            if won {
                let (notify, Ghost(clear), notice, Tracked(reader)) = self.clear::<true>(&mut order, Tracked(view));
                proof { closer.agrees(reader); }
                (Some(notify), (Ghost((close, Some(clear.0), clear.1)), notice))
            } else {
                (None, (Ghost((close, None, None)), Tracked(None)))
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
