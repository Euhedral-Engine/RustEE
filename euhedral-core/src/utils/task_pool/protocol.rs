// verus: proven
#[cfg(verus_keep_ghost)]
#[path = "verus/dispatch.rs"]
pub mod dispatch;
#[cfg(verus_keep_ghost)]
use dispatch::*;
mod gate;
mod signals;
mod worker;
pub use signals::WorkerSlot;

use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::queue_utils::rounded_power_of_two;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::queues::{
    MpCycleBudget, MpCycleObserver, MpDequeue, MpLiveSession, MpOfferReceipt, MpRead,
    SizeObservation, TaggedSlot,
};
use euhedral_data_structures::sync::{ClaimCell, ClaimGuard};
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{ReleaseOwner, ReleasedMessage};
use euhedral_weak_memory::atomic_weak::full_fence::*;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::*;
use gate::*;
use signals::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma2_to64;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

const JOB_CHUNK_SIZE: usize = 64;
const JOB_POOLED_CHUNKS: usize = 4;
pub type Reader<T> = Consumer<T, Single>;

#[verifier::reject_recursive_types(T)]
pub struct Shared<T, H> {
    pub state: Gate,
    pub jobs_producer: Producer<T, Multi>,
    pub jobs_consumer: ClaimCell<Reader<T>>,
    pub needs_poll: Flag,
    pub workers: Box<[WorkerSlot<H>]>,
    pub wake_cursor: Cursor,
}

impl<T, H> Shared<T, H> {
    pub open spec fn paired(&self, session: Session<T>) -> bool {
        &&& session.matches_producer(&self.jobs_producer)
        &&& forall|c: Reader<T>, v: ThreadView| #[trigger] self.jobs_consumer.valid_at(c, v)
            == (c.mp_attached_at(v) && session.matches_consumer(&c))
    }

    pub open spec fn ready(&self) -> bool {
        &&& 0 < self.workers.len() <= usize::MAX / 2
        &&& self.jobs_consumer.wf() && self.jobs_consumer.shared_access()
        &&& exists|s: Session<T>| #[trigger] self.paired(s)
        &&& forall|c: Reader<T>| #[trigger] self.jobs_consumer.valid(c)
        &&& forall|c: Reader<T>| #[trigger] self.jobs_consumer.valid_release(c, Some(ReleaseOwner::standalone()))
    }

    pub open spec fn queue(&self, session: &Session<T>, observer: &MpCycleObserver, budget: &MpCycleBudget, view: ThreadView) -> bool {
        &&& self.paired(*session)
        &&& !session.is_bounded()
        &&& session.observer_ready(observer, view)
        &&& session.owns_budget(budget)
    }

}
} // verus!

#[verus_verify]
impl<T, H> Shared<T, H> {
    #[verus_spec(pool =>
        with -> setup: Tracked<Start<T>>
        requires 0 < workers.len() <= usize::MAX / 2,
        ensures
            pool.ready(), pool.workers == workers,
            pool.state.cold(setup@.0),
            pool.queue(&setup@.1, &setup@.3, &setup@.2, setup@.4@),
            setup@.2.remaining() >= 2,
    )]
    pub fn new(workers: Box<[WorkerSlot<H>]>) -> Self {
        proof_decl! {
            let tracked birth;
            let tracked consumer_view;
            let tracked producer_view;
            let tracked idle;
            assert(usize::BITS == 32 || usize::BITS == 64) by(bit_vector);
            lemma2_to64();
            rounded_power_of_two(64, 6);
            lemma_pow2_strictly_increases(2, (usize::BITS - 1) as nat);
        }
        let (_queue, jobs_producer, reader) = {
            proof_with! { Ghost(false) => (Tracked(producer_view), Tracked(consumer_view), Tracked(birth), Tracked(idle)) }
            MpscQueue::<T>::with_pool_and_handles(JOB_CHUNK_SIZE, JOB_POOLED_CHUNKS)
        };
        proof_decl! {
            let tracked (session, budget, observer, _, view) = _queue.start_live_mp_growing(JOB_POOLED_CHUNKS, birth);
            session.bind_producer(&_queue, &jobs_producer);
            Multi::permits_shared_ownership();
            Single::requires_exclusive_ownership();
            session.bind_consumer(&_queue, &reader);
            let ghost attached = |c: Reader<T>, v: ThreadView| c.mp_attached_at(v) && session.matches_consumer(&c);
        }
        let jobs_consumer = {
            proof_with! { Ghost(attached), Tracked(consumer_view), Ghost(0int) }
            ClaimCell::new_for_view(reader)
        };
        let (state, _initial) = Gate::new();
        let pool = Shared {
            state,
            jobs_producer,
            jobs_consumer,
            workers,
            needs_poll: Flag::new(),
            wake_cursor: Cursor::new(),
        };
        proof_decl! {
            assert(pool.paired(session));
            let tracked setup = (_initial.get(), session, budget, observer, view);
        }
        proof_with! { |= Tracked(setup) }
        pool
    }

    #[verus_spec(result =>
        with Tracked(session): Tracked<&Session<T>>, Tracked(observer): Tracked<&MpCycleObserver>,
            Tracked(budget): Tracked<&mut MpCycleBudget>, Tracked(started): Tracked<&Started>,
            Tracked(unit): Tracked<Credit>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Submission<T>
        requires
            self.ready(), callable(&self.workers, notify), wrap.requires(()),
            self.queue(session, observer, old(budget), old(view)@), old(budget).remaining() >= 2,
            self.state.ready(*started, old(view)@), self.state.token(unit, false),
        ensures
            self.state.ready(*started, final(view)@), self.state.token(receipt.3@, false),
            self.queue(session, observer, final(budget), final(view)@),
            final(view)@.contains(old(view)@),
            result.is_ok() == receipt.0@.is_ok(), result.is_ok() == receipt.1@.is_some(),
            result.is_ok() == receipt.2@.is_some(),
            result matches Err(back) ==> wrap.ensures((), back) && *final(budget) == *old(budget)
                && (receipt.0@ matches Err((pt, word, time)) && pt.loc() == self.state.loc()
                    && pt.hist().get_value(time) == Some(word) && word & CLOSED != 0
                    && final(view)@.contains(pt.hist().thread_view(time))),
            result.is_ok() ==> {
                let admission = receipt.0@->Ok_0;
                let (leave, signal, wake) = receipt.1@.unwrap();
                let offer = receipt.2@.unwrap();
                &&& self.state.changed(admission, Ordering::AcqRel, started@.unwrap())
                &&& admission.value & CLOSED == 0 && count(admission.written) == count(admission.value) + 1
                &&& final(budget).remaining() + 2 == old(budget).remaining()
                &&& offer.item().is_some() && wrap.ensures((), offer.item().unwrap())
                &&& session.published_offer(&offer, offer.item().unwrap())
                &&& offer.started_at() == admission.after
                &&& self.needs_poll.exchanged(signal, true)
                &&& signal.2.store_message_view.contains(offer.completed_at())
                &&& self.state.changed(leave, Ordering::SeqCst, started@.unwrap())
                &&& leave.before.contains(offer.completed_at()) && final(view)@.contains(leave.after)
                &&& count(leave.written) + 1 == count(leave.value)
                &&& leave.value & CLOSED == leave.written & CLOSED
                &&& awakened(&self.workers, notify, wake,
                    if leave.written == CLOSED { None } else { Some(&self.wake_cursor) })
                &&& sequenced_before(signal.0, wake.0)
            },
    )]
    pub fn submit<F: Fn(&H)>(&self, wrap: impl FnOnce() -> T, notify: F) -> Result<(), T> {
        let (entered, _admit, _right) = verus_exec_expr! {
            self.state.enter(Tracked(started), Tracked(unit), Tracked(&mut *view))
        };
        let task = wrap();
        proof_decl! {
            session.observer_ready_monotonic(observer, old(view)@, view@);
            let tracked publication;
            let tracked returned;
            let ghost finish;
        }
        let result = if entered {
            proof_decl! { let tracked offer; }
            let offered = {
                proof_with! { Tracked(session), Tracked(observer), Tracked(&mut *budget), Tracked(&mut *view) => Tracked(offer) }
                self.jobs_producer.offer(task)
            };
            debug_assert!(offered.is_ok(), "an unbounded job queue accepts every task");
            proof_decl! { let ghost posted = view@; }
            let (mut order, _post, _thread, _) = {
                proof_with! { Tracked(&mut *view) }
                self.needs_poll.swap(true, Ordering::SeqCst)
            };
            proof! { self.state.later(*started, old(view)@, view@); }
            let (previous, _left, _credit) = verus_exec_expr! {
                self.state.leave(Tracked(started), _right, Tracked(&mut *view))
            };
            proof_decl! {
                let tracked prior = Some((Ghost(_post@.0), _thread.get()));
                assert((previous & CLOSED != 0 && previous & MASK == 1) == (previous == CLOSED + 1)) by(bit_vector);
            }
            let _wake = if previous & CLOSED != 0 && previous & MASK == 1 {
                verus_exec_expr! { wake_all(&self.workers, notify, &mut order, Tracked(prior), Tracked(&mut *view)) }
            } else {
                verus_exec_expr! { self.wake_cursor.wake_one(&self.workers, notify, &mut order, Tracked(prior), Tracked(&mut *view)) }
            };
            proof! {
                session.observer_ready_monotonic(observer, posted, view@);
                publication = Some(offer);
                returned = _credit.get();
                finish = Some((_left@, _post@, _wake@));
            }
            Ok(())
        } else {
            proof! {
                publication = None;
                returned = _right.get();
                finish = None;
            }
            Err(task)
        };
        proof! { self.state.later(*started, old(view)@, view@); }
        proof_with! { |= (_admit, Ghost(finish), Tracked(publication), Tracked(returned)) }
        result
    }
}
verus! {

#[inline]
pub fn worker_count(threads: usize) -> (n: usize)
    ensures n == if threads == 0 { 1usize } else { threads }
{
    threads.max(1)
}

#[inline]
pub fn execute_or_run<T: FnOnce()>(submit: impl FnOnce() -> Result<(), T>) -> (record: Ghost<Result<(), T>>)
    requires submit.requires(()), forall|task: T| #[trigger] submit.ensures((), Err(task)) ==> task.requires(()),
    ensures submit.ensures((), record@), record@ matches Err(task) ==> task.ensures((), ()),
{
    let result = submit();
    let ghost record = result;
    if let Err(task) = result { task(); }
    Ghost(record)
}

} // verus!

#[verus_verify]
impl<T, H> Shared<T, H> {
    #[verus_spec(_ =>
        with Tracked(init): Tracked<Initial>
            -> ready: (Tracked<Initial>, Ghost<Seq<bool>>, Ghost<euhedral_weak_memory::atomic_weak::AtomicPointsTo<u64>>)
        requires
            self.state.cold(init),
            valid ==> forall|i: usize| #![trigger spawn.requires((i,))] i < self.workers.len() ==> spawn.requires((i,)),
        ensures
            self.state.ready(ready.0@.1, ready.0@.0@), ready.0@.2 == init.2,
            self.state.capacity(ready.0@.2, MASK as nat),
            ready.1@.len() == if valid { self.workers.len() } else { 0usize },
            forall|i: int| 0 <= i < ready.1@.len() ==> spawn.ensures((i as usize,), #[trigger] ready.1@[i]),
            ready.2@.loc() == self.state.loc(),
            ready.2@.hist().get_value(ready.0@.1@.unwrap()) == Some(if ready.1@.contains(true) { 0u64 } else { CLOSED }),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus pairs the unit result with an erased receipt"
    )]
    pub fn start(&self, valid: bool, spawn: impl Fn(usize) -> bool) {
        let mut spawned = 0;
        proof_decl! { let ghost mut results = Seq::<bool>::empty(); }
        if valid {
            let mut index = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    index <= self.workers.len(), spawned <= index,
                    results.len() == index, results.contains(true) == (spawned > 0),
                    forall|i: usize| #![trigger spawn.requires((i,))] i < self.workers.len() ==> spawn.requires((i,)),
                    forall|i: int| 0 <= i < results.len() ==> spawn.ensures((i as usize,), #[trigger] results[i]),
                decreases self.workers.len() - index
            ))]
            while index < self.workers.len() {
                let started = spawn(index);
                if started {
                    spawned += 1;
                }
                proof! {
                    let ghost next = results.push(started);
                    if started { assert(next[results.len() as int]); }
                    if results.contains(true) {
                        let ghost i = choose|i: int| 0 <= i < results.len() && results[i];
                        assert(next[i]);
                    }
                    results = next;
                }
                index += 1;
            }
        }
        let _out = verus_exec_expr! { self.state.start(spawned, Tracked(init)) };
        proof_decl! { let tracked (live, point) = _out.get(); let ghost initial = point@; }
        proof_with! { |= (Tracked(live), Ghost(results), Ghost(initial)) }
        ()
    }

    #[verus_spec(_ =>
        with Tracked(started): Tracked<&Started>, Tracked(view): Tracked<&mut ViewSeen>
            -> result: Ghost<(Write, Option<(Posted, Wake)>)>
        requires self.state.ready(*started, old(view)@), callable(&self.workers, notify)
        ensures self.state.changed(result@.0, Ordering::SeqCst, started@.unwrap()),
            result@.0.written == result@.0.value | CLOSED,
            count(result@.0.written) == count(result@.0.value),
            result@.1.is_some() == (result@.0.value & CLOSED == 0),
            result@.1 matches Some((post, wake)) ==> self.needs_poll.exchanged(post, true)
                && post.2.store_message_view.contains(result@.0.after) && sequenced_before(post.0, wake.0)
                && awakened(&self.workers, notify, wake, None),
            final(view)@.contains(result@.0.after),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus pairs the unit result with an erased receipt"
    )]
    pub fn shutdown(&self, notify: impl Fn(&H)) {
        let (previous, _close) =
            verus_exec_expr! { self.state.close(Tracked(started), Tracked(&mut *view)) };
        proof_decl! { let ghost mut notifications = None; }
        if previous & CLOSED == 0 {
            let (mut order, _post, _thread, _) = {
                proof_with! { Tracked(&mut *view) }
                self.needs_poll.swap(true, Ordering::SeqCst)
            };
            let _wake = verus_exec_expr! {
                wake_all(&self.workers, notify, &mut order,
                    Tracked(Some((Ghost(_post@.0), _thread.get()))), Tracked(&mut *view))
            };
            proof! { notifications = Some((_post@, _wake@)); }
        }
        proof_decl! { let ghost receipt = (_close@, notifications); }
        proof_with! { |= Ghost(receipt) }
        ()
    }

    #[verus_spec(closed =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<gate::Sample>
        ensures receipt@.0.loc() == self.state.loc(),
            receipt@.0.hist().get_value(receipt@.2) == Some(receipt@.1),
            closed == (receipt@.1 & CLOSED != 0),
    )]
    pub fn closed(&self) -> bool {
        let (word, _sample) =
            verus_exec_expr! { self.state.read(Ordering::Relaxed, Tracked(view)) };
        proof_with! { |= _sample }
        word & CLOSED != 0
    }
}
verus! {

pub enum PollOutcome<T> {
    Task(T),
    Empty { shutdown_ready: bool },
}

impl<T,H> Shared<T,H> {
    #[verifier::prophetic]
    pub open spec fn polled<F: Fn(&H)>(&self, guard: ClaimGuard<'_, Reader<T>>, notify: F,
        p: Poll<T>, transfer: Transfer<T>, result: PollOutcome<T>, end: ThreadView) -> bool {
        let initial = guard.payload_value();
        let read = transfer.0;
        let deq = transfer.1;
        &&& transfer.2.is_some() == p.recheck.is_some()
        &&& p.recheck matches Some(r) ==> self.needs_poll.observed(transfer.2.unwrap(), r.2, r.3)
        &&& self.released(transfer.3)
        &&& transfer.3.1@ == p.release
        &&& transfer.3.0.element().acquired == (guard.claim_timestamp(), guard.claim_view())
        &&& transfer.3.0.element().publication_view.contains(p.after)
        &&& p.reader.mp_attached_at(transfer.3.0.element().publication_view)
        &&& self.needs_poll.exchanged(p.cleared, false)
        &&& read.issued_for(initial, p.before, p.after)
        &&& !read.busy() && read.position() == Some(initial.mp_consumed())
        &&& end.contains(p.after) && p.reader.same_handle_as(initial)
        &&& p.reader.mp_attached_at(end)
        &&& forall|s: Session<T>| #[trigger] self.paired(s) ==>
            s.matches_consumer(initial) && s.matches_consumer(&p.reader)
        &&& p.release.occurred() && p.release.execution() == execution()
        &&& p.release.kind() matches EventKind::Write { location, timestamp, seq_cst }
            && location == self.jobs_consumer.location() && timestamp > guard.claim_timestamp() && !seq_cst
            && timestamp == transfer.3.0.element().stamp
        &&& sequenced_before(p.release, p.fence) && p.fence.kind() == EventKind::Fence
        &&& p.fence.execution() == execution() && p.fence.occurred()
        &&& p.size matches Some((obs, from, to)) ==> p.reader.sampled_size(obs, from, to)
            && from.contains(p.after) && end.contains(to)
        &&& match result {
            PollOutcome::Task(item) => {
                let more = p.size.unwrap().0.count() != 0;
                &&& read.item() == Some(item) && !read.unavailable()
                &&& deq.is_some() && deq.unwrap().item() == item && deq.unwrap().matches_consumer(&p.reader)
                &&& deq.unwrap().position() == initial.mp_consumed()
                &&& p.after.contains(deq.unwrap().published_view())
                &&& p.reader.mp_consumed() == initial.mp_consumed() + 1
                &&& p.state.is_none() && p.size.is_some()
                &&& p.chain.is_some() == more && p.recheck.is_some() == !more
                &&& p.chain matches Some(post) ==> self.needs_poll.exchanged(post, true)
                &&& p.recheck matches Some(r) ==> self.needs_poll.read(r) && sequenced_before(p.fence, r.0)
                &&& p.wake.is_some() == (more || p.recheck.unwrap().3)
                &&& p.wake matches Some(w) ==> awakened(&self.workers, notify, w, Some(&self.wake_cursor))
                    && sequenced_before(p.fence, w.0)
            },
            PollOutcome::Empty { shutdown_ready } => {
                let s = p.state.unwrap();
                &&& read.unavailable() && read.item().is_none() && deq.is_none()
                &&& p.reader.mp_consumed() == initial.mp_consumed()
                &&& p.chain.is_none() && p.recheck.is_none() && p.wake.is_none()
                &&& p.state.is_some() && s.0.loc() == self.state.loc() && s.0.hist().get_value(s.2) == Some(s.1)
                &&& p.size.is_some() == (s.1 == CLOSED)
                &&& p.size.is_some() ==> p.size.unwrap().1.contains(s.0.hist().thread_view(s.2))
                &&& shutdown_ready == (s.1 == CLOSED && p.size.unwrap().0.count() == 0)
            },
        }
    }
}
} // verus!

#[verus_verify]
impl<T, H> Shared<T, H> {
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(previous): Tracked<Option<Handoff>>
            -> out: (Ghost<Poll<T>>, Tracked<Transfer<T>>)
        requires self.ready(), callable(&self.workers, notify),
            self.acquired(guard, old(view)@), self.preceded_by(guard, previous),
        ensures self.polled(guard, notify, out.0@, out.1@, result, final(view)@),
            final(view)@.contains(old(view)@),
            out.0@.before.contains(old(view)@),
    )]
    pub fn poll_claimed(
        &self,
        mut guard: ClaimGuard<'_, Reader<T>>,
        notify: impl Fn(&H),
    ) -> PollOutcome<T> {
        proof_decl! {
            self.attach(create_open_invariant_credit(), &guard, old(view)@, previous);
            let ghost initial = *guard.payload_value();
        }
        let (_, _cleared, _, _) = {
            proof_with! { Tracked(&mut *view) }
            self.needs_poll.swap(false, Ordering::SeqCst)
        };
        proof_decl! {
            guard.payload_value().mp_attached_later(old(view)@, view@);
            let ghost before = view@;
            let tracked sp;
            let tracked empty;
            let tracked deq;
            let tracked head;
            let tracked read;
        }
        let task = {
            proof_with! { Tracked(&mut *view), Tracked(None) => (Tracked(sp), Tracked(empty), Tracked(deq), Tracked(head), Tracked(read)) }
            guard.poll()
        };
        proof_decl! {
            let ghost after = view@;
            let ghost reader = *guard.payload_value();
            let ghost mut size = None;
            let ghost mut state = None;
            let ghost mut chain = None;
            let ghost mut recheck = None;
            let tracked mut observed = None;
            let ghost mut wake = None;
        }
        let mut has_more = false;
        let result = if let Some(task) = task {
            proof_decl! { let ghost sample; }
            let is_empty = {
                proof_with! { Tracked(&mut *view), Tracked(None) => Ghost(sample) }
                guard.is_empty()
            };
            has_more = !is_empty;
            proof! { size = Some((sample, after, view@)); }
            if has_more {
                let (_, _signal, _, _) = {
                    proof_with! { Tracked(&mut *view) }
                    self.needs_poll.swap(true, Ordering::SeqCst)
                };
                proof! { chain = Some(_signal@); }
            }
            PollOutcome::Task(task)
        } else {
            let (word, _sample) =
                verus_exec_expr! { self.state.read(Ordering::SeqCst, Tracked(&mut *view)) };
            proof! {
                state = Some(_sample@);
                assert((word & CLOSED != 0 && word & MASK == 0) == (word == CLOSED)) by(bit_vector);
            }
            let shutdown_ready = if word & CLOSED != 0 && word & MASK == 0 {
                proof_decl! {
                    reader.mp_attached_later(after, view@);
                    let ghost from = view@;
                    let ghost sample;
                }
                let empty = {
                    proof_with! { Tracked(&mut *view), Tracked(None) => Ghost(sample) }
                    guard.is_empty()
                };
                proof! { size = Some((sample, from, view@)); }
                empty
            } else {
                false
            };
            PollOutcome::Empty { shutdown_ready }
        };
        let mut order = LocalOrder::begin();
        proof! {
            reader.mp_attached_later(after, view@);
            self.jobs_consumer.timestamp_monotone(old(view)@, view@);
            assert forall|s: Session<T>| #[trigger] self.paired(s) implies s.matches_consumer(&reader) by {
                s.bind_same_consumer(&initial, &reader);
            }
            let ghost session = choose|s: Session<T>| self.paired(s);
            assert(self.jobs_consumer.valid_at(reader, view@));
        }
        let (_release, _fence, _id, _, _message) = verus_exec_expr! {
            guard.release_seq_cst_event_with_view(&mut order, Tracked(&mut *view))
        };
        if matches!(result, PollOutcome::Task(_)) {
            let pending = has_more || {
                let (pending, _sample, _thread, _read) = verus_exec_expr! {
                    self.needs_poll.sample(&mut order, Tracked(&mut *view))
                };
                proof! {
                    _id.get().agrees(_thread.get());
                    recheck = Some(_sample@);
                    observed = Some(_read.get());
                }
                pending
            };
            if pending {
                proof_decl! { let ghost last = order.last().unwrap(); }
                let _wake = verus_exec_expr! {
                    self.wake_cursor.wake_one(&self.workers, notify, &mut order,
                        Tracked(Some((Ghost(last), _id.get()))), Tracked(&mut *view))
                };
                proof! {
                    if !has_more { sequenced_before_transitive(_fence@, last, _wake@.0); }
                    wake = Some(_wake@);
                }
            }
        }
        proof_decl! {
            reader.mp_attached_later(after, view@);
            self.jobs_consumer.release_witness_identity(_message@, _release@);
            let ghost poll = Poll { cleared: _cleared@, before, after, reader, state, size, chain,
                release: _release@, fence: _fence@, recheck, wake };
            let tracked transfer = (read.tracked_unwrap(), deq, observed, (_message.get(), _release));
        }
        proof_with! { |= (Ghost(poll), Tracked(transfer)) }
        result
    }
}
