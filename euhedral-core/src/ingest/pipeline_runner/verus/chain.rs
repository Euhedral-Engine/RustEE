// verus: proven
//! Receipts across runner admission, queue transfer, finalization and slot publication.

use super::admission::{Admission, CLOSED, Credit};
use super::cancellation::Cancellation;
use super::contracts::{
    Batches, Drains, Offers, Prefixes, Published as QueueReceipt, Settlement, Visits, Writers,
};
use super::frame_ownership::dispatch_owner;
use super::header_values::route_with_mix;
use super::ingest_queue::counted_frame_reaches_the_consumer;
use super::outcome::{Grant, Published, Slot, Taken};
use super::pipeline_report::report;
use super::pipeline_routing::{placement, stage_seed};
use super::pipeline_transition::{Transition, transition};
use super::step_terminal::retire;
use super::step_transfer::{self, Action};
use super::submission::_VERUS_VERIFIED_start;
use super::transfer::{
    _VERUS_VERIFIED_close_publication, _VERUS_VERIFIED_deliver, _VERUS_VERIFIED_publish_counted,
    Destination, Reader, Writer,
};
use crate::frame_ordering::{SwitchRead, sample_liveness};
use core::sync::atomic::Ordering;
use euhedral_data_structures::atomics::{
    ClosableCount, CountMachine, Leaving, LeavingHandle, PaddedAtomicLong, WordCursors,
};
use euhedral_data_structures::queues::CompactPointer;
use euhedral_data_structures::queues::partitioned::{DrainCredits, OfferBudget};
use euhedral_data_structures::sync::ClaimGuard;
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, LocalOrder, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, PAtomicWeakBool, StoreData, group_view_history,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

broadcast use {group_view_history, euhedral_weak_memory::thread_view::group_thread_view_axioms};

type Stop = (Ghost<StoreData>, Ghost<Event>, Tracked<IsThread>);

proof fn cancellation_closes_the_source_and_stops_the_frame(
    gate: &Admission, ready: &Cancellation,
    count: &ClosableCount, demand: &PaddedAtomicLong, complete: impl FnOnce() -> bool,
    close: impl FnOnce() -> Result<(), ()>, cancel: impl FnOnce() -> Result<(), ()>,
    kill: impl FnOnce(&PAtomicWeakBool, bool, Ordering), write: Stop,
    space: Tracked<Credit>, reservation: &&mut ViewSeen, closing: &&mut ViewSeen,
    cursors: &&mut WordCursors<i64>, closed: (bool, Tracked<CountMachine::closed_at>),
    result: ((Result<(), ()>, Result<(), ()>, bool),
        (Tracked<Credit>, Ghost<u64>, Ghost<(Event, nat)>, Ghost<(Event, nat)>)),
    switch: &PAtomicWeakBool, history: &&mut AtomicPointsTo<bool>,
    writing: &&mut ViewSeen, order: &&mut LocalOrder,
    reading: &&mut ViewSeen, sampled: (bool, Ghost<Option<SwitchRead>>),
)
    requires
        gate.capacity(space@, 1), ready.known(mut_ref_current(*reservation)@),
        kill.requires((switch, true, Ordering::SeqCst)), close.requires(()), cancel.requires(()),
        call_ensures(Admission::_VERUS_VERIFIED_cancel,
            (gate, switch, kill, close, ready, cancel, space, Tracked(*reservation)), result),
        switch.loc() == mut_ref_current(*history).loc(),
        kill.ensures((switch, true, Ordering::SeqCst), ()) ==> call_ensures(PAtomicWeakBool::store_event,
            (switch, true, Ordering::SeqCst, *order, Tracked(*writing), Tracked(*history)), write),
        mut_ref_current(*reservation)@.contains(mut_ref_future(*writing)@),
        count.wf(), count.shared(), complete.requires(()),
        demand.key().ready(mut_ref_current(*cursors), mut_ref_current(*closing)@),
        close.ensures((), result.0.0) ==> call_ensures(_VERUS_VERIFIED_close_publication,
            (count, demand, complete, Tracked(*closing), Tracked(*cursors)), closed),
        call_ensures(sample_liveness, (Some(switch), Tracked(*reading),
            Tracked(Some(&mut_ref_future(*history)))), sampled),
        forall|t: nat| #[trigger] mut_ref_current(*history).hist().contains_timestamp(t) &&
            t > write.0@.timestamp ==> mut_ref_current(*history).hist().value(t),
    ensures
        write.0@.order == Ordering::SeqCst,
        write.1@.kind() == (EventKind::Write { location: switch.loc(),
            timestamp: write.0@.timestamp, seq_cst: true }),
        ready.published(result.1.2@.0, result.1.2@.1),
        ready.observed(result.1.3@.0, result.1.3@.1, true),
        sequenced_before(result.1.2@.0, result.1.3@.0),
        cancel.ensures((), result.0.1), gate.capacity(result.1.0@, 1),
        result.0.2 == (result.1.1@ == CLOSED + 1),
        closed.1@.instance_id() == count.id(),
        demand.key().wrote(mut_ref_current(*cursors), mut_ref_future(*cursors), 0),
        mut_ref_future(*closing)@.contains(closed.1@.element().1),
        sampled.1@ matches Some(read) && read.recorded_in(mut_ref_future(*history))
            && read.load.order == Ordering::Acquire && read.stopped == !sampled.0,
        sampled.1@.unwrap().load.timestamp == write.0@.timestamp ==>
            !sampled.0 && mut_ref_future(*reading)@.contains(mut_ref_future(*writing)@),
        mut_ref_current(*reading)@.contains(mut_ref_future(*writing)@) ==> !sampled.0,
{
    assert(call_requires(Admission::_VERUS_VERIFIED_cancel,
        (gate, switch, kill, close, ready, cancel, space, Tracked(*reservation))));
    assert(call_requires(PAtomicWeakBool::store_event,
        (switch, true, Ordering::SeqCst, *order, Tracked(*writing), Tracked(*history))));
    assert(call_requires(_VERUS_VERIFIED_close_publication,
        (count, demand, complete, Tracked(*closing), Tracked(*cursors))));
    let before = mut_ref_current(*history);
    let after = mut_ref_future(*history);
    assert(call_requires(sample_liveness, (Some(switch), Tracked(*reading), Tracked(Some(&after)))));
    let t = sampled.1@.unwrap().load.timestamp;
    let u = write.0@.timestamp;
    assert(after.hist().contains_timestamp(t));
    if mut_ref_current(*reading)@.contains(mut_ref_future(*writing)@) {
        assert(t >= u);
        if t != u {
            assert(before.hist().get(t) == after.hist().get(t));
            assert(before.hist().contains_timestamp(t));
        }
    }
}

type Route<R, C> = (u64, Option<(R, Option<C>)>);
type Movement<O, R, C> = Action<Route<R, C>, (), O>;

spec fn movement<O, R, C>(
    decision: Transition, stopped: O, dropped: O, success: O, hash: u64, policy: Option<R>, origin: Option<C>,
) -> Movement<O, R, C> {
    match decision {
        Transition::Advance(_) => Action::Advance((hash, match policy { Some(r) => Some((r, origin)), None => None })),
        Transition::Cancelled => Action::Finish(stopped),
        Transition::Filtered => Action::Finish(dropped),
        Transition::Success => Action::Finish(success),
    }
}

// The native chain supplies its route, CPU and nonzero mixer for this stage.
#[verifier::prophetic]
spec fn frame_step<F, O, R, C>(
    frame: F, stage: usize, stages: usize, cancelled: bool, filtered: bool,
    stopped: O, dropped: O, success: O,
    step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O, R, C>),
    abandon: impl FnOnce(F), advance: impl FnOnce(F, Route<R, C>), park: impl FnOnce(F, ()),
    terminal: impl FnOnce(F, O), decision: Transition,
    switch: &PAtomicWeakBool, history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
    next: usize, route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
    prior: impl FnOnce() -> Option<R>, default: impl FnOnce() -> R, policy: Option<R>,
    cpu: impl FnOnce() -> Option<C>, origin: Option<C>, id: u64, base: u64, seed: u64,
    mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
) -> bool {
    &&& step.requires((frame,)) && stage < stages && switch.loc() == history.loc()
    &&& call_ensures(dispatch_owner, (frame, step), ())
    &&& call_ensures(sample_liveness, (Some(switch), Tracked(*reading), Tracked(Some(history))), sampled)
    &&& decide.requires((frame,)) && abandon.requires((frame,))
    &&& forall|m: Route<R, C>| #[trigger] advance.requires((frame, m))
    &&& forall|t: O| #[trigger] terminal.requires((frame, t))
    &&& forall|f: F, a: Movement<O, R, C>| #[trigger] decide.ensures((frame,), (f, a)) ==> {
        &&& f == frame
        &&& call_ensures(transition, (stage, stages, cancelled, filtered), decision)
        &&& a == movement(decision, stopped, dropped, success, hash, policy, origin)
        &&& decision matches Transition::Advance(n) ==> {
            &&& next == n && route.requires((n,)) && route.ensures((n,), (ordered, target))
            &&& prior.requires(()) && default.requires(()) && route.requires(((n - 1) as usize,))
            &&& call_ensures(placement, (target, prior, default), policy)
            &&& forall|old: Option<R>| #[trigger] prior.ensures((), old) ==>
                exists|was_ordered: bool| #[trigger] route.ensures(((n - 1) as usize,), (was_ordered, old))
            &&& policy.is_some() ==> cpu.requires(()) && cpu.ensures((), origin)
            &&& if ordered { hash == id } else {
                &&& call_ensures(stage_seed, (base, n as u64), seed)
                &&& mix.requires((seed,)) && mix.ensures((seed,), mixed) && mixed != 0
                &&& call_ensures(route_with_mix, (id, mixed), hash)
            }
        }
    }
    &&& step.ensures((frame,), ()) ==> call_ensures(step_transfer::dispatch,
        (frame, sampled.0, decide, abandon, advance, park, terminal), ())
}

spec fn advancing(queued: bool, live: bool, cancelled: bool, filtered: bool, stage: usize, stages: usize) -> bool {
    queued && live && !cancelled && !filtered && stage + 1 < stages
}

#[verifier::prophetic]
spec fn routed<F, R, C>(
    frame: F, advance: impl FnOnce(F, Route<R, C>), stage: usize, next: usize,
    route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
    default: impl FnOnce() -> R, policy: Option<R>, cpu: impl FnOnce() -> Option<C>, origin: Option<C>,
    id: u64, base: u64, seed: u64, mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
) -> bool {
    &&& next == stage + 1 && route.ensures((next,), (ordered, target))
    &&& ordered ==> hash == id
    &&& !ordered ==> seed as int == (base as int + stage) % 0x1_0000_0000_0000_0000
        && mix.ensures((seed,), mixed) && hash == id ^ mixed && hash != id
    &&& target.is_some() ==> policy == target
    &&& target.is_none() ==> exists|ordered_before: bool, previous: Option<R>|
        #[trigger] route.ensures((stage,), (ordered_before, previous)) &&
            (if previous.is_some() { policy.is_some() && default.ensures((), policy.unwrap()) }
             else { policy.is_none() })
    &&& policy.is_some() ==> cpu.ensures((), origin)
    &&& advance.ensures((frame, (hash, match policy { Some(r) => Some((r, origin)), None => None })), ())
}

proof fn step_selects_the_next_stage_or_retirement<F, O, R, C>(
    frame: F, stage: usize, stages: usize, cancelled: bool, filtered: bool,
    stopped: O, dropped: O, success: O,
    step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O, R, C>),
    abandon: impl FnOnce(F), advance: impl FnOnce(F, Route<R, C>), park: impl FnOnce(F, ()),
    terminal: impl FnOnce(F, O), decision: Transition,
    switch: &PAtomicWeakBool, history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
    next: usize, route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
    prior_policy: impl FnOnce() -> Option<R>, default: impl FnOnce() -> R, policy: Option<R>,
    cpu: impl FnOnce() -> Option<C>, origin: Option<C>, id: u64, base: u64, seed: u64,
    mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
)
    requires frame_step(frame, stage, stages, cancelled, filtered, stopped, dropped, success,
        step, decide, abandon, advance, park, terminal, decision, switch, history, reading, sampled,
        next, route, ordered, target, prior_policy, default, policy, cpu, origin, id, base, seed, mix, mixed, hash),
    ensures
        sampled.1@ matches Some(read) && read.recorded_in(*history) && read.stopped == !sampled.0,
        !sampled.0 ==> abandon.ensures((frame,), ()),
        sampled.0 && cancelled ==> terminal.ensures((frame, stopped), ()),
        sampled.0 && !cancelled && filtered ==> terminal.ensures((frame, dropped), ()),
        sampled.0 && !cancelled && !filtered && stage + 1 == stages ==>
            terminal.ensures((frame, success), ()),
        sampled.0 && !cancelled && !filtered && stage + 1 < stages ==>
            routed(frame, advance, stage, next, route, ordered, target, default, policy,
                cpu, origin, id, base, seed, mix, mixed, hash),
{
    assert(call_requires(sample_liveness, (Some(switch), Tracked(*reading), Tracked(Some(history)))));
    assert(call_requires(dispatch_owner, (frame, step)));
    assert(call_requires(transition, (stage, stages, cancelled, filtered)));
    assert(call_requires(step_transfer::dispatch,
        (frame, sampled.0, decide, abandon, advance, park, terminal)));
    if sampled.0 && !cancelled && !filtered && stage + 1 < stages {
        assert(decision == Transition::Advance(next));
        assert(call_requires(placement, (target, prior_policy, default)));
        if !ordered {
            assert(call_requires(stage_seed, (base, next as u64)));
            assert(call_requires(route_with_mix, (id, mixed)));
        }
        if target.is_none() && policy.is_some() {
            let previous = choose|p: R| #[trigger] prior_policy.ensures((), Some(p));
            assert(exists|was: bool| route.ensures((stage,), (was, Some(previous))));
        }
    }
}

type Handle<'a, O> = (&'a Slot<O>, &'a PAtomicWeakBool);
type Notice<'a, O> = (O, &'a Slot<O>, &'a Admission);

proof fn report_publishes_to_the_original_slot<'a, I, F: CompactPointer, O, P, R, C>(
    input: I, switch: &'a PAtomicWeakBool,
    space: Tracked<Credit>, entering: &&mut ViewSeen,
    prepare: impl FnOnce(I, Handle<'a, O>) -> (F, Handle<'a, O>),
    offer: impl FnOnce(F) -> Result<(), F>, dispose: impl FnOnce(F),
    reporter: Handle<'a, O>, prior: Ghost<u64>, offered: Ghost<Option<(F, Result<(), F>)>>,
    count: &ClosableCount, producer: &Writer<F>, destination: Destination, before: impl FnOnce(),
    offers: &&mut Offers<F>, writers: &&mut Writers<F>, funds: &&mut Map<int, OfferBudget>,
    posting: &&mut ViewSeen, held: Ghost<int>, closed: Tracked<Option<&CountMachine::closed_at>>,
    tracked publication: (Ghost<usize>, Tracked<Option<QueueReceipt<F>>>, Tracked<Settlement>),
    tracked sessions: &Writers<F>, tracked credit: OpenInvariantCredit, j: int,
    queue: &&mut ClaimGuard<'_, Reader<F>>, removed: &Leaving<'_>, demand: u64,
    polling: &&mut ViewSeen, polls: &&mut Drains<F>, prefixes: &Prefixes<F>,
    handle: LeavingHandle, credits: &&mut Map<int, DrainCredits>,
    consume: impl FnMut(F), test: impl FnMut(&F) -> bool,
    tracked out: (u64, Ghost<Visits<F>>, Tracked<Batches<F>>, Tracked<LeavingHandle>),
    stage: usize, stages: usize, cancelled: bool, filtered: bool, stopped: O, dropped: O, success: O,
    step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O, R, C>),
    abandon: impl FnOnce(F), advance: impl FnOnce(F, Route<R, C>), park: impl FnOnce(F, ()),
    terminal: impl FnOnce(F, O), decision: Transition,
    history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
    next: usize, route: impl Fn(usize) -> (bool, Option<R>), ordered: bool, target: Option<R>,
    prior_policy: impl FnOnce() -> Option<R>, default: impl FnOnce() -> R, policy: Option<R>,
    cpu: impl FnOnce() -> Option<C>, origin: Option<C>, id: u64, base: u64, seed: u64,
    mix: impl FnOnce(u64) -> u64, mixed: u64, hash: u64,
    take: impl FnOnce(F, O) -> (F, Notice<'a, O>),
    recycle: impl FnOnce(F, Notice<'a, O>) -> (Result<(), P>, Notice<'a, O>),
    send: impl FnOnce(Notice<'a, O>), recycled: Result<(), P>,
    gate: &'a Admission, slot: &'a Slot<O>, value: O, entry: Tracked<Credit>, grant: Tracked<Grant<O>>,
    publish: impl FnOnce(&'a Slot<O>, O, Option<&'a Admission>) -> Option<&'a Admission>,
    complete: impl FnOnce(&'a Admission), end: impl FnOnce(),
    writing: Tracked<ViewSeen>, finishing: &&mut ViewSeen,
    tracked sent: (bool, Tracked<Option<Published<O>>>),
    tracked taken: (Option<O>, Tracked<Option<Taken<O>>>),
    finished: ((), (Tracked<Credit>, Ghost<u64>, Ghost<Credit>)),
)
    requires
        gate.capacity(space@, 1), call_ensures(Slot::_VERUS_VERIFIED_new, (Ghost(true),), (*slot, grant)),
        prepare.requires((input, (slot, switch))),
        forall|f: F, s: Handle<O>| #[trigger] prepare.ensures((input, (slot, switch)), (f, s))
            ==> s == (slot, switch) && offer.requires((f,)) && dispose.requires((f,)),
        forall|f: F, rejected: F| #[trigger] offer.ensures((f,), Err(rejected)) ==> rejected == f,
        call_ensures(_VERUS_VERIFIED_start, (gate, input, (slot, switch), prepare, offer, dispose,
            space, Tracked(*entering)), (Ok(reporter), (entry, prior, offered))),
        count.wf(), count.shared(), before.requires(()),
        held@ != count.count_ns(), held@ != count.issuer_ns(), held@ != count.authority_ns(),
        closed@ matches Some(w) ==> w.instance_id() == count.id()
            && mut_ref_current(*posting)@.contains(w.element().1),
        producer.checked_out(), producer.producer_partitions().len() > 0,
        mut_ref_current(*offers).matches(producer.dispatch_identity(), producer.producer_partitions()),
        mut_ref_current(*writers).ready_for(producer.producer_partitions(), mut_ref_current(*posting)@),
        destination.funded(producer.producer_partitions().len(), &mut_ref_current(*writers),
            &mut_ref_current(*funds), count.id()),
        mut_ref_current(*posting)@.contains(mut_ref_future(*entering)@),
        offer.ensures((offered@.unwrap().0,), offered@.unwrap().1) ==>
            call_ensures(_VERUS_VERIFIED_publish_counted,
                (count, offered@.unwrap().0, producer, destination, before, Tracked(*offers),
                    Tracked(*writers), Tracked(*funds), Tracked(*posting), held, closed),
                (offered@.unwrap().1, publication)),
        offered@.unwrap().1.is_err() ==> writing@@.contains(mut_ref_future(*posting)@),
        offered@.unwrap().1.is_ok() ==> {
            let p = publication.0@ as int;
            let consumer = mut_ref_current(*queue).payload_value();
            let position = publication.1@.unwrap().slot_position();
            &&& *sessions == mut_ref_future(*writers)
            &&& removed.wf() && removed.id() == count.id() && handle.id() == removed.handle_id()
            &&& consumer.funded_drain(*credits, removed.id())
            &&& queue.active() && consumer.checked_out() && consumer.consumer_partitions().len() > 0
            &&& polls.matches(consumer.dispatch_identity(), consumer.consumer_partitions())
            &&& forall|f: F| #[trigger] call_requires(consume, (f,))
            &&& forall|f: &F| #[trigger] call_requires(test, (f,))
            &&& prefixes.contains_key(p) && prefixes[p].item(position) == publication.1@.unwrap().item()
            &&& prefixes[p].visible(&consumer.live_consumers()[p], position, mut_ref_current(*polling)@)
            &&& call_ensures(_VERUS_VERIFIED_deliver,
                (*queue, removed, consume, test, demand, Tracked(*polling), Tracked(*polls),
                    Tracked(Some(prefixes)), Tracked(handle), Tracked(*credits)),
                (out.0, (out.1, out.2, out.3)))
            &&& 0 <= p < out.1@.len() && 0 <= j < out.2@[p].items.len()
            &&& consumer.live_consumers()[p].mp_attached_at(out.2@[p].before)
            &&& sessions.sessions[p].matches_consumer(&mut_ref_future(*queue).payload_value().live_consumers()[p])
            &&& consumer.live_consumers()[p].mp_consumed() + j == position
            &&& mut_ref_current(*reading)@.contains(out.2@[p].mp[j].published_view())
        },
        offered@.unwrap().1.is_ok() ==> {
            let f = out.2@[publication.0@ as int].items[j];
            call_ensures(consume, (f,), ()) ==> frame_step(f, stage, stages, cancelled, filtered,
                stopped, dropped, success, step, decide, abandon, advance, park, terminal, decision,
                switch, history, reading, sampled, next, route, ordered, target, prior_policy, default,
                policy, cpu, origin, id, base, seed, mix, mixed, hash)
        },
        !advancing(offered@.unwrap().1.is_ok(), sampled.0, cancelled, filtered, stage, stages) ==> {
            let f = offered@.unwrap().0;
            &&& offered@.unwrap().1.is_ok() ==> writing@@.contains(mut_ref_future(*reading)@)
            &&& value == if offered@.unwrap().1.is_err() || !sampled.0 || cancelled {
                stopped
            } else if filtered {
                dropped
            } else {
                success
            }
            &&& offered@.unwrap().1.is_ok() ==> {
                &&& take.requires((f, value))
                &&& forall|ready: F, after: Notice<O>|
                    #[trigger] take.ensures((f, value), (ready, after)) ==>
                        after == (value, slot, gate) && recycle.requires((ready, after))
                &&& forall|ready: F, after: Notice<O>, result: Result<(), P>, receipt: Notice<O>|
                    #[trigger] recycle.ensures((ready, after), (result, receipt)) ==> receipt == after
                &&& send.requires(((value, slot, gate),))
                &&& (if sampled.0 { terminal.ensures((f, value), ()) } else { abandon.ensures((f,), ()) }) ==>
                    call_ensures(retire, (f, value, take, recycle, send), recycled)
            }
            &&& publish.requires((slot, value, Some(gate))) && complete.requires((gate,)) && end.requires(())
            &&& forall|s: &Slot<O>, next: Option<&Admission>|
                #[trigger] publish.ensures((s, value, Some(gate)), next) ==> next == Some(gate)
            &&& (if offered@.unwrap().1.is_err() { dispose.ensures((f,), ()) }
                else { send.ensures(((value, slot, gate),), ()) }) ==>
                    call_ensures(report, (value, Some(slot), Some(gate), publish, complete), ())
            &&& publish.ensures((slot, value, Some(gate)), Some(gate)) ==> call_ensures(
                Slot::_VERUS_VERIFIED_publish, (slot, value, grant, writing), sent)
            &&& call_ensures(Slot::_VERUS_VERIFIED_take, (slot, Tracked(sent.1@.unwrap().1)), taken)
            &&& complete.ensures((gate,), ()) ==> call_ensures(Admission::_VERUS_VERIFIED_chain_finished,
                (gate, end, entry, Tracked(*finishing)), finished)
            &&& mut_ref_current(*finishing)@ == writing@@
        },
    ensures
        reporter == (slot, switch) && prior@ < CLOSED && offered@.is_some(),
        prepare.ensures((input, (slot, switch)), (offered@.unwrap().0, (slot, switch))),
        offer.ensures((offered@.unwrap().0,), offered@.unwrap().1),
        offered@.unwrap().1.is_err() ==> offered@.unwrap().1 == Err(offered@.unwrap().0)
            && dispose.ensures((offered@.unwrap().0,), ()),
        closed@.is_some() ==> taken.0 == Some(stopped) && offered@.unwrap().1.is_err(),
        offered@.unwrap().1.is_err() ==> publication.1@.is_none()
            && mut_ref_future(*offers).events() == mut_ref_current(*offers).events()
            && (publication.2@.0 matches Err(left) && left.count() == 1 && left.instance_id() == count.id()),
        offered@.unwrap().1.is_err() ==> taken.0 == Some(stopped),
        offered@.unwrap().1.is_ok() ==> {
            let f = offered@.unwrap().0;
            let p = publication.0@ as int;
            &&& publication.2@.1.instance_id() == count.id() && count.id() == removed.id()
            &&& out.3@.id() == removed.handle_id() && out.3@@.0 == handle@.0 + out.0
            &&& out.0 <= demand && out.1@[p].0 == publication.0@
            &&& destination.recorded(&mut_ref_current(*offers), &mut_ref_future(*offers),
                producer.producer_partitions(), publication.0@, f)
            &&& prefixes[p].item(publication.1@.unwrap().slot_position()) == Some(f)
            &&& publication.2@.0.is_ok() && out.2@[p].items[j] == f
            &&& out.2@[p].mp[j].position() == publication.1@.unwrap().slot_position()
            &&& call_ensures(test, (&f,), false) && call_ensures(consume, (f,), ())
            &&& publication.1@ matches Some(r) && r.item() == Some(f)
                && r.started_at().contains(mut_ref_current(*entering)@)
                && r.completed_at() == mut_ref_future(*posting)@
                && r.completed_at() == out.2@[p].mp[j].published_view()
                && mut_ref_current(*reading)@.contains(r.completed_at())
                && mut_ref_future(*reading)@.contains(r.completed_at())
                && out.2@[p].after.contains(r.completed_at())
            &&& mut_ref_future(*reading)@.contains(mut_ref_current(*entering)@)
        },
        advancing(offered@.unwrap().1.is_ok(), sampled.0, cancelled, filtered, stage, stages) ==>
            gate.active(entry@) && slot.fresh(grant@) &&
            routed(offered@.unwrap().0, advance, stage, next, route, ordered, target, default, policy,
                cpu, origin, id, base, seed, mix, mixed, hash),
        !advancing(offered@.unwrap().1.is_ok(), sampled.0, cancelled, filtered, stage, stages) ==> {
            &&& offered@.unwrap().1.is_ok() ==> {
                &&& !sampled.0 || cancelled ==> taken.0 == Some(stopped)
                &&& sampled.0 && !cancelled && filtered ==> taken.0 == Some(dropped)
                &&& sampled.0 && !cancelled && !filtered ==> taken.0 == Some(success)
                &&& send.ensures(((value, slot, gate),), ())
            }
            &&& sent.0 && sent.1@.is_some() && taken.0 == Some(value)
            &&& sent.1@.unwrap().1.unwrap().1@.contains(mut_ref_current(*entering)@)
            &&& sent.1@.unwrap().1.unwrap().1@.contains(writing@@)
            &&& mut_ref_future(*finishing)@.contains(writing@@)
            &&& finished.1.2@ == entry@ && gate.capacity(finished.1.0@, 1)
            &&& finished.1.1@ == CLOSED + 1 ==> end.ensures((), ())
        },
    opens_invariants [sessions.sessions[publication.0@ as int].namespace()]
{
    assert(call_requires(Slot::<O>::_VERUS_VERIFIED_new, (Ghost(true),)));
    assert(call_requires(_VERUS_VERIFIED_start,
        (gate, input, (slot, switch), prepare, offer, dispose, space, Tracked(*entering))));
    assert(gate.active(entry@) && offered@.is_some());
    let (root, outcome) = offered@.unwrap();
    assert(call_requires(_VERUS_VERIFIED_publish_counted, (count, root, producer, destination,
        before, Tracked(*offers), Tracked(*writers), Tracked(*funds), Tracked(*posting), held, closed)));
    if outcome.is_ok() {
        let p = publication.0@ as int;
        assert(sessions.sessions.contains_key(p));
        assert(call_requires(_VERUS_VERIFIED_deliver,
            (*queue, removed, consume, test, demand, Tracked(*polling), Tracked(*polls),
                Tracked(Some(prefixes)), Tracked(handle), Tracked(*credits))));
        assert(closed@.is_none());
        let attempt = (*offers, *writers, *funds, *posting, held@, publication);
        counted_frame_reaches_the_consumer(before, count, producer, destination, root, outcome, attempt,
            sessions, publication.1.borrow().tracked_borrow(), out.2.borrow(), credit, p, j,
            queue, removed, demand, polling, polls, handle, credits, consume, test, Some(prefixes), out);
        assert(out.2@[p].items[j] == root);
        assert(out.1@[p].0 == publication.0@);
        assert(call_ensures(consume, (root,), ()));
        step_selects_the_next_stage_or_retirement(root, stage, stages, cancelled, filtered,
            stopped, dropped, success, step, decide, abandon, advance, park, terminal, decision,
            switch, history, reading, sampled, next, route, ordered, target, prior_policy, default,
            policy, cpu, origin, id, base, seed, mix, mixed, hash);
        if advancing(true, sampled.0, cancelled, filtered, stage, stages) { return; }
        assert(call_ensures(retire, (root, value, take, recycle, send), recycled));
        assert(call_requires(retire, (root, value, take, recycle, send)));
        assert(send.ensures(((value, slot, gate),), ()));
    } else {
        assert(dispose.ensures((root,), ()));
    }
    assert(call_requires(report, (value, Some(slot), Some(gate), publish, complete)));
    assert(call_requires(Slot::_VERUS_VERIFIED_publish, (slot, value, grant, writing)));
    assert(call_requires(Slot::_VERUS_VERIFIED_take, (slot, Tracked(sent.1@.unwrap().1))));
    assert(call_requires(Admission::_VERUS_VERIFIED_chain_finished,
        (gate, end, entry, Tracked(*finishing))));
    slot.same_result(&sent.1.borrow().tracked_borrow().0,
        taken.1.borrow().tracked_borrow(), value, taken.0);
}

proof fn run_refused_after_admission<'a, I, F: CompactPointer, O>(
    input: I, gate: &'a Admission, space: Tracked<Credit>, entering: &&mut ViewSeen,
    prepare: impl FnOnce(I, ()) -> (F, ()), dispose: impl FnOnce(F), result: Result<(), I>,
    offer: impl FnOnce(F) -> Result<(), F>,
    count: &ClosableCount, producer: &Writer<F>, before: impl FnOnce(),
    offers: &&mut Offers<F>, writers: &&mut Writers<F>, funds: &&mut Map<int, OfferBudget>,
    posting: &&mut ViewSeen, held: Ghost<int>, closed: &CountMachine::closed_at,
    tracked publication: (Ghost<usize>, Tracked<Option<QueueReceipt<F>>>, Tracked<Settlement>),
    receipt: (Tracked<Credit>, Ghost<u64>, Ghost<Option<(F, Result<(), F>)>>),
    cancelled: O, publish: impl FnOnce((), O, Option<&'a Admission>) -> Option<&'a Admission>,
    complete: impl FnOnce(&'a Admission), end: impl FnOnce(),
    finishing: &&mut ViewSeen, finished: ((), (Tracked<Credit>, Ghost<u64>, Ghost<Credit>)),
)
    requires
        gate.capacity(space@, 1), prepare.requires((input, ())),
        forall|f: F| #[trigger] dispose.requires((f,)),
        forall|f: F| #[trigger] offer.requires((f,)),
        forall|f: F, r: F| #[trigger] offer.ensures((f,), Err(r)) ==> r == f,
        call_ensures(_VERUS_VERIFIED_start, (gate, input, (), prepare, offer, dispose,
            space, Tracked(*entering)), (result, receipt)),
        count.wf(), count.shared(), before.requires(()),
        held@ != count.count_ns(), held@ != count.issuer_ns(), held@ != count.authority_ns(),
        closed.instance_id() == count.id()
            && mut_ref_current(*posting)@.contains(closed.element().1),
        producer.checked_out(), producer.producer_partitions().len() > 0,
        mut_ref_current(*offers).matches(producer.dispatch_identity(), producer.producer_partitions()),
        mut_ref_current(*writers).ready_for(producer.producer_partitions(), mut_ref_current(*posting)@),
        Destination::Random.funded(producer.producer_partitions().len(), &mut_ref_current(*writers),
            &mut_ref_current(*funds), count.id()),
        mut_ref_current(*posting)@.contains(mut_ref_future(*entering)@),
        result.is_ok() ==> offer.ensures((receipt.2@.unwrap().0,), receipt.2@.unwrap().1) ==>
            call_ensures(_VERUS_VERIFIED_publish_counted,
                (count, receipt.2@.unwrap().0, producer, Destination::Random, before, Tracked(*offers),
                    Tracked(*writers), Tracked(*funds), Tracked(*posting), held, Tracked(Some(closed))),
                (receipt.2@.unwrap().1, publication)),
        complete.requires((gate,)), end.requires(()),
        forall|next: Option<&'a Admission>|
            #[trigger] publish.ensures(((), cancelled, Some(gate)), next) ==> next == Some(gate),
        receipt.2@ matches Some((f, _)) ==> dispose.ensures((f,), ()) ==>
            call_ensures(report, (cancelled, None, Some(gate), publish, complete), ()),
        complete.ensures((gate,), ()) ==> call_ensures(Admission::_VERUS_VERIFIED_chain_finished,
            (gate, end, receipt.0, Tracked(*finishing)), finished),
        mut_ref_current(*finishing)@.contains(mut_ref_future(*posting)@),
    ensures
        result.is_err() ==> result == Err(input) && receipt.0 == space && receipt.2@.is_none(),
        result.is_ok() ==> publication.1@.is_none()
            && mut_ref_future(*offers).events() == mut_ref_current(*offers).events()
            && (publication.2@.0 matches Err(left) && left.count() == 1 && left.instance_id() == count.id()),
        result.is_ok() ==> (receipt.2@ matches Some((f, sent)) && sent == Err(f)
            && prepare.ensures((input, ()), (f, ())) && dispose.ensures((f,), ())
            && complete.ensures((gate,), ()) && finished.1.2@ == receipt.0@ && gate.capacity(finished.1.0@, 1)
            && mut_ref_future(*finishing)@.contains(mut_ref_current(*entering)@)),
{
    assert(call_requires(_VERUS_VERIFIED_start,
        (gate, input, (), prepare, offer, dispose, space, Tracked(*entering))));
    if result.is_ok() {
        let f = receipt.2@.unwrap().0;
        assert(call_requires(_VERUS_VERIFIED_publish_counted, (count, f, producer, Destination::Random,
            before, Tracked(*offers), Tracked(*writers), Tracked(*funds), Tracked(*posting), held,
            Tracked(Some(closed)))));
        assert(receipt.2@.unwrap().1 == Err(f));
        assert(dispose.ensures((f,), ()));
        assert(call_requires(report, (cancelled, None, Some(gate), publish, complete)));
        assert(call_requires(Admission::_VERUS_VERIFIED_chain_finished,
            (gate, end, receipt.0, Tracked(*finishing))));
    }
}

} // verus!
