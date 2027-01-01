// verus: proven
//! Receipts across runner admission, queue transfer, finalization and slot publication.

use super::admission::{Admission, CLOSED, Credit};
use super::cancellation::Cancellation;
use super::contracts::{
    Drains, Handle as Consumer, Offers, Published as QueueReceipt, Settlement, Writers,
};
use super::frame_ownership::dispatch_owner;
use super::generic_defaults::refuse;
use super::outcome::{Grant, Published, Slot, Taken};
use super::pipeline_report::report;
use super::pipeline_transition::{Transition, transition};
use super::step_terminal::retire;
use super::step_transfer::{self, Action};
use super::submission::_VERUS_VERIFIED_start;
use super::transfer::{
    _VERUS_VERIFIED_close_publication, _VERUS_VERIFIED_publish_counted, Destination, Reader, Writer,
};
use crate::frame_ordering::{SwitchRead, sample_liveness};
use core::sync::atomic::Ordering;
use euhedral_data_structures::atomics::{
    ClosableCount, CountMachine, PaddedAtomicLong, WordCursors,
};
use euhedral_data_structures::queues::partitioned::OfferBudget;
use euhedral_data_structures::queues::{CompactPointer, PartitionPoll, PointerSlot, Single};
use euhedral_weak_memory::atomic_weak::full_fence::{
    Event, EventKind, LocalOrder, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, PAtomicWeakBool, StoreData, group_view_history,
};
use euhedral_weak_memory::thread_view::ViewSeen;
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

type Movement<O> = Action<usize, (), O>;

spec fn movement<O>(decision: Transition, stopped: O, dropped: O, success: O) -> Movement<O> {
    match decision {
        Transition::Advance(next) => Action::Advance(next),
        Transition::Cancelled => Action::Finish(stopped),
        Transition::Filtered => Action::Finish(dropped),
        Transition::Success => Action::Finish(success),
    }
}

proof fn step_selects_the_next_stage_or_retirement<F, O>(
    frame: F, stage: usize, stages: usize, cancelled: bool, filtered: bool,
    stopped: O, dropped: O, success: O,
    step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O>),
    abandon: impl FnOnce(F), advance: impl FnOnce(F, usize), park: impl FnOnce(F, ()),
    terminal: impl FnOnce(F, O), decision: Transition,
    switch: &PAtomicWeakBool, history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
)
    requires
        step.requires((frame,)), stage < stages, switch.loc() == history.loc(),
        call_ensures(dispatch_owner, (frame, step), ()),
        call_ensures(sample_liveness, (Some(switch), Tracked(*reading), Tracked(Some(history))), sampled),
        decide.requires((frame,)), abandon.requires((frame,)),
        forall|n: usize| #[trigger] advance.requires((frame, n)),
        forall|t: O| #[trigger] terminal.requires((frame, t)),
        forall|f: F, a: Movement<O>| #[trigger] decide.ensures((frame,), (f, a)) ==>
            f == frame && call_ensures(transition, (stage, stages, cancelled, filtered), decision)
                && a == movement(decision, stopped, dropped, success),
        step.ensures((frame,), ()) ==> call_ensures(step_transfer::dispatch,
            (frame, sampled.0, decide, abandon, advance, park, terminal), ()),
    ensures
        sampled.1@ matches Some(read) && read.recorded_in(*history) && read.stopped == !sampled.0,
        !sampled.0 ==> abandon.ensures((frame,), ()),
        sampled.0 && cancelled ==> terminal.ensures((frame, stopped), ()),
        sampled.0 && !cancelled && filtered ==> terminal.ensures((frame, dropped), ()),
        sampled.0 && !cancelled && !filtered && stage + 1 == stages ==>
            terminal.ensures((frame, success), ()),
        sampled.0 && !cancelled && !filtered && stage + 1 < stages ==>
            advance.ensures((frame, (stage + 1) as usize), ()),
{
    assert(call_requires(sample_liveness, (Some(switch), Tracked(*reading), Tracked(Some(history)))));
    assert(call_requires(dispatch_owner, (frame, step)));
    assert(call_requires(transition, (stage, stages, cancelled, filtered)));
    assert(call_requires(step_transfer::dispatch,
        (frame, sampled.0, decide, abandon, advance, park, terminal)));
}

type Removal<F> = (Option<F>,
    (Ghost<Option<(usize, Consumer<F>, Option<F>)>>, Tracked<Option<PartitionPoll<F, PointerSlot<F>>>>));

type Handle<'a, O> = (&'a Slot<O>, &'a PAtomicWeakBool);
type Notice<'a, O> = (O, &'a Slot<O>, &'a Admission);

proof fn report_publishes_to_the_original_slot<'a, I, F: CompactPointer, O, P>(
    input: I, switch: &'a PAtomicWeakBool,
    space: Tracked<Credit>, entering: &&mut ViewSeen,
    prepare: impl FnOnce(I, Handle<'a, O>) -> (F, Handle<'a, O>),
    offer: impl FnOnce(F) -> Result<(), F>, dispose: impl FnOnce(F),
    reporter: Handle<'a, O>, prior: Ghost<u64>, offered: Ghost<Option<(F, Result<(), F>)>>,
    count: &ClosableCount, producer: &Writer<F>, destination: Destination, before: impl FnOnce(),
    offers: &&mut Offers<F>, writers: &&mut Writers<F>, funds: &&mut Map<int, OfferBudget>,
    posting: &&mut ViewSeen, held: Ghost<int>, closed: Tracked<Option<&CountMachine::closed_at>>,
    tracked publication: (Ghost<usize>, Tracked<Option<QueueReceipt<F>>>, Tracked<Settlement>),
    reader: &&mut Reader<F>, polls: &&mut Drains<F>, polling: &&mut ViewSeen,
    tracked removed: Removal<F>,
    stage: usize, stages: usize, cancelled: bool, filtered: bool, stopped: O, dropped: O, success: O,
    step: impl FnOnce(F), decide: impl FnOnce(F) -> (F, Movement<O>),
    abandon: impl FnOnce(F), advance: impl FnOnce(F, usize), park: impl FnOnce(F, ()),
    terminal: impl FnOnce(F, O), decision: Transition,
    history: &AtomicPointsTo<bool>, reading: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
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
            let consumer = mut_ref_current(*reader);
            let i = publication.0@;
            let front = Some(&publication.1@.unwrap());
            &&& consumer.checked_out() && i < consumer.consumer_partitions().len()
            &&& mut_ref_current(*polls).matches(consumer.dispatch_identity(), consumer.consumer_partitions())
            &&& consumer.live_consumers()[i as int].mp_consumed() == publication.1@.unwrap().slot_position()
            &&& consumer.visible_entry(i as int, front, mut_ref_current(*polling)@)
            &&& mut_ref_current(*polling)@.contains(mut_ref_future(*posting)@)
            &&& call_ensures(Reader::_VERUS_VERIFIED_poll_partition, (*reader, i, Tracked(*polling),
                Tracked(*polls), Tracked(front)), removed)
            &&& mut_ref_current(*reading)@.contains(mut_ref_future(*polling)@)
            &&& writing@@.contains(mut_ref_future(*reading)@)
        },
        offered@.unwrap().1.is_ok() ==> {
            let f = removed.0.unwrap();
            &&& step.requires((f,)) && stage < stages && switch.loc() == history.loc()
            &&& call_ensures(dispatch_owner, (f, step), ())
            &&& call_ensures(sample_liveness,
                (Some(switch), Tracked(*reading), Tracked(Some(history))), sampled)
            &&& decide.requires((f,)) && abandon.requires((f,))
            &&& forall|n: usize| #[trigger] advance.requires((f, n))
            &&& forall|t: O| #[trigger] terminal.requires((f, t))
            &&& forall|owner: F, a: Movement<O>| #[trigger] decide.ensures((f,), (owner, a)) ==>
                owner == f && call_ensures(transition, (stage, stages, cancelled, filtered), decision)
                    && a == movement(decision, stopped, dropped, success)
            &&& step.ensures((f,), ()) ==> call_ensures(step_transfer::dispatch,
                (f, sampled.0, decide, abandon, advance, park, terminal), ())
            &&& !sampled.0 || cancelled || filtered || stage + 1 == stages
        },
        value == if offered@.unwrap().1.is_err() || !sampled.0 || cancelled {
            stopped
        } else if filtered {
            dropped
        } else {
            success
        },
        take.requires((offered@.unwrap().0, value)),
        forall|ready: F, after: Notice<O>|
            #[trigger] take.ensures((offered@.unwrap().0, value), (ready, after)) ==>
                after == (value, slot, gate) && recycle.requires((ready, after)),
        forall|ready: F, after: Notice<O>, result: Result<(), P>, receipt: Notice<O>|
            #[trigger] recycle.ensures((ready, after), (result, receipt)) ==> receipt == after,
        send.requires(((value, slot, gate),)),
        offered@.unwrap().1.is_ok() ==> {
            let f = removed.0.unwrap();
            (if sampled.0 { terminal.ensures((f, value), ()) } else { abandon.ensures((f,), ()) }) ==>
                call_ensures(retire, (f, value, take, recycle, send), recycled)
        },
        publish.requires((slot, value, Some(gate))), complete.requires((gate,)), end.requires(()),
        forall|s: &Slot<O>, next: Option<&Admission>|
            #[trigger] publish.ensures((s, value, Some(gate)), next) ==> next == Some(gate),
        (if offered@.unwrap().1.is_err() { dispose.ensures((offered@.unwrap().0,), ()) }
            else { send.ensures(((value, slot, gate),), ()) }) ==>
                call_ensures(report, (value, Some(slot), Some(gate), publish, complete), ()),
        publish.ensures((slot, value, Some(gate)), Some(gate)) ==> call_ensures(
            Slot::_VERUS_VERIFIED_publish, (slot, value, grant, writing), sent),
        call_ensures(Slot::_VERUS_VERIFIED_take, (slot, Tracked(sent.1@.unwrap().1)), taken),
        complete.ensures((gate,), ()) ==> call_ensures(Admission::_VERUS_VERIFIED_chain_finished,
            (gate, end, entry, Tracked(*finishing)), finished),
        mut_ref_current(*finishing)@ == writing@@,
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
        offered@.unwrap().1.is_ok() ==> removed.0 == Some(offered@.unwrap().0)
            && (!sampled.0 || cancelled ==> taken.0 == Some(stopped))
            && (sampled.0 && !cancelled && filtered ==> taken.0 == Some(dropped))
            && (sampled.0 && !cancelled && !filtered ==> taken.0 == Some(success))
            && send.ensures(((value, slot, gate),), ())
            && (publication.1@ matches Some(r) && r.item() == Some(offered@.unwrap().0)
                && r.started_at().contains(mut_ref_current(*entering)@)
                && r.completed_at() == mut_ref_future(*posting)@),
        sent.0 && sent.1@.is_some(), taken.0 == Some(value),
        sent.1@.unwrap().1.unwrap().1@.contains(mut_ref_current(*entering)@),
        sent.1@.unwrap().1.unwrap().1@.contains(writing@@),
        mut_ref_future(*finishing)@.contains(writing@@),
        finished.1.2@ == entry@, gate.capacity(finished.1.0@, 1),
        finished.1.1@ == CLOSED + 1 ==> end.ensures((), ()),
{
    assert(call_requires(Slot::<O>::_VERUS_VERIFIED_new, (Ghost(true),)));
    assert(call_requires(_VERUS_VERIFIED_start,
        (gate, input, (slot, switch), prepare, offer, dispose, space, Tracked(*entering))));
    assert(gate.active(entry@) && offered@.is_some());
    let (root, outcome) = offered@.unwrap();
    assert(call_requires(_VERUS_VERIFIED_publish_counted, (count, root, producer, destination,
        before, Tracked(*offers), Tracked(*writers), Tracked(*funds), Tracked(*posting), held, closed)));
    if outcome.is_ok() {
        Single::requires_exclusive_ownership();
        let i = publication.0@;
        let front = Some(&publication.1@.unwrap());
        assert(call_requires(Reader::_VERUS_VERIFIED_poll_partition, (*reader, i,
            Tracked(*polling), Tracked(*polls), Tracked(front))));
        assert(removed.0 == Some(root));
        step_selects_the_next_stage_or_retirement(root, stage, stages, cancelled, filtered,
            stopped, dropped, success, step, decide, abandon, advance, park, terminal, decision,
            switch, history, reading, sampled);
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

proof fn run_refused_after_admission<'a, I, F, O>(
    input: I, gate: &'a Admission, space: Tracked<Credit>, entering: &&mut ViewSeen,
    prepare: impl FnOnce(I, ()) -> (F, ()), dispose: impl FnOnce(F), result: Result<(), I>,
    receipt: (Tracked<Credit>, Ghost<u64>, Ghost<Option<(F, Result<(), F>)>>),
    cancelled: O, publish: impl FnOnce((), O, Option<&'a Admission>) -> Option<&'a Admission>,
    complete: impl FnOnce(&'a Admission), end: impl FnOnce(),
    finishing: &&mut ViewSeen, finished: ((), (Tracked<Credit>, Ghost<u64>, Ghost<Credit>)),
)
    requires
        gate.capacity(space@, 1), prepare.requires((input, ())),
        forall|f: F| #[trigger] dispose.requires((f,)),
        call_ensures(_VERUS_VERIFIED_start, (gate, input, (), prepare, refuse::<F>, dispose,
            space, Tracked(*entering)), (result, receipt)),
        complete.requires((gate,)), end.requires(()),
        forall|next: Option<&'a Admission>|
            #[trigger] publish.ensures(((), cancelled, Some(gate)), next) ==> next == Some(gate),
        receipt.2@ matches Some((f, _)) ==> dispose.ensures((f,), ()) ==>
            call_ensures(report, (cancelled, None, Some(gate), publish, complete), ()),
        complete.ensures((gate,), ()) ==> call_ensures(Admission::_VERUS_VERIFIED_chain_finished,
            (gate, end, receipt.0, Tracked(*finishing)), finished),
        mut_ref_current(*finishing)@.contains(mut_ref_future(*entering)@),
    ensures
        result.is_err() ==> result == Err(input) && receipt.0 == space && receipt.2@.is_none(),
        result.is_ok() ==> (receipt.2@ matches Some((f, sent)) && sent == Err(f)
            && prepare.ensures((input, ()), (f, ())) && dispose.ensures((f,), ())
            && complete.ensures((gate,), ()) && finished.1.2@ == receipt.0@ && gate.capacity(finished.1.0@, 1)
            && mut_ref_future(*finishing)@.contains(mut_ref_current(*entering)@)),
{
    assert(call_requires(_VERUS_VERIFIED_start,
        (gate, input, (), prepare, refuse::<F>, dispose, space, Tracked(*entering))));
    if result.is_ok() {
        let f = receipt.2@.unwrap().0;
        assert(call_requires(refuse, (f,)));
        assert(dispose.ensures((f,), ()));
        assert(call_requires(report, (cancelled, None, Some(gate), publish, complete)));
        assert(call_requires(Admission::_VERUS_VERIFIED_chain_finished,
            (gate, end, receipt.0, Tracked(*finishing))));
    }
}

} // verus!
