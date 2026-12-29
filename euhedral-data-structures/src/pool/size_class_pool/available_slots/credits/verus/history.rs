// verus: proven
//! The current value of an atomic that is changed only by read-modify-write.

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::model::{Availability, Snapshot, subset_len_le};
use super::reads::ReadHistory;
use crate::pool::trusted::history::contiguous;

verus! {

broadcast use group_view_history;

/// Count only changes up to this read. A zero-mask RMW may advance
/// the timestamp without changing any slot.
#[verifier::opaque]
pub open spec fn changes<T>(h: AtomicHistory<T>, bits: spec_fn(T) -> u64, through: nat) -> Set<nat> {
    h.dom().filter(|t: nat| 0 < t <= through && h.contains_timestamp((t-1) as nat)
        && bits(h.value(t)) != bits(h.value((t-1) as nat)))
}

pub proof fn initial<T>(h: AtomicHistory<T>, bits: spec_fn(T) -> u64, first: nat)
    requires contiguous(h, first, first),
    ensures changes(h, bits, first).len() == 0,
{
    reveal(changes);
    assert(changes(h, bits, first) =~= Set::empty());
}

pub proof fn through_latest<T>(h: AtomicHistory<T>, bits: spec_fn(T) -> u64, at: nat, last: nat)
    requires at <= last,
    ensures changes(h, bits, at).len() <= changes(h, bits, last).len(),
{
    reveal(changes);
    assert(changes(h, bits, at).subset_of(changes(h, bits, last)));
    subset_len_le(changes(h, bits, at), changes(h, bits, last));
}

proof fn advance<T>(
    h: AtomicHistory<T>, bits: spec_fn(T) -> u64, first: nat, last: nat, before: nat, at: nat,
)
    requires contiguous(h, first, last), first <= before < at <= last,
        bits(h.value(before)) != bits(h.value(at)),
    ensures changes(h, bits, before).len() < changes(h, bits, at).len(),
    decreases at - before,
{
    let prior = (at-1) as nat;
    if bits(h.value(prior)) != bits(h.value(at)) {
        reveal(changes);
        let old = changes(h, bits, before);
        let new = changes(h, bits, at);
        assert(h.contains_timestamp(at) && h.contains_timestamp(prior));
        assert(new.contains(at));
        assert(!old.contains(at));
        assert(old.insert(at).subset_of(new));
        subset_len_le(old.insert(at), new);
    } else {
        advance(h, bits, first, last, before, prior);
        through_latest(h, bits, prior, at);
    }
}

proof fn earlier<T>(
    h: AtomicHistory<T>, bits: spec_fn(T) -> u64, at: nat, value: T, view: ThreadView, time: nat,
)
    requires time < at,
    ensures changes(h.insert(at, value, view), bits, time) == changes(h, bits, time),
{
    reveal(changes);
    assert(changes(h.insert(at, value, view), bits, time) =~= changes(h, bits, time)) by {
        assert forall|i: nat| 0 < i <= time implies
            #[trigger] h.get(i) == h.insert(at, value, view).get(i)
                && h.get((i-1) as nat) == h.insert(at, value, view).get((i-1) as nat) by {}
    }
}

pub type ReadLog = (ReadHistory::Instance, ReadHistory::entries);
pub type Read = ReadHistory::reads;

pub tracked struct Seen<T> {
    tracked witness: Read,
    tracked snapshot: Option<Availability::snapshots>,
    ghost point: AtomicPointsTo<T>,
}

impl<T> Seen<T> {
    pub closed spec fn sample(self) -> Option<Availability::snapshots> {
        self.snapshot
    }

    pub proof fn annotate(tracked self, tracked stamp: Availability::snapshots)
        -> (tracked out: Self)
        ensures
            out.sample() == Some(stamp), out.time() == self.time(),
            out.count() == self.count(), out.value() == self.value(),
            forall|loc: CellId, history: InstanceId, view: ThreadView|
                #[trigger] out.applies(loc, history, view) == self.applies(loc, history, view),
    {
        Seen { snapshot: Some(stamp), ..self }
    }

    pub proof fn predecessor(tracked &self) -> (tracked prior: Option<&Availability::snapshots>)
        ensures prior.is_some() == self.sample().is_some(),
            prior.is_some() ==> *prior.unwrap() == self.sample().unwrap(),
    {
        if self.snapshot.is_some() { Some(self.snapshot.tracked_borrow()) } else { None }
    }

    pub proof fn finish(tracked self) -> (tracked current: Option<Availability::snapshots>)
        ensures current == self.sample(),
    {
        self.snapshot
    }

    pub open spec fn measured(self) -> Snapshot {
        self.sample().unwrap().element()
    }

    pub open spec fn covered(self, id: InstanceId, capacity: nat) -> bool {
        &&& self.sample().is_some()
        &&& self.sample().unwrap().instance_id() == id
        &&& self.measured().active(capacity)
        &&& self.count() <= self.measured().edits
    }

    pub open spec fn follows(self, earlier: Self) -> bool {
        earlier.sample().is_some() ==> self.sample().is_some()
            && self.measured().follows(earlier.measured())
    }

    pub closed spec fn time(self) -> nat {
        self.witness.element().0
    }

    pub closed spec fn count(self) -> nat {
        self.witness.element().2
    }

    pub closed spec fn value(self) -> u64 {
        self.witness.element().1
    }

    pub closed spec fn belongs(self, loc: CellId, history: InstanceId) -> bool {
        self.witness.instance_id() == history && self.point.loc() == loc
    }

    pub closed spec fn applies(self, loc: CellId, history: InstanceId, view: ThreadView) -> bool {
        &&& self.belongs(loc, history)
        &&& observation(self.point, view, self.time())
    }


    pub proof fn latest_at(
        tracked &self, pt: AtomicPointsTo<T>, view: ThreadView,
        tracked log: &ReadLog, bits: spec_fn(T) -> u64, latest: nat,
    )
        requires
            read_log(pt.hist(), *log, bits), self.applies(pt.loc(), log.0.id(), view),
            pt.hist().is_max_timestamp(latest),
        ensures self.time() <= latest,
    {
        log.0.contains(self.time(), self.value(), self.count(), &log.1, &self.witness);
        assert(pt.hist().contains_timestamp(self.time()));
    }

    pub proof fn binds_word(tracked &self, loc: CellId, history: InstanceId, view: ThreadView)
        requires self.applies(loc, history, view),
        ensures self.belongs(loc, history),
    {}

}

pub open spec fn read_log<T>(h: AtomicHistory<T>, log: ReadLog, bits: spec_fn(T) -> u64) -> bool {
    &&& log.0.id() == log.1.instance_id()
    &&& forall|entry: (nat, u64, nat)| #[trigger] log.1.value().contains(entry)
        ==> h.contains_timestamp(entry.0) && bits(h.value(entry.0)) == entry.1
            && changes(h, bits, entry.0).len() == entry.2
}

pub open spec fn observation<T>(pt: AtomicPointsTo<T>, view: ThreadView, at: nat) -> bool {
    pt.get_timestamp(view).is_some() && at <= pt.get_timestamp(view).unwrap()
}

pub proof fn record_read<T>(
    pt: AtomicPointsTo<T>,
    tracked log: &mut ReadLog,
    bits: spec_fn(T) -> u64,
    at: nat,
    value: u64,
) -> (tracked out: Seen<T>)
    requires
        read_log(pt.hist(), *old(log), bits),
        pt.hist().contains_timestamp(at),
        bits(pt.hist().value(at)) == value,
    ensures
        read_log(pt.hist(), *final(log), bits),
        final(log).0.id() == old(log).0.id(),
        out.time() == at, out.sample().is_none(),
        out.value() == value,
        out.count() == changes(pt.hist(), bits, at).len(),
        forall|view: ThreadView| #[trigger] out.applies(pt.loc(), old(log).0.id(), view)
            <==> observation(pt, view, at),
{
    let count = changes(pt.hist(), bits, at).len();
    let tracked r = log.0.record(at, value, count, &mut log.1);
    assert forall|entry: (nat, u64, nat)| #[trigger] log.1.value().contains(entry)
        implies pt.hist().contains_timestamp(entry.0)
            && bits(pt.hist().value(entry.0)) == entry.1 && changes(pt.hist(), bits, entry.0).len() == entry.2 by {
        if entry != (at, value, count) {
            assert(old(log).1.value().contains(entry));
        }
    }
    Seen { witness: r, point: pt, snapshot: None }
}

pub proof fn extend_read_log<T>(
    old: AtomicHistory<T>,
    new: AtomicHistory<T>,
    log: ReadLog,
    bits: spec_fn(T) -> u64,
    at: nat,
    value: T,
    view: ThreadView,
)
    requires
        read_log(old, log, bits),
        new == old.insert(at, value, view),
        at > 0, old.is_max_timestamp((at-1) as nat),
    ensures
        read_log(new, log, bits),
        changes(new, bits, at).len() == changes(old, bits, (at-1) as nat).len()
            + if bits(old.value((at-1) as nat)) == bits(value) { 0nat } else { 1nat },
{
    assert forall|entry: (nat, u64, nat)| #[trigger] log.1.value().contains(entry)
        implies new.contains_timestamp(entry.0) && bits(new.value(entry.0)) == entry.1
            && changes(new, bits, entry.0).len() == entry.2 by {
        assert(old.contains_timestamp(entry.0));
        earlier(old, bits, at, value, view, entry.0);
        assert(entry.0 != at);
        assert(new.get(entry.0) == old.get(entry.0));
    }
    let previous = (at-1) as nat;
    earlier(old, bits, at, value, view, previous);
    reveal(changes);
    let prior = changes(new, bits, previous);
    let next = changes(new, bits, at);
    assert(new.value(previous) == old.value(previous));
    if bits(old.value(previous)) == bits(value) {
        assert(next =~= prior);
    } else {
        assert(!prior.contains(at));
        assert(next =~= prior.insert(at));
    }
}

pub proof fn newer_failure<T>(
    pt: AtomicPointsTo<T>,
    before: ThreadView,
    tracked log: &ReadLog,
    tracked read: &Seen<T>,
    bits: spec_fn(T) -> u64,
    value: T,
    at: nat, first: nat, last: nat,
)
    requires
        contiguous(pt.hist(), first, last),
        read_log(pt.hist(), *log, bits),
        read.applies(pt.loc(), log.0.id(), before),
        pt.get_timestamp(before).is_none() || pt.get_timestamp(before).unwrap() <= at,
        pt.hist().contains_timestamp(at),
        pt.hist().value(at) == value,
        read.value() != bits(value),
    ensures read.time() < at, read.count() < changes(pt.hist(), bits, at).len(),
{
    AtomicPointsTo::get_timestamp_loc(&read.point, pt, before);
    log.0.contains(read.time(), read.value(), read.count(), &log.1, &read.witness);
    assert(pt.hist().contains_timestamp(read.time()));
    assert(bits(pt.hist().value(read.time())) == read.value());
    advance(pt.hist(), bits, first, last, read.time(), at);
}

} // verus!
