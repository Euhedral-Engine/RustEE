// verus: proven
//! The current value of an atomic that is changed only by read-modify-write.

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::reads::ReadHistory;

verus! {

broadcast use group_view_history;

pub type ReadLog = (ReadHistory::Instance, ReadHistory::entries);
pub type Read = ReadHistory::reads;

pub tracked struct Seen<T> {
    tracked witness: Read,
    ghost point: AtomicPointsTo<T>,
}

impl<T> Seen<T> {
    pub closed spec fn time(self) -> nat {
        self.witness.element().0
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


    pub proof fn binds_word(tracked &self, loc: CellId, history: InstanceId, view: ThreadView)
        requires self.applies(loc, history, view),
        ensures self.belongs(loc, history),
    {}

}

pub open spec fn read_log<T>(h: AtomicHistory<T>, log: ReadLog, bits: spec_fn(T) -> u64) -> bool {
    &&& log.0.id() == log.1.instance_id()
    &&& forall|entry: (nat, u64)| #[trigger] log.1.value().contains(entry)
        ==> h.contains_timestamp(entry.0) && bits(h.value(entry.0)) == entry.1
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
        out.time() == at,
        out.value() == value,
        forall|view: ThreadView| #[trigger] out.applies(pt.loc(), old(log).0.id(), view)
            <==> observation(pt, view, at),
{
    let tracked r = log.0.record(at, value, &mut log.1);
    assert forall|entry: (nat, u64)| #[trigger] log.1.value().contains(entry)
        implies pt.hist().contains_timestamp(entry.0)
            && bits(pt.hist().value(entry.0)) == entry.1 by {
        if entry != (at, value) {
            assert(old(log).1.value().contains(entry));
        }
    }
    Seen { witness: r, point: pt }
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
        !old.contains_timestamp(at),
    ensures read_log(new, log, bits),
{
    assert forall|entry: (nat, u64)| #[trigger] log.1.value().contains(entry)
        implies new.contains_timestamp(entry.0) && bits(new.value(entry.0)) == entry.1 by {
        assert(old.contains_timestamp(entry.0));
        assert(entry.0 != at);
        assert(new.get(entry.0) == old.get(entry.0));
    }
}

pub proof fn newer_failure<T>(
    pt: AtomicPointsTo<T>,
    before: ThreadView,
    tracked log: &ReadLog,
    tracked read: &Seen<T>,
    bits: spec_fn(T) -> u64,
    value: T,
    at: nat,
)
    requires
        read_log(pt.hist(), *log, bits),
        read.applies(pt.loc(), log.0.id(), before),
        pt.get_timestamp(before).is_none() || pt.get_timestamp(before).unwrap() <= at,
        pt.hist().contains_timestamp(at),
        pt.hist().value(at) == value,
        read.value() != bits(value),
    ensures read.time() < at,
{
    AtomicPointsTo::get_timestamp_loc(&read.point, pt, before);
    log.0.contains(read.time(), read.value(), &log.1, &read.witness);
    assert(pt.hist().contains_timestamp(read.time()));
    assert(bits(pt.hist().value(read.time())) == read.value());
}

pub open spec fn contiguous<T>(h: AtomicHistory<T>, first: nat, last: nat) -> bool {
    &&& first <= last
    &&& forall|t: nat| #[trigger] h.contains_timestamp(t) <==> first <= t <= last
}

pub closed spec fn last_of<T>(pt: AtomicPointsTo<T>, first: nat) -> nat {
    choose|last: nat| contiguous(pt.hist(), first, last)
}

pub proof fn last_is_unique<T>(pt: AtomicPointsTo<T>, first: nat, last: nat)
    requires contiguous(pt.hist(), first, last),
    ensures last_of(pt, first) == last,
{
    reveal(last_of);
    let other = last_of(pt, first);
    assert(contiguous(pt.hist(), first, other));
    assert(pt.hist().contains_timestamp(other));
    assert(pt.hist().contains_timestamp(last));
}

pub proof fn advance<T>(
    old: AtomicPointsTo<T>,
    new: AtomicPointsTo<T>,
    first: nat,
    last: nat,
    before: T,
    after: T,
    up: UpdateData,
)
    requires
        contiguous(old.hist(), first, last),
        old.hist().contains_timestamp(up.load_timestamp),
        old.hist().value(up.load_timestamp) == before,
        store_insert_history(old, new, after, up.load_timestamp + 1, up.store_message_view),
    ensures
        up.load_timestamp == last,
        old.hist().value(last) == before,
        new.loc() == old.loc(),
        contiguous(new.hist(), first, last + 1),
        new.hist().value(last + 1) == after,
{
    assert(first <= up.load_timestamp <= last);
    if up.load_timestamp < last {
        assert(old.hist().contains_timestamp(up.load_timestamp + 1));
    }
    assert(up.load_timestamp == last);
    assert forall|t: nat| #[trigger] new.hist().contains_timestamp(t)
        <==> first <= t <= last + 1 by {
        if t != last + 1 {
            assert(new.hist().contains_timestamp(t) == old.hist().contains_timestamp(t));
        }
    }
}

} // verus!
