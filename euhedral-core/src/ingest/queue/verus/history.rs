// verus: proven
//! Snapshots of one signal agree at every shared timestamp.
use super::super::signal::{History, Ledger, Record, extends};
use euhedral_data_structures::sync::ordered_messages;
use euhedral_weak_memory::{
    atomic_weak::group_view_history,
    thread_view::{ThreadView, group_thread_view_axioms},
};
use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::exclusive::ExclusiveRA;

verus! {
broadcast use {group_thread_view_axioms, group_view_history};

/// The cancellation flag is modified only by exchanges. Its history has no
/// gaps, and each exchange forwards everything acquired by its predecessor.
pub open spec fn chained(h: History) -> bool {
    &&& ordered_messages(h)
    &&& forall|i: nat, j: nat| #![trigger h.get(i), h.get(j)]
        i < j && h.get(i).is_some() && h.get(j).is_some() ==> h.get(i + 1).is_some()
}

pub proof fn append(h: History, i: nat, value: bool, msg: ThreadView)
    requires chained(h), h.get(i).is_some(), !h.contains_timestamp(i+1),
        msg.contains(h.thread_view(i)),
    ensures chained(h.insert(i+1, value, msg)),
{
    let next = h.insert(i+1, value, msg);
    assert forall|j: nat| #[trigger] h.get(j).is_some() implies j <= i by {
        if i < j { assert(h.get(i+1).is_some()); }
    }
    assert forall|j: nat, k: nat| #![trigger next.get(j), next.get(k)]
        j <= k && next.get(j).is_some() && next.get(k).is_some()
        implies next.thread_view(k).contains(next.thread_view(j)) by {
        if j != i+1 { assert(h.get(j).is_some()); }
        if k != i+1 { assert(h.get(k).is_some()); }
        if j < k && k == i+1 { assert(h.thread_view(i).contains(h.thread_view(j))); }
    }
    assert forall|j: nat, k: nat| #![trigger next.get(j), next.get(k)]
        j < k && next.get(j).is_some() && next.get(k).is_some()
        implies next.get(j+1).is_some() by {
        if k != i+1 { assert(h.get(k).is_some()); }
        assert(h.get(j).is_some());
        if j < i { assert(h.get(j+1).is_some()); }
    }
}


pub open spec fn authority(h: History) -> Ledger {
    Ledger { current: Some(ExclusiveRA::Exclusive(h)), saved: Set::empty() }
}

pub open spec fn snapshot(h: History) -> Ledger {
    Ledger { current: None, saved: set![h] }
}

pub proof fn advance(tracked log: &mut Record, old_history: History, next: History)
    requires old(log).value() == authority(old_history), extends(next, old_history),
    ensures final(log).loc() == old(log).loc(), final(log).value() == authority(next),
{
    let a = authority(old_history);
    let b = authority(next);
    assert forall|c: Option<Ledger>| #[trigger] Option::<Ledger>::op(Some(a), c).valid()
        implies Option::<Ledger>::op(Some(b), c).valid() by {
        if c.is_some() {
            assert(c.unwrap().current.is_none());
            assert forall|s: History| #[trigger] c.unwrap().saved.contains(s) implies extends(next, s) by {
                assert(Ledger::op(a, c.unwrap()).saved.contains(s));
                assert(extends(old_history, s));
            }
        }
    }
    *log = log.extract().update(b);
}

pub proof fn save(tracked log: &mut Record, h: History) -> (tracked saved: Record)
    requires old(log).value() == authority(h),
    ensures final(log).loc() == old(log).loc(), final(log).value() == authority(h),
        saved.loc() == old(log).loc(), saved.value() == snapshot(h),
{
    let a = authority(h);
    let b = Ledger::op(a, snapshot(h));
    assert forall|c: Option<Ledger>| #[trigger] Option::<Ledger>::op(Some(a), c).valid()
        implies Option::<Ledger>::op(Some(b), c).valid() by {
        if c.is_some() {
            assert(c.unwrap().current.is_none());
            assert forall|s: History| #[trigger] Ledger::op(b, c.unwrap()).saved.contains(s) implies extends(h, s) by {
                if s != h { assert(Ledger::op(a, c.unwrap()).saved.contains(s)); }
            }
        }
    }
    let tracked combined = log.extract().update(b);
    let tracked (live, saved) = combined.split(a, snapshot(h));
    *log = live;
    saved
}

}
