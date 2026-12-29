// verus: proven
//! Charge ordered observations of different words to distinct physical changes.

use super::readers::Reading;
use super::selectors::History;
use crate::pool::banked_lifo::trusted::lemma_len_subset;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) type Interval = (Reading, Reading);
pub(in crate::pool::banked_lifo) type Windows = Seq<Interval>;

pub(in crate::pool::banked_lifo) open spec fn upper(log: Windows) -> nat {
    if log.len() > 0 { log.last().1.0 } else { 0 }
}

#[verifier::opaque]
pub(in crate::pool::banked_lifo) open spec fn ordered(log: Windows) -> bool {
    forall|i: int| 0 <= i < log.len() ==> {
        let (left, right) = #[trigger] log[i];
        &&& left.0 < right.0 && left.1 != right.1
        &&& i > 0 ==> log[i-1].1.0 <= left.0
    }
}

pub(in crate::pool::banked_lifo) proof fn fresh()
    ensures ordered(Seq::empty()),
{
    reveal(ordered);
}

pub(in crate::pool::banked_lifo) proof fn append(log: Windows, left: Reading, right: Reading)
    requires ordered(log), upper(log) <= left.0 < right.0, left.1 != right.1,
    ensures ordered(log.push((left, right))), upper(log.push((left, right))) == right.0,
{
    reveal(ordered);
    let next = log.push((left, right));
    assert forall|i: int| 0 <= i < next.len() implies {
        let (a, b) = #[trigger] next[i];
        &&& a.0 < b.0 && a.1 != b.1
        &&& i > 0 ==> next[i-1].1.0 <= a.0
    } by {
        if i < log.len() { assert(next[i] == log[i]); }
        if i > 0 { assert(next[i-1] == log[i-1]); }
    }
}

/// Only adjacent occupied timestamps count. A reference counter may
/// have historical gaps after zero. Its CAS always expects a positive value.
pub(in crate::pool::banked_lifo) open spec fn adjacent(
    h: History, start: nat, end: nat, positive: bool,
) -> bool {
    forall|at: nat| start <= at < end && (#[trigger] h.contains_timestamp(at))
        && (!positive || h.value(at) > 0) ==> h.contains_timestamp(at+1)
}

pub(in crate::pool::banked_lifo) open spec fn changes(
    h: History, start: nat, end: nat, positive: bool,
) -> Set<nat> {
    Set::<nat>::range(start + 1, end + 1).filter(|at: nat| {
        let previous = (at - 1) as nat;
        &&& h.contains_timestamp(previous) && h.contains_timestamp(at)
        &&& !positive || h.value(previous) > 0
        &&& h.value(previous) != h.value(at)
    })
}

proof fn gap(h: History, left: nat, right: nat, positive: bool) -> (at: nat)
    requires
        left < right, h.contains_timestamp(left), h.value(left) != h.value(right),
        positive ==> h.value(left) > 0, adjacent(h, left, right, positive),
    ensures changes(h, left, right, positive).contains(at),
    decreases right - left,
{
    assert(h.contains_timestamp(left+1));
    if h.value(left+1) != h.value(left) {
        left + 1
    } else {
        gap(h, left+1, right, positive)
    }
}

pub(in crate::pool::banked_lifo) open spec fn present(
    h: History, start: nat, end: nat, sample: Reading,
) -> bool {
    start <= sample.0 <= end && h.contains_timestamp(sample.0) && h.value(sample.0) == sample.1
}

pub(in crate::pool::banked_lifo) open spec fn mismatch(
    h: History, start: nat, end: nat, log: Windows, i: nat,
) -> bool {
    i < log.len() && (!present(h, start, end, log[i as int].0) || !present(h, start, end, log[i as int].1))
}

proof fn count(h: History, start: nat, end: nat, log: Windows, n: nat, stop: nat, positive: bool)
    requires
        ordered(log), adjacent(h, start, end, positive),
        positive ==> forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0.1 > 0,
        n <= log.len(), start <= stop <= end,
        n > 0 ==> log[n-1].1.0 <= stop,
        forall|i: nat| i < n ==> !(#[trigger] mismatch(h, start, end, log, i)),
    ensures n <= changes(h, start, stop, positive).len(),
    decreases n,
{
    if n > 0 {
        reveal(ordered);
        let (left, right) = log[n-1];
        assert(!mismatch(h, start, end, log, (n-1) as nat));
        if n > 1 { assert(log[n-2].1.0 <= left.0); }
        count(h, start, end, log, (n-1) as nat, left.0, positive);
        let at = gap(h, left.0, right.0, positive);
        let earlier = changes(h, start, left.0, positive);
        let all = changes(h, start, stop, positive);
        assert(!earlier.contains(at));
        assert(earlier.insert(at).subset_of(all));
        lemma_len_subset(earlier.insert(at), all);
    }
}

pub(in crate::pool::banked_lifo) proof fn account(
    h: History, start: nat, end: nat, log: Windows, positive: bool,
) -> (outside: Option<nat>)
    requires
        ordered(log), start <= end, adjacent(h, start, end, positive),
        positive ==> forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).0.1 > 0,
    ensures
        outside.is_some() == (exists|i: nat| #[trigger] mismatch(h, start, end, log, i)),
        outside.is_some() ==> mismatch(h, start, end, log, outside.unwrap()),
        log.len() <= changes(h, start, end, positive).len() || outside.is_some(),
{
    if exists|i: nat| #[trigger] mismatch(h, start, end, log, i) {
        Some(choose|i: nat| #[trigger] mismatch(h, start, end, log, i))
    } else {
        if log.len() > 0 { assert(!mismatch(h, start, end, log, (log.len()-1) as nat)); }
        count(h, start, end, log, log.len(), end, positive);
        None
    }
}

} // verus!
