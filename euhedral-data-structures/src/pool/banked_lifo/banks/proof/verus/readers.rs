// verus: proven
//! Reader entries retained across guarded refreshes and the enclosing pop.

use crate::pool::banked_lifo::cohort_admission::proof::verus::system::{
    bound_positions, count_invocations, outstanding,
};
use crate::pool::banked_lifo::fast::FastHead;
use crate::pool::banked_lifo::gate::traffic::{Entry, balance, entered, physical, rises};
use crate::pool::banked_lifo::trusted::gate_model::HeadLoss;
use crate::pool::banked_lifo::trusted::tags::{LatestSample, MarkObservation};
use crate::pool::banked_lifo::word::CLOSED;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) type Reading = (nat, u64);
pub(in crate::pool::banked_lifo) type Miss = (Reading, HeadLoss);
pub(in crate::pool::banked_lifo) type Loss = (Entry, Reading, Reading, Option<HeadLoss>);
pub(in crate::pool::banked_lifo) type Prefix = Seq<Loss>;
pub(in crate::pool::banked_lifo) type Readers = (Prefix, Option<Entry>);

pub(in crate::pool::banked_lifo) open spec fn minimum(prefix: Prefix) -> nat {
    if prefix.len() == 0 { 0 } else { prefix.last().2.0 }
}

pub(in crate::pool::banked_lifo) open spec fn observed(loc: CellId, view: ThreadView, floor: nat) -> bool {
    floor == 0 || exists|point: AtomicPointsTo<u64>| point.loc() == loc
        && (#[trigger] point.get_timestamp(view)).is_some() && floor <= point.get_timestamp(view).unwrap()
}

pub(in crate::pool::banked_lifo) proof fn carry(loc: CellId, first: ThreadView, next: ThreadView, floor: nat)
    requires observed(loc, first, floor), next.contains(first),
    ensures observed(loc, next, floor),
{
    if floor > 0 {
        let p = choose|point: AtomicPointsTo<u64>| point.loc() == loc
            && (#[trigger] point.get_timestamp(first)).is_some() && floor <= point.get_timestamp(first).unwrap();
        p.get_timestamp_monotonic(next, first);
    }
}

pub(in crate::pool::banked_lifo) proof fn later(
    loc: CellId, view: ThreadView, floor: nat, point: AtomicPointsTo<u64>, at: nat,
)
    requires
        observed(loc, view, floor), point.loc() == loc,
        point.get_timestamp(view).is_some() ==> point.get_timestamp(view).unwrap() <= at,
    ensures floor <= at,
{
    if floor > 0 {
        let p = choose|p: AtomicPointsTo<u64>| p.loc() == loc
            && (#[trigger] p.get_timestamp(view)).is_some() && floor <= p.get_timestamp(view).unwrap();
        p.get_timestamp_loc(point, view);
    }
}

impl FastHead {
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn took_reader(self, entry: Entry) -> bool {
        entered(entry, self.banks[0].loc()) || entered(entry, self.banks[1].loc())
    }

    pub(in crate::pool::banked_lifo) proof fn empty_prefix(self)
        ensures self.reader_prefix(Seq::empty()),
    {
        reveal(FastHead::reader_prefix);
    }

    pub(in crate::pool::banked_lifo) proof fn order_readers(self, row: Readers)
        requires self.readers(row),
        ensures ordered(row),
    {
        reveal(FastHead::reader_prefix);
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn reader_prefix(self, prefix: Prefix) -> bool {
        forall|i: int| 0 <= i < prefix.len() ==> {
            let (entry, first, last, loss) = #[trigger] prefix[i];
            &&& self.took_reader(entry)
            &&& loss.is_some() ==> loss.unwrap().observed(self.tagged.loc(), first, last)
            &&& first.0 < last.0 && first.1 != last.1
            &&& i > 0 ==> prefix[i-1].2.0 <= first.0
            &&& i <= first.0
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn readers(self, row: Readers) -> bool {
        self.reader_prefix(row.0) && (row.1.is_some() ==> self.took_reader(row.1.unwrap()))
    }

    pub(in crate::pool::banked_lifo) proof fn reader_changed(
        self, row: Readers, first: MarkObservation, last: Reading, view: ThreadView, loss: Option<HeadLoss>,
    ) -> (next: Prefix)
        requires
            self.readers(row), row.1.is_some(), minimum(row.0) <= first.element().0 < last.0,
            first.instance_id() == self.tagged.history_id(), first.element().1.word != last.1,
            observed(self.tagged.loc(), view, last.0),
            loss.is_some() ==> loss.unwrap().observed(self.tagged.loc(), (first.element().0, first.element().1.word), last),
            loss.is_some() ==> loss.unwrap().exited == view,
        ensures
            next == row.0.push((row.1.unwrap(), (first.element().0, first.element().1.word), last, loss)),
            self.reader_prefix(next), minimum(next) == last.0,
            observed(self.tagged.loc(), view, minimum(next)),
    {
        reveal(FastHead::reader_prefix);
        let old = row.0;
        let low = (first.element().0, first.element().1.word);
        let next = old.push((row.1.unwrap(), low, last, loss));
        if old.len() > 0 {
            assert(old.last().1.0 < old.last().2.0);
            assert(old.len()-1 <= old.last().1.0);
        }
        assert forall|i: int| 0 <= i < next.len() implies {
            let (entry, first, last, loss) = #[trigger] next[i];
            &&& self.took_reader(entry)
            &&& loss.is_some() ==> loss.unwrap().observed(self.tagged.loc(), first, last)
            &&& first.0 < last.0 && first.1 != last.1
            &&& i > 0 ==> next[i-1].2.0 <= first.0
            &&& i <= first.0
        } by {
            if i < old.len() { assert(next[i] == old[i]); }
            if i > 0 { assert(next[i-1] == old[i-1]); }
        }
        next
    }

    pub(in crate::pool::banked_lifo) proof fn selection_floor(
        self, word: u64, stamp: MarkObservation, view: ThreadView, floor: nat,
    )
        requires self.tagged.selected(word, stamp, view), floor <= stamp.element().0,
        ensures observed(self.tagged.loc(), view, floor),
    {
        self.tagged.selected_stamp(word, stamp, view);
        let p = choose|point: AtomicPointsTo<u64>| point.loc() == self.tagged.loc()
            && (#[trigger] point.get_timestamp(view)).is_some()
            && stamp.element().0 <= point.get_timestamp(view).unwrap();
        assert(floor <= p.get_timestamp(view).unwrap());
    }

    pub(in crate::pool::banked_lifo) proof fn refresh_floor(
        self, floor: nat, invoked: ThreadView, returned: ThreadView, sample: LatestSample,
    )
        requires
            observed(self.tagged.loc(), invoked, floor),
            sample.witnessed(self.tagged.loc(), self.tagged.history_id(), sample.stamp.element().1.word, invoked, returned),
        ensures floor <= sample.stamp.element().0,
    {
        later(self.tagged.loc(), invoked, floor, sample.before, sample.update.load_timestamp);
    }
}

/// Each row includes the last live reader, including one stalled before validation.
/// The selector timestamps on either side of a retry must straddle a real change.
pub(in crate::pool::banked_lifo) open spec fn changed(row: Readers, cut: nat) -> bool {
    exists|i: int| 0 <= i < row.0.len() && {
        let (_, first, last, _) = #[trigger] row.0[i];
        cut <= first.0 < last.0 && first.1 != last.1
    }
}

pub(in crate::pool::banked_lifo) open spec fn entry_at(row: Readers, ordinal: nat) -> Option<Entry> {
    if ordinal == 0 {
        row.1
    } else if ordinal <= row.0.len() {
        Some(row.0[ordinal-1].0)
    } else {
        None
    }
}

/// A row can only pay for the exact increment recorded on this bank.
pub(in crate::pool::banked_lifo) open spec fn recorded(
    rows: Seq<Readers>, loc: CellId, h: AtomicHistory<u64>, at: nat, slot: (nat, nat),
) -> bool {
    let (call, ordinal) = slot;
    let entry = entry_at(rows[call as int], ordinal);
    let (before, after, step, _, _) = entry.unwrap();
    &&& call < rows.len() && entry.is_some() && entered(entry.unwrap(), loc)
    &&& at == step.load_timestamp + 1
    &&& before.hist().get(step.load_timestamp) == h.get(step.load_timestamp)
    &&& after.hist().get(at) == h.get(at)
}

pub(in crate::pool::banked_lifo) open spec fn missing(
    rows: Seq<Readers>, loc: CellId, h: AtomicHistory<u64>, opened: nat, end: nat,
) -> bool {
    exists|at: nat| #[trigger] rises(h, opened, end).contains(at)
        && forall|slot: (nat, nat)| !(#[trigger] recorded(rows, loc, h, at, slot))
}

pub(in crate::pool::banked_lifo) open spec fn ordered(row: Readers) -> bool {
    forall|i: int| 0 <= i < row.0.len() ==> {
        let (_, first, last, _) = #[trigger] row.0[i];
        &&& i <= first.0 < last.0 && first.1 != last.1
        &&& i > 0 ==> row.0[i-1].2.0 <= first.0
    }
}

pub(in crate::pool::banked_lifo) proof fn entries(row: Readers, cut: nat)
    requires ordered(row),
    ensures row.0.len() <= cut || changed(row, cut),
{
    if row.0.len() > cut {
        assert(row.0[cut as int].1.0 >= cut);
    }
}

proof fn bound_entries(
    rows: Seq<Readers>, loc: CellId, h: AtomicHistory<u64>, opened: nat,
    end: nat, cut: nat, calls: nat,
)
    requires
        rows.len() <= calls,
        forall|i: int| 0 <= i < rows.len() ==> ordered(#[trigger] rows[i]) && !changed(rows[i], cut),
        !missing(rows, loc, h, opened, end),
    ensures rises(h, opened, end).len() <= calls * (cut + 1),
{
    let visits = rises(h, opened, end);
    let author = Map::new(visits, |at: nat| choose|slot: (nat, nat)| recorded(rows, loc, h, at, slot));
    assert forall|at: nat| #[trigger] visits.contains(at) implies
        recorded(rows, loc, h, at, author[at]) by {
        assert(exists|slot: (nat, nat)| recorded(rows, loc, h, at, slot));
    }
    assert forall|at: nat| #[trigger] visits.contains(at) implies
        author[at].0 < calls && author[at].1 < cut + 1 by {
        let i = author[at].0 as int;
        entries(rows[i], cut);
    }
    assert(author.is_injective()) by {
        assert forall|a: nat, b: nat| #[trigger] author.dom().contains(a) && #[trigger] author.dom().contains(b)
            && author[a] == author[b] implies a == b by {
            assert(recorded(rows, loc, h, a, author[a]));
            assert(recorded(rows, loc, h, b, author[b]));
        }
    }
    bound_positions(visits, author, calls, cut + 1);
}

/// A closed word, a validation mismatch after the proposed cutoff or
/// an unreported physical increment gives a specific counterexample.
pub(in crate::pool::banked_lifo) proof fn turnover(
    rows: Seq<Readers>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat,
    loc: CellId, h: AtomicHistory<u64>, first: nat, last: nat, opened: nat, end: nat, cut: nat,
)
    requires
        outstanding(owners, returned, width), rows.len() == owners.len(),
        forall|i: int| 0 <= i < rows.len() ==> ordered(#[trigger] rows[i]),
        physical(h, first, last), first <= opened <= end <= last, h.value(opened) == 0,
    ensures {
        ||| end + h.value(end) <= opened + 2 * ((width + returned.len()) * (cut + 1))
        ||| exists|at: nat| opened <= at <= end && #[trigger] h.value(at) >= CLOSED
        ||| exists|i: int| 0 <= i < rows.len() && changed(#[trigger] rows[i], cut)
        ||| missing(rows, loc, h, opened, end)
    },
{
    if (forall|at: nat| opened <= at <= end ==> #[trigger] h.value(at) < CLOSED)
        && (forall|i: int| 0 <= i < rows.len() ==> !changed(#[trigger] rows[i], cut))
        && !missing(rows, loc, h, opened, end)
    {
        count_invocations(owners, returned, width);
        bound_entries(rows, loc, h, opened, end, cut, width + returned.len());
        balance(h, first, last, opened, end);
    }
}

} // verus!
