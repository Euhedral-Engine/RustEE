// verus: proven
//! Failed count comparisons in one pop, including retries across bank changes.

use super::readers::{Readers, changed, missing, ordered, turnover};
use crate::pool::banked_lifo::cohort_admission::proof::verus::system::outstanding;
use crate::pool::banked_lifo::fast::FastHead;
use crate::pool::banked_lifo::gate::traffic::{physical, retiring};
use crate::pool::banked_lifo::tagged::tag;
use crate::pool::banked_lifo::trusted::gate_model::{
    GateRefusal, SwitchAttempt, all_settled, within_call,
};
use crate::pool::banked_lifo::trusted::refs_history::CountObservation;
use crate::pool::banked_lifo::trusted::tags::{LatestSample, MarkObservation, covers_updates};
use crate::pool::banked_lifo::word::{CLOSED, FROZEN};
use crate::pool::trusted::history::last_of;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::pool::banked_lifo) type Anchor = Option<(LatestSample, ThreadView)>;
pub(in crate::pool::banked_lifo) type Probe = (
    CountObservation, CountObservation, GateRefusal, MarkObservation, Anchor, ThreadView,
);
pub(in crate::pool::banked_lifo) type Failures = Seq<Seq<Probe>>;

pub(in crate::pool::banked_lifo) open spec fn empty() -> Failures {
    seq![Seq::empty(), Seq::empty()]
}

pub(in crate::pool::banked_lifo) open spec fn through(log: Seq<Probe>, view: ThreadView) -> bool {
    log.len() > 0 ==> view.contains(log.last().1.view)
}

pub(in crate::pool::banked_lifo) open spec fn seen(logs: Failures, view: ThreadView) -> bool {
    through(logs[0], view) && through(logs[1], view)
}

pub(in crate::pool::banked_lifo) open spec fn retained_prefix(first: Failures, next: Failures) -> bool {
    first[0].is_prefix_of(next[0]) && first[1].is_prefix_of(next[1])
}

pub(in crate::pool::banked_lifo) open spec fn follows(log: Seq<Probe>, read: CountObservation) -> bool {
    log.len() > 0 ==> log.last().1.at() <= read.at()
}

impl FastHead {
    pub(in crate::pool::banked_lifo) open spec fn sampled(
        self, stamp: MarkObservation, acquired: Anchor, view: ThreadView,
    ) -> bool {
        acquired.is_some() ==> {
            let (sample, before) = acquired.unwrap();
            &&& sample.stamp == stamp
            &&& sample.witnessed(self.tagged.loc(), self.tagged.history_id(), stamp.element().1.word, before, view)
            &&& covers_updates(sample.before.hist(), view)
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn retires(self, bank: int, event: Probe) -> bool {
        let h = event.1.point.hist();
        let end = event.1.at();
        forall|at: nat| self.banks[bank].first() <= at <= end && #[trigger] h.value(at) >= CLOSED ==> {
            ||| h.value(end) >= CLOSED && end + h.value(end) == at + h.value(at)
            ||| exists|i: nat| at < i <= end && #[trigger] h.value(i) == 0 && h.value((i-1) as nat) == CLOSED
        }
    }

    pub(in crate::pool::banked_lifo) proof fn count_departures(self, bank: int, event: Probe)
        requires
            0 <= bank < 2,
            event.1.point.hist().contains_timestamp(event.1.at()),
            physical(event.1.point.hist(), self.banks[bank].first(), last_of(event.1.point, self.banks[bank].first())),
        ensures self.retires(bank, event),
    {
        reveal(FastHead::retires);
        let h = event.1.point.hist();
        let end = event.1.at();
        let first = self.banks[bank].first();
        assert forall|at: nat| first <= at <= end && #[trigger] h.value(at) >= CLOSED implies {
            ||| h.value(end) >= CLOSED && end + h.value(end) == at + h.value(at)
            ||| exists|i: nat| at < i <= end && #[trigger] h.value(i) == 0 && h.value((i-1) as nat) == CLOSED
        } by {
            retiring(h, first, last_of(event.1.point, first), at, end);
        }
    }

    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn probe(self, bank: int, event: Probe) -> bool {
        let (prior, later, loss, stamp, anchor, view) = event;
        let gate = self.banks[bank];
        let point = later.point;
        let word = stamp.element().1.word;
        &&& self.tagged.selected(word, stamp, view)
        &&& self.sampled(stamp, anchor, view)
        &&& tag(word) < FROZEN && bank == (tag(word) & 1)
        &&& prior.witnessed(gate.count_id(), gate.loc())
        &&& later.witnessed(gate.count_id(), gate.loc())
        &&& physical(point.hist(), gate.first(), last_of(point, gate.first()))
        &&& point.hist().value(gate.first()) == gate.origin().hist().value(gate.first())
        &&& point.hist().get(prior.at()) == Some((prior.count(), prior.message()))
        &&& prior.point.get_timestamp(view).is_some() ==> prior.point.get_timestamp(view).unwrap() <= prior.at()
        &&& loss.during(gate.loc(), prior.view, later.view)
        &&& later.at() == loss.event.load_timestamp && point == loss.before
        &&& prior.count() != later.count() && later.count() == loss.word
        &&& prior.at() < later.at()
        &&& self.retires(bank, event)
    }

    pub(in crate::pool::banked_lifo) open spec fn ordered_counts(self, bank: int, log: Seq<Probe>) -> bool {
        forall|i: int| 0 <= i < log.len() ==> {
            let event = #[trigger] log[i];
            &&& self.probe(bank, event)
            &&& self.banks[bank].first() + i <= event.0.at() < event.1.at()
            &&& i > 0 ==> log[i-1].1.at() <= event.0.at()
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn failures(self, logs: Failures) -> bool {
        logs.len() == 2 && self.ordered_counts(0, logs[0]) && self.ordered_counts(1, logs[1])
    }

    pub(in crate::pool::banked_lifo) proof fn resume_counts(
        self, bank: int, logs: Failures, view: ThreadView, read: CountObservation,
    )
        requires
            0 <= bank < 2, self.failures(logs), seen(logs, view),
            read.witnessed(self.banks[bank].count_id(), self.banks[bank].loc()),
            read.point.get_timestamp(view).is_some() ==> read.point.get_timestamp(view).unwrap() <= read.at(),
        ensures follows(logs[bank], read),
    {
        reveal(FastHead::probe);
        assert(bank == 0 || bank == 1);
        let row = logs[bank];
        if row.len() > 0 {
            let prior = row.last().1;
            assert(self.probe(bank, row.last()));
            prior.point.get_timestamp_monotonic(view, prior.view);
            prior.point.get_timestamp_loc(read.point, view);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn count_failed(
        self, bank: int, logs: Failures, event: Probe, initial: Failures,
    ) -> (next: Failures)
        requires
            0 <= bank < 2, self.failures(logs), seen(logs, event.0.view), retained_prefix(initial, logs),
            self.probe(bank, event), follows(logs[bank], event.0),
            event.1.view.contains(event.0.view),
        ensures
            self.failures(next), seen(next, event.1.view), follows(next[bank], event.1), retained_prefix(initial, next),
            next == logs.update(bank, logs[bank].push(event)),
    {
        reveal(FastHead::probe);
        let log = logs[bank];
        let row = log.push(event);
        assert(bank == 0 || bank == 1);
        assert(self.ordered_counts(bank, log));
        if log.len() > 0 {
            assert(self.banks[bank].first() + log.len() - 1 <= log.last().0.at() < log.last().1.at());
        } else {
            assert(event.1.point.hist().contains_timestamp(event.0.at()));
        }
        assert forall|i: int| 0 <= i < row.len() implies {
            let probe = #[trigger] row[i];
            &&& self.probe(bank, probe)
            &&& self.banks[bank].first() + i <= probe.0.at() < probe.1.at()
            &&& i > 0 ==> row[i-1].1.at() <= probe.0.at()
        } by {
            if i < log.len() { assert(row[i] == log[i]); }
            if i > 0 { assert(row[i-1] == log[i-1]); }
        }
        ThreadView::contains_refl(event.1.view);
        let other = logs[1-bank];
        if other.len() > 0 {
            ThreadView::contains_trans(event.1.view, event.0.view, other.last().1.view);
        }
        assert(initial[bank].is_prefix_of(row));
        logs.update(bank, row)
    }
}

pub(in crate::pool) ghost struct ReaderHistory {
    pub(in crate::pool::banked_lifo) entries: Readers,
    pub(in crate::pool::banked_lifo) losses: Failures,
    pub(in crate::pool::banked_lifo) attempts: Seq<SwitchAttempt>,
}

impl FastHead {
    pub(in crate::pool::banked_lifo) open spec fn switches(
        self, attempts: Seq<SwitchAttempt>, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        &&& all_settled(attempts, self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc())
        &&& within_call(attempts, invoked, returned)
    }

    pub(in crate::pool::banked_lifo) open spec fn counted(self, history: ReaderHistory) -> bool {
        self.readers(history.entries) && self.failures(history.losses)
    }

    pub(in crate::pool::banked_lifo) open spec fn retained(
        self, history: ReaderHistory, invoked: ThreadView, returned: ThreadView, resolved: bool,
    ) -> bool {
        &&& self.counted(history) && history.entries.1.is_some() == resolved
        &&& self.switches(history.attempts, invoked, returned)
    }

    pub(in crate::pool::banked_lifo) proof fn append_switches(
        self, prior: Seq<SwitchAttempt>, more: Seq<SwitchAttempt>,
        invoked: ThreadView, entered: ThreadView, returned: ThreadView,
    )
        requires
            self.switches(prior, invoked, entered), self.switches(more, entered, returned),
            entered.contains(invoked), returned.contains(entered),
        ensures self.switches(prior + more, invoked, returned),
    {
        let all = prior + more;
        assert forall|i: int| 0 <= i < all.len() implies {
            let item = #[trigger] all[i];
            &&& item.settled(self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc())
            &&& item.invoked.contains(invoked)
            &&& returned.contains(item.returned)
        } by {
            if i < prior.len() {
                assert(all[i] == prior[i]);
                ThreadView::contains_trans(returned, entered, all[i].returned);
            } else {
                assert(all[i] == more[i-prior.len()]);
                ThreadView::contains_trans(all[i].invoked, entered, invoked);
            }
        }
    }
}

pub(in crate::pool::banked_lifo) type Opening = Option<SwitchAttempt>;

impl FastHead {
    pub(in crate::pool::banked_lifo) open spec fn opened(self, bank: int, start: Opening) -> nat {
        if start.is_none() { self.banks[bank].first() }
        else { start.unwrap().switch.reopening.unwrap().event.load_timestamp + 1 }
    }

    /// Either the open bank at construction, or the physical reopening
    /// that won the selector comparison for this bank.
    pub(in crate::pool::banked_lifo) open spec fn source(
        self, bank: int, event: Probe, start: Opening,
    ) -> bool {
        if start.is_none() {
            bank == 0
        } else {
            let attempt = start.unwrap();
            let opened = attempt.switch.reopening.unwrap();
            let won = attempt.switch.won.unwrap();
            let gate = event.1.point.hist();
            &&& attempt.settled(self.tagged.loc(), self.tagged.history_id(), self.banks[0].loc(), self.banks[1].loc())
            &&& tag(attempt.from) == FROZEN && attempt.switch.won.is_some()
            &&& tag(won.published.element().1.word) == bank
            &&& gate.get(opened.event.load_timestamp + 1) == Some((0u64, opened.event.store_message_view))
            &&& gate.value(opened.event.load_timestamp) == CLOSED
            &&& gate.contains_timestamp(opened.event.load_timestamp)
        }
    }

    /// Only an acquired selector sample containing the actual installation
    /// carries the floor of a later opening into the gate read.
    pub(in crate::pool::banked_lifo) open spec fn activated(
        self, bank: int, event: Probe, start: Opening,
    ) -> bool {
        &&& self.source(bank, event, start)
        &&& start.is_some() ==> {
            let won = start.unwrap().switch.won.unwrap();
            let h = event.4.unwrap().0.before.hist();
            &&& event.4.is_some()
            &&& event.3.element().1.generation == won.published.element().1.generation
            &&& h.get(won.event.load_timestamp + 1) == Some((won.published.element().1.word, won.event.store_message_view))
        }
    }

    proof fn opening_floor(self, bank: int, event: Probe, start: Opening)
        requires self.wf(), 0 <= bank < 2, self.probe(bank, event), self.source(bank, event, start),
        ensures
            self.banks[bank].first() <= self.opened(bank, start),
            self.activated(bank, event, start) ==> self.opened(bank, start) <= event.0.at(),
            event.1.point.hist().value(self.opened(bank, start)) == 0,
            start.is_some() ==> start.unwrap().switch.reopening.is_some()
                && start.unwrap().switch.reopening.unwrap().during(
                    self.banks[bank].loc(), start.unwrap().invoked, start.unwrap().returned),
    {
        reveal(FastHead::probe);
        let h = event.1.point.hist();
        assert(h.contains_timestamp(event.0.at()));
        if start.is_none() {
            assert(self.banks[0].head_identity().2 == 0);
            self.banks[0].initial_open();
        } else {
            let switch = start.unwrap().switch;
            let won = switch.won.unwrap();
            assert(!switch.fell_back());
            assert(bank == 0 || bank == 1);
            let opened = switch.reopening.unwrap();
            if self.activated(bank, event, start) {
                let acquired = event.4.unwrap().0.before.hist();
                let published = won.event.load_timestamp + 1;
                let floor = event.5;
                assert(acquired.contains_timestamp(published));
                assert(acquired.thread_view(published) == won.event.store_message_view);
                reveal(covers_updates);
                assert(floor.contains(acquired.thread_view(published)));
                opened.after.get_timestamp_monotonic(floor, won.event.store_message_view);
                opened.after.get_timestamp_loc(event.0.point, floor);
            }
            assert(h.contains_timestamp(self.opened(bank, start)));
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn interference(
        self, bank: int, event: Probe, start: Opening, rows: Seq<Readers>, cut: nat,
    ) -> bool {
        let h = event.1.point.hist();
        let opened = self.opened(bank, start);
        let end = event.1.at();
        ||| exists|at: nat| opened <= at <= end && #[trigger] h.value(at) >= CLOSED
        ||| exists|i: int| 0 <= i < rows.len() && changed(#[trigger] rows[i], cut)
        ||| missing(rows, self.banks[bank].loc(), h, opened, end)
    }

    /// A prefix can stop at any failed strong comparison, including
    /// before the first return. Earlier failed entries on this bank
    /// consume distinct positions even across releases and reopens.
    pub(in crate::pool::banked_lifo) proof fn bound_counts(
        self, bank: int, log: Seq<Probe>, i: int, start: Opening, history: ReaderHistory, call: int,
        rows: Seq<Readers>, owners: Seq<nat>, returned: Map<nat, nat>, width: nat, cut: nat,
    )
        requires
            self.wf(), 0 <= bank < 2, self.counted(history),
            0 <= call < rows.len(), rows[call] == history.entries, log == history.losses[bank],
            0 <= i < log.len(), self.source(bank, log[i], start),
            outstanding(owners, returned, width), rows.len() == owners.len(),
            forall|j: int| 0 <= j < rows.len() ==> ordered(#[trigger] rows[j]),
        ensures
            self.activated(bank, log[i], start) ==> self.opened(bank, start) <= log[i].0.at() < log[i].1.at(),
            self.banks[bank].first() + i + 1 <= self.opened(bank, start)
                + 2 * ((width + returned.len()) * (cut + 1))
                || self.interference(bank, log[i], start, rows, cut),
    {
        assert(bank == 0 || bank == 1);
        assert(self.ordered_counts(bank, log));
        let event = log[i];
        self.opening_floor(bank, event, start);
        reveal(FastHead::probe);
        let h = event.1.point.hist();
        let gate = self.banks[bank];
        assert(h.contains_timestamp(event.1.at()));
        if self.opened(bank, start) <= event.1.at() {
            turnover(rows, owners, returned, width, gate.loc(), h,
                gate.first(), last_of(event.1.point, gate.first()), self.opened(bank, start), event.1.at(), cut);
        }
    }
}

} // verus!
