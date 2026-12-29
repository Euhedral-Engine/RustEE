// verus: proven
//! Carries the cursor publication across a change of rooted epoch.

use super::{cohort_record_history, observed_message};
use crate::pool::banked_lifo::cohort_admission::progress::same_selector;
use crate::pool::banked_lifo::trusted::EpochRegistration;
use crate::pool::banked_lifo::trusted::root_records::{CohortMessage, cohort_roots};
use crate::pool::trusted::history::contiguous;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

impl CohortMessage {
    pub(in crate::pool::banked_lifo) open spec fn rooted_epoch(self, inline: EpochRegistration) -> Option<EpochRegistration> {
        if self.publication.is_some() {
            Some(EpochRegistration::from_record(self.publication.unwrap()))
        } else if self.inline {
            Some(inline)
        } else {
            None
        }
    }
}

pub(in crate::pool::banked_lifo::tagged) open spec fn follows_root(
    previous: CohortMessage, next: CohortMessage, inline: EpochRegistration,
) -> bool {
    let old = previous.rooted_epoch(inline);
    let new = next.rooted_epoch(inline);
    &&& previous.word == next.word ==> same_selector(previous, next)
    &&& next.view.contains(previous.view)
    &&& old.is_some() && old != new ==> {
        &&& previous.closure.is_some() && previous.closure.unwrap().epoch == old.unwrap()
        &&& new.is_none()
        &&& old.unwrap().cursor_visible(next.view)
    }
}

pub(in crate::pool::banked_lifo::tagged) open spec fn departure_history(
    messages: Map<nat, CohortMessage>, inline: EpochRegistration,
) -> bool {
    forall|at: nat| at > 0 && #[trigger] messages.dom().contains(at)
        && messages.dom().contains((at - 1) as nat) ==>
        follows_root(messages[(at - 1) as nat], messages[at], inline)
}

proof fn find_departure(
    messages: Map<nat, CohortMessage>, inline: EpochRegistration, start: nat, end: nat,
) -> (at: nat)
    requires
        start < end,
        forall|seen: nat| start <= seen <= end ==> #[trigger] messages.dom().contains(seen),
        departure_history(messages, inline),
        messages[start].rooted_epoch(inline).is_some(),
        messages[start].rooted_epoch(inline) != messages[end].rooted_epoch(inline),
    ensures
        start < at <= end,
        messages[(at - 1) as nat].rooted_epoch(inline) == messages[start].rooted_epoch(inline),
        messages[at].rooted_epoch(inline).is_none(),
        follows_root(messages[(at - 1) as nat], messages[at], inline),
        messages[end].view.contains(messages[at].view),
    decreases end - start,
{
    let previous = (end - 1) as nat;
    assert(messages.dom().contains(previous));
    assert(messages.dom().contains(end));
    assert(follows_root(messages[previous], messages[end], inline));
    if messages[previous].rooted_epoch(inline) == messages[start].rooted_epoch(inline) {
        end
    } else {
        assert(start < previous);
        find_departure(messages, inline, start, previous)
    }
}

pub(in crate::pool::banked_lifo) tracked struct EpochDeparture {
    pub tracked closed: cohort_roots::messages,
    pub tracked empty: cohort_roots::messages,
}

impl EpochDeparture {
    pub(in crate::pool::banked_lifo) open spec fn witnessed(
        self, floor: cohort_roots::messages, seen: cohort_roots::messages, inline: EpochRegistration,
        point: AtomicPointsTo<u64>, returned: ThreadView,
    ) -> bool {
        let previous = self.closed.value();
        let next = self.empty.value();
        let original = floor.value().rooted_epoch(inline);
        &&& original.is_some()
        &&& seen.instance_id() == floor.instance_id()
        &&& self.closed.instance_id() == floor.instance_id() && self.empty.instance_id() == floor.instance_id()
        &&& self.closed.key() + 1 == self.empty.key()
        &&& floor.key() <= self.closed.key() < self.empty.key() <= seen.key()
        &&& point.hist().get(self.closed.key()) == Some((previous.word, previous.view))
        &&& point.hist().get(self.empty.key()) == Some((next.word, next.view))
        &&& previous.rooted_epoch(inline) == original
        &&& previous.closure.is_some() && previous.closure.unwrap().epoch == original.unwrap()
        &&& next.rooted_epoch(inline).is_none()
        &&& original.unwrap().cursor_visible(next.view)
        &&& seen.value().view.contains(next.view)
        &&& returned.contains(seen.value().view)
        &&& original.unwrap().cursor_visible(returned)
    }
}

pub(in crate::pool::banked_lifo::tagged) proof fn recover_departure(
    tracked roots: &cohort_roots::Instance, tracked state: &cohort_roots::state,
    tracked floor: &cohort_roots::messages, tracked seen: &cohort_roots::messages,
    inline: EpochRegistration, before: AtomicPointsTo<u64>, first: nat, returned: ThreadView,
) -> (tracked out: EpochDeparture)
    requires
        state.instance_id() == roots.id(),
        floor.instance_id() == roots.id(), seen.instance_id() == roots.id(),
        cohort_record_history(before, state.value(), seen.key(), inline),
        contiguous(before.hist(), first, seen.key()),
        floor.value().rooted_epoch(inline).is_some(),
        floor.value().rooted_epoch(inline) != seen.value().rooted_epoch(inline),
        returned.contains(seen.value().view),
    ensures out.witnessed(*floor, *seen, inline, before, returned),
{
    roots.recorded_message(floor.key(), floor.value(), state, floor);
    roots.recorded_message(seen.key(), seen.value(), state, seen);
    let history = state.value().messages;
    assert(before.hist().contains_timestamp(floor.key()));
    assert(first <= floor.key() < seen.key());
    assert forall|at: nat| floor.key() <= at <= seen.key() implies #[trigger] history.dom().contains(at) by {
        assert(before.hist().contains_timestamp(at));
    }
    let at = find_departure(history, inline, floor.key(), seen.key());
    let previous = (at - 1) as nat;
    assert(history.dom().contains(previous));
    assert(history.dom().contains(at));
    assert(first <= previous < at <= seen.key());
    assert(before.hist().contains_timestamp(previous));
    assert(before.hist().contains_timestamp(at));
    let tracked closed = roots.read_message(previous, state);
    let tracked empty = roots.read_message(at, state);
    assert(observed_message(state.value(), before, previous));
    assert(observed_message(state.value(), before, at));
    floor.value().rooted_epoch(inline).unwrap().forward_cursor(empty.value().view, returned);
    EpochDeparture { closed, empty }
}

} // verus!
