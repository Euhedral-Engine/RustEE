// verus: proven
//! Dense physical histories between exclusive epoch resets.

pub(in crate::pool::banked_lifo) use super::epoch_links::{
    EpochBinding, EpochLinks, SuffixWalk, SuffixWitness,
};
pub(in crate::pool::banked_lifo) use super::epoch_presence::{
    EpochAdoption, EpochFieldKey, EpochFields, epoch_presence,
};
pub(in crate::pool::banked_lifo) use super::epoch_segments::{
    CursorObservation, CursorUser, EpochSegments,
};

use super::super::references::ReferenceCount;
use super::super::word::INIT;
use super::backings::{BackingInvariant, MemberHandle, RecordSupport};
use super::chain::LinkDirectory;
use super::epoch_refs::EpochLease;
use super::record_fields::FieldStamp;
use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub ghost struct EpochReset {
    pub presence: InstanceId,
    pub cursor: FieldStamp<u64>,
    pub suffix: FieldStamp<u32>,
    pub cursor_fresh: bool,
    pub suffix_fresh: bool,
    pub pending: Option<InstanceId>,
    pub birth: Option<nat>,
    pub domain: Option<(LinkDirectory, u32)>,
}

impl EpochReset {
    pub open spec fn initialized(self) -> bool {
        &&& self.cursor.point.hist().get(self.cursor.last).is_some()
        &&& self.cursor.point.hist().value(self.cursor.last) == INIT as u64
        &&& self.suffix.point.hist().get(self.suffix.last).is_some()
        &&& self.suffix.point.hist().value(self.suffix.last) == INIT
    }

    pub open spec fn live(self) -> bool { !self.cursor_fresh && !self.suffix_fresh }

    pub open spec fn fresh(self) -> bool { self.cursor_fresh && self.suffix_fresh }

    pub open spec fn published(self, pending: InstanceId, birth: Option<nat>, domain: (LinkDirectory, u32)) -> Self {
        Self { cursor_fresh: false, suffix_fresh: false, pending: Some(pending), birth, domain: Some(domain), ..self }
    }

    pub(in crate::pool::banked_lifo) open spec fn seen(self, view: ThreadView) -> bool {
        self.cursor.seen(view) && self.suffix.seen(view)
    }

    pub(in crate::pool::banked_lifo) proof fn forward(self, prior: ThreadView, later: ThreadView)
        requires self.seen(prior), later.contains(prior),
        ensures self.seen(later),
    {
        self.cursor.forward(prior, later);
        self.suffix.forward(prior, later);
    }
}

pub type EpochWriter = GhostVar<EpochReset>;

pub(in crate::pool::banked_lifo) tracked enum EpochAccess<'a> {
    Permanent,
    Counted(tracked &'a EpochLease),
    Record(tracked &'a ReferenceCount, tracked &'a RecordSupport, tracked &'a BackingInvariant, ghost u64),
    DrainRecord {
        tracked count: &'a ReferenceCount,
        tracked backing: &'a BackingInvariant,
        ghost handle: MemberHandle,
        ghost amount: u64,
    },
}

impl EpochAccess<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        match self {
            Self::Record(count, _, backing, _)
            | Self::DrainRecord { count, backing, .. } =>
                iset![count.namespace(), backing.namespace()],
            _ => ISet::empty(),
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn drain_handle(self) -> Option<MemberHandle> {
        match self {
            Self::DrainRecord { handle, .. } => Some(handle),
            _ => None,
        }
    }
}

pub ghost struct EpochRegion {
    pub first: nat,
    pub last: nat,
}

impl EpochRegion {
    pub open spec fn covers<T>(self, history: AtomicHistory<T>) -> bool {
        &&& self.first <= self.last
        &&& history.is_max_timestamp(self.last)
        &&& forall|at: nat| self.first <= at <= self.last ==> #[trigger] history.contains_timestamp(at)
    }

    pub open spec fn seen<T>(self, point: AtomicPointsTo<T>, view: ThreadView) -> bool {
        &&& point.get_timestamp(view).is_some()
        &&& point.get_timestamp(view).unwrap() >= self.first
    }
}

pub closed spec fn epoch_last<T>(point: AtomicPointsTo<T>) -> nat {
    choose|at: nat| point.hist().is_max_timestamp(at)
}

proof fn last_matches<T>(point: AtomicPointsTo<T>, at: nat)
    requires point.hist().is_max_timestamp(at),
    ensures epoch_last(point) == at,
{
    reveal(epoch_last);
    let latest = epoch_last(point);
    assert(point.hist().is_max_timestamp(latest));
    assert(point.hist().contains_timestamp(latest));
    assert(point.hist().contains_timestamp(at));
}

pub proof fn start_epoch_word<T>(point: AtomicPointsTo<T>, at: nat, value: T, view: ThreadView)
    requires point.hist().is_singleton(at, (value, view)),
    ensures
        (EpochRegion { first: at, last: at }).covers(point.hist()),
        epoch_last(point) == at,
{
    assert forall|time: nat| #[trigger] point.hist().contains_timestamp(time) implies time == at by {}
    last_matches(point, at);
}

pub proof fn reset_epoch_word<T>(
    prior: AtomicPointsTo<T>, after: AtomicPointsTo<T>, previous: EpochRegion,
    value: T, written_at: nat, entered: ThreadView, message: ThreadView,
) -> (new: EpochRegion)
    requires
        previous.covers(prior.hist()), previous.seen(prior, entered),
        prior.get_timestamp(entered).unwrap() < written_at,
        store_insert_history(prior, after, value, written_at, message),
    ensures
        new.covers(after.hist()),
        new.first == written_at && new.last == written_at,
        new.last == epoch_last(after),
        after.hist().get(written_at) == Some((value, message)),
{
    assert(written_at > previous.last) by {
        if written_at <= previous.last {
            assert(prior.hist().contains_timestamp(written_at));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= written_at by {
        if time != written_at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    last_matches(after, written_at);
    EpochRegion { first: written_at, last: written_at }
}

pub proof fn advance_epoch_word<T>(
    prior: AtomicPointsTo<T>, after: AtomicPointsTo<T>, previous: EpochRegion,
    value: T, event: UpdateData,
) -> (new: EpochRegion)
    requires
        previous.covers(prior.hist()),
        previous.first <= event.load_timestamp,
        prior.hist().contains_timestamp(event.load_timestamp),
        store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
    ensures
        event.load_timestamp == previous.last,
        new.covers(after.hist()),
        new.first == previous.first && new.last == previous.last + 1,
        new.last == epoch_last(after),
        after.hist().get(new.last) == Some((value, event.store_message_view)),
{
    let at = event.load_timestamp + 1;
    assert(event.load_timestamp == previous.last) by {
        if event.load_timestamp < previous.last {
            assert(prior.hist().contains_timestamp(at));
        }
    }
    assert forall|time: nat| #[trigger] after.hist().contains_timestamp(time) implies time <= at by {
        if time != at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    assert forall|time: nat| previous.first <= time <= at implies #[trigger] after.hist().contains_timestamp(time) by {
        if time != at {
            assert(prior.hist().contains_timestamp(time));
        }
    }
    last_matches(after, at);
    EpochRegion { first: previous.first, last: at }
}

} // verus!
