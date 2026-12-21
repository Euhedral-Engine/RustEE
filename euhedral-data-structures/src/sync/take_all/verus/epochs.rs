// verus: proven
//! The head's contiguous read-modify-write history between ordered reopens.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use euhedral_weak_memory::atomic_weak::{
    AtomicHistory, AtomicPointsTo, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::objective_tokens;
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::raw_ptr::Provenance;

verus! {

pub ghost struct HeadVersion {
    pub stamp: nat,
    pub address: usize,
    pub provenance: Provenance,
}

pub ghost struct EpochPublication {
    pub generation: nat,
    pub first_write: nat,
    pub publication_view: ThreadView,
}

pub open spec fn version<N>(stamp: nat, pointer: *mut N) -> HeadVersion {
    HeadVersion { stamp, address: pointer.addr(), provenance: pointer@.provenance }
}

pub open spec fn version_in_history<N>(entry: HeadVersion, hist: AtomicHistory<*mut N>) -> bool {
    hist.contains_timestamp(entry.stamp) && entry == version(entry.stamp, hist.value(entry.stamp))
}

pub open spec fn versions_match<N>(entries: Set<HeadVersion>, hist: AtomicHistory<*mut N>) -> bool {
    &&& forall|entry: HeadVersion| #[trigger] entries.contains(entry) ==> version_in_history(entry, hist)
    &&& forall|stamp: nat| #[trigger] hist.contains_timestamp(stamp)
        ==> entries.contains(version(stamp, hist.value(stamp)))
}

pub proof fn append_version<N>(
    entries: Set<HeadVersion>,
    history: AtomicHistory<*mut N>,
    stamp: nat,
    pointer: *mut N,
    view: ThreadView,
)
    requires
        versions_match(entries, history),
        !history.contains_timestamp(stamp),
    ensures versions_match(entries.insert(version(stamp, pointer)), history.insert(stamp, pointer, view)),
{
    broadcast use group_view_history;
    let written = version(stamp, pointer);
    let updated = history.insert(stamp, pointer, view);
    assert forall|entry: HeadVersion| #[trigger] entries.insert(written).contains(entry)
        implies version_in_history(entry, updated) by {
        if entry != written {
            assert(entries.contains(entry));
            assert(entry.stamp != stamp);
        }
    }
    assert forall|at: nat| #[trigger] updated.contains_timestamp(at)
        implies entries.insert(written).contains(version(at, updated.value(at))) by {
        if at != stamp {
            assert(history.contains_timestamp(at));
            assert(updated.value(at) == history.value(at));
        }
    }
}

tokenized_state_machine!(HeadVersions {
    fields {
        #[sharding(variable)]
        pub written: Set<HeadVersion>,
        #[sharding(persistent_set)]
        pub reads: Set<HeadVersion>,
    }

    init! {
        initialize(initial: HeadVersion) {
            init written = Set::empty().insert(initial);
            init reads = Set::empty();
        }
    }

    transition! {
        append(entry: HeadVersion) {
            update written = pre.written.insert(entry);
        }
    }

    transition! {
        observe(entry: HeadVersion) {
            require pre.written.contains(entry);
            add reads (union)= set { entry };
        }
    }

    property! {
        occurred(entry: HeadVersion) {
            have reads >= set { entry };
            assert pre.written.contains(entry);
        }
    }

    #[invariant]
    pub fn reads_are_written(&self) -> bool {
        self.reads.subset_of(self.written)
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, initial: HeadVersion) {}

    #[inductive(append)]
    fn append_inductive(pre: Self, post: Self, entry: HeadVersion) {}

    #[inductive(observe)]
    fn observe_inductive(pre: Self, post: Self, entry: HeadVersion) {}
});

objective_tokens!(HeadVersions { written, reads });

pub open spec fn epoch_history<N>(history: AtomicHistory<*mut N>, begin: nat, tip: nat) -> bool {
    &&& begin <= tip
    &&& history.contains_timestamp(begin)
    &&& history.is_max_timestamp(tip)
    &&& forall|stamp: nat| #[trigger] history.contains_timestamp(stamp)
        && begin <= stamp && stamp < tip ==> history.contains_timestamp(stamp + 1)
}

pub open spec fn has_seen<N>(point: AtomicPointsTo<*mut N>, view: ThreadView, stamp: nat) -> bool {
    point.get_timestamp(view).is_some() && stamp <= point.get_timestamp(view).unwrap()
}

pub proof fn initialize_epoch<N>(history: AtomicHistory<*mut N>, at: nat, value: *mut N, view: ThreadView)
    requires history.is_singleton(at, (value, view)),
    ensures epoch_history(history, at, at),
{}

pub proof fn fresh_successor_reads_the_tip<N>(
    history: AtomicHistory<*mut N>,
    begin: nat,
    tip: nat,
    source: nat,
)
    requires
        epoch_history(history, begin, tip),
        begin <= source,
        history.contains_timestamp(source),
        !history.contains_timestamp(source + 1),
    ensures source == tip,
{}

pub proof fn extend_epoch<N>(
    history: AtomicHistory<*mut N>,
    begin: nat,
    tip: nat,
    written: *mut N,
    view: ThreadView,
)
    requires epoch_history(history, begin, tip),
    ensures epoch_history(history.insert(tip + 1, written, view), begin, tip + 1),
{
    broadcast use group_view_history;
    let updated = history.insert(tip + 1, written, view);
    assert forall|stamp: nat| #[trigger] updated.contains_timestamp(stamp) implies stamp <= tip + 1 by {
        assert(stamp == tip + 1 || history.contains_timestamp(stamp));
    }
    assert forall|stamp: nat| #[trigger] updated.contains_timestamp(stamp)
        && begin <= stamp && stamp < tip + 1 implies updated.contains_timestamp(stamp + 1) by {
        if stamp < tip {
            assert(history.contains_timestamp(stamp));
            assert(history.contains_timestamp(stamp + 1));
        }
    }
}

pub proof fn reopen_epoch<N>(
    previous: AtomicPointsTo<*mut N>,
    next: AtomicPointsTo<*mut N>,
    before: ThreadView,
    after: ThreadView,
    begin: nat,
    tip: nat,
    null: *mut N,
    receipt: StoreData,
)
    requires
        epoch_history(previous.hist(), begin, tip),
        has_seen(previous, before, tip),
        null.addr() == 0,
        store_release(previous, next, before, after, null, receipt.timestamp, receipt.message_view),
    ensures
        tip < receipt.timestamp,
        epoch_history(next.hist(), receipt.timestamp, receipt.timestamp),
        next.hist().get_value(receipt.timestamp) == Some(null),
        has_seen(next, receipt.message_view, receipt.timestamp),
{
    broadcast use group_view_history;
    let history = next.hist();
    assert forall|stamp: nat| #[trigger] history.contains_timestamp(stamp) implies stamp <= receipt.timestamp by {
        assert(stamp == receipt.timestamp || previous.hist().contains_timestamp(stamp));
    }
}

pub proof fn acquire_reopened_epoch<N>(
    published: AtomicPointsTo<*mut N>,
    current: AtomicPointsTo<*mut N>,
    publication: ThreadView,
    acquired: ThreadView,
    begin: nat,
)
    requires
        published.loc() == current.loc(),
        has_seen(published, publication, begin),
        acquired.contains(publication),
    ensures has_seen(current, acquired, begin),
{
    published.get_timestamp_monotonic(acquired, publication);
    published.get_timestamp_loc(current, acquired);
}

pub open spec fn epoch_pointers<N>(
    history: AtomicHistory<*mut N>,
    begin: nat,
    pointers: Map<usize, *mut N>,
    null: *mut N,
) -> bool {
    forall|stamp: nat| #[trigger] history.contains_timestamp(stamp) && begin <= stamp ==> {
        let pointer = history.value(stamp);
        if pointer.addr() == 0 {
            pointer == null
        } else if pointer.addr() >= 4 {
            pointers.dom().contains(pointer.addr()) && pointers[pointer.addr()] == pointer
        } else {
            pointer.addr() == 1 || pointer.addr() == 2
        }
    }
}

pub proof fn address_agrees_in_epoch<N>(
    history: AtomicHistory<*mut N>,
    begin: nat,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    observed_at: nat,
    actual_at: nat,
    observed: *mut N,
    actual: *mut N,
)
    requires
        epoch_pointers(history, begin, pointers, null),
        begin <= observed_at,
        begin <= actual_at,
        history.get_value(observed_at) == Some(observed),
        history.get_value(actual_at) == Some(actual),
        observed.addr() == actual.addr(),
        observed.addr() == 0 || observed.addr() >= 4,
    ensures actual == observed,
{
    broadcast use group_view_history;
    assert(history.get(observed_at).is_some());
    assert(history.get(actual_at).is_some());
    assert(history.contains_timestamp(observed_at));
    assert(history.contains_timestamp(actual_at));
    assert(history.value(observed_at) == observed);
    assert(history.value(actual_at) == actual);
    if observed.addr() == 0 {
        assert(observed == null);
        assert(actual == null);
    } else {
        assert(pointers[observed.addr()] == observed);
        assert(pointers[actual.addr()] == actual);
    }
}

} // verus!
