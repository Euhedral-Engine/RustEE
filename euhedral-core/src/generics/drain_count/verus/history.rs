// verus: proven
//! Every update forwards the publication of all earlier retirements.

use super::{Change, State};
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub open spec fn chain(h: AtomicHistory<usize>, tip: nat) -> bool {
    &&& h.is_max_timestamp(tip)
    &&& forall|t: nat| #[trigger] h.get(t).is_some() ==>
        (t < tip ==> h.get(t + 1).is_some()) && h.thread_view(tip).contains(h.thread_view(t))
}

pub proof fn append(h: AtomicHistory<usize>, tip: nat, source: nat, value: usize, msg: ThreadView)
    requires
        chain(h, tip), h.get(source).is_some(), !h.contains_timestamp(source + 1),
        msg.contains(h.thread_view(source)),
    ensures source == tip, chain(h.insert(source + 1, value, msg), source + 1),
{
    let next = h.insert(source + 1, value, msg);
    if source < tip { assert(h.get(source + 1).is_some()); }
    assert forall|t: nat| #[trigger] next.contains_timestamp(t) implies t <= source + 1 by {
        if t != source + 1 { assert(h.contains_timestamp(t)); }
    }
    assert forall|t: nat| #[trigger] next.get(t).is_some() implies
        (t < source + 1 ==> next.get(t + 1).is_some()) && next.thread_view(source + 1).contains(next.thread_view(t)) by {
        if t != source + 1 {
            assert(h.get(t).is_some());
            assert(h.thread_view(tip).contains(h.thread_view(t)));
            if t < source { assert(h.get(t + 1).is_some()); }
        }
    }
}

/// The current update acquires every earlier message in its prior history.
pub proof fn acquires(state: &State, c: Change, token: Option<GhostVar<()>>, after: ThreadView,
    stamp: nat, word: usize, msg: ThreadView)
    requires state.changed(c, token, after), c.prior.hist().get(stamp) == Some((word, msg)),
    ensures stamp <= c.update.load_timestamp, after.contains(msg),
{
    assert(c.prior.hist().thread_view(c.update.load_timestamp).contains(msg));
}

} // verus!
