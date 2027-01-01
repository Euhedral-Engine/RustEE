// verus: proven
//! Fixed-batch publication on the source's one partition.

use super::batch::publish;
use super::contracts::{Published, Writers};
use super::ingest_queue::{Attempt, offered, settlement};
use super::transfer::{Destination, Writer};
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_data_structures::queues::CompactPointer;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

proof fn partition_zero_preserves_the_input_prefix<T: CompactPointer>(
    i: int, before_offer: impl FnOnce(), result: Result<(), T>, prefix: Seq<T>,
    frames: Vec<T>, count: &ClosableCount, writer: &Writer<T>,
    offer: impl Fn(usize, T) -> Result<(), T>, finish: impl FnOnce(),
    attempts: Seq<Attempt<T>>, tracked sessions: &Writers<T>,
    tracked publications: &Map<int, Published<T>>, tracked credit: OpenInvariantCredit,
)
    requires
        writer.producer_partitions().len() == 1, sessions.sessions.contains_key(0int),
        forall|f: T| #[trigger] offer.requires((0usize, f)),
        finish.requires(()),
        call_ensures(publish, (frames, offer, finish), (result, Ghost(prefix))),
        attempts.len() == prefix.len() + if result.is_err() { 1int } else { 0int },
        forall|k: int| 0 <= k < attempts.len() ==> {
            let a = #[trigger] attempts[k];
            &&& forall|reply: Result<(), T>| #[trigger] offer.ensures((0usize, frames@[k]), reply)
                && (if k < prefix.len() { reply.is_ok() } else { reply == result })
                ==> offered(before_offer, count, writer, Destination::Partition(0), frames@[k], reply, a)
            &&& sessions == &mut_ref_current(a.1)
            &&& k < prefix.len() ==> publications.contains_key(k) && a.5.1@ == Some(publications[k])
            &&& k > 0 ==> {
                let prior = attempts[k - 1];
                &&& mut_ref_current(a.0) == mut_ref_future(prior.0)
                &&& mut_ref_current(a.1) == mut_ref_future(prior.1)
                &&& mut_ref_current(a.2) == mut_ref_future(prior.2)
                &&& mut_ref_current(a.3) == mut_ref_future(prior.3)
            }
        },
    ensures
        result.is_ok() ==> prefix == frames@ && finish.ensures((), ()),
        result.is_err() ==> prefix.len() < frames@.len() && result == Err(frames@[prefix.len() as int])
            && attempts.last().5.1@.is_none(),
        0 <= i < prefix.len() ==> {
            let a = attempts[i];
            let r = a.5.1@.unwrap();
            &&& prefix[i] == frames@[i]
            &&& a.5.1@.is_some() && a.5.0@ == 0 && r.item() == Some(prefix[i])
            &&& mut_ref_current(a.1).sessions[0int].published_offer(&r, prefix[i])
            &&& r.started_at().contains(mut_ref_current(a.3)@)
            &&& r.completed_at() == mut_ref_future(a.3)@
            &&& mut_ref_future(a.2)[0int].remaining() + 2 == mut_ref_current(a.2)[0int].remaining()
            &&& i > 0 ==> publications[i - 1].slot_position() < publications[i].slot_position()
        },
    opens_invariants [sessions.sessions[0int].namespace()]
{
    assert(call_requires(publish, (frames, offer, finish)));
    if result.is_err() {
        let k = prefix.len() as int;
        settlement(before_offer, count, writer, Destination::Partition(0), frames@[k], result, attempts[k]);
    }
    if 0 <= i < prefix.len() {
        assert(prefix[i] == frames@[i]);
        let ok = choose|r: Result<(), T>| r.is_ok() && #[trigger] offer.ensures((0usize, frames@[i]), r);
        settlement(before_offer, count, writer, Destination::Partition(0), frames@[i], ok, attempts[i]);
        if i > 0 {
            assert(prefix[i - 1] == frames@[i - 1]);
            let prior = choose|r: Result<(), T>| r.is_ok() && #[trigger] offer.ensures((0usize, frames@[i - 1]), r);
            settlement(before_offer, count, writer, Destination::Partition(0),
                frames@[i - 1], prior, attempts[i - 1]);
            let tracked session = sessions.sessions.tracked_borrow(0);
            session.fifo_order_offer_offer(credit, publications.tracked_borrow(i - 1), prefix[i - 1],
                publications.tracked_borrow(i), prefix[i]);
        }
    }
}

} // verus!
