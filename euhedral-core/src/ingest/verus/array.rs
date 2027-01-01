// verus: proven
//! Fixed-batch publication on the source's one partition.

use super::batch::publish;
use super::contracts::Published;
use super::frame_ownership::on_error;
use super::ingest_queue::{offered, settlement};
use super::transfer::{Destination, Writer};
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_data_structures::queues::CompactPointer;
use vstd::prelude::*;

verus! {

proof fn partition_zero_preserves_the_input_prefix<T: CompactPointer>(
    i: int, before_offer: impl FnOnce(), result: Result<(), T>, prefix: Seq<T>,
    frames: Vec<T>, count: &ClosableCount, writer: &Writer<T>,
    offer: impl Fn(usize, T) -> Result<(), T>, finish: impl FnOnce(), refused: impl FnOnce(T),
)
    requires
        writer.producer_partitions().len() == 1,
        forall|f: T| #[trigger] offer.requires((0usize, f)),
        forall|f: T, reply: Result<(), T>| #[trigger] offer.ensures((0usize, f), reply)
            ==> offered(before_offer, count, writer, Destination::Partition(0), f, reply),
        finish.requires(()),
        forall|f: T| #[trigger] refused.requires((f,)),
        call_ensures(publish, (frames, offer, finish), (result, Ghost(prefix))),
    ensures
        result.is_ok() ==> prefix == frames@ && finish.ensures((), ()),
        result.is_err() ==> prefix.len() < frames@.len() && result == Err(frames@[prefix.len() as int]),
        call_requires(on_error, (result, refused)),
        prefix.len() < frames@.len() && call_ensures(on_error, (result, refused), ())
            ==> refused.ensures((frames@[prefix.len() as int],), ()),
        0 <= i < prefix.len() ==> {
            let f = prefix[i];
            &&& f == frames@[i]
            &&& exists|r: Published<T>| #[trigger] r.item() == Some(f) && r.slot_position() >= 0
        },
{
    assert(call_requires(publish, (frames, offer, finish)));
    if 0 <= i < prefix.len() {
        assert(prefix[i] == frames@[i]);
        let accepted = choose|r: Result<(), T>| r.is_ok() && #[trigger] offer.ensures((0usize, frames@[i]), r);
        settlement(before_offer, count, writer, Destination::Partition(0), prefix[i], accepted);
    }
    if result.is_err() {
        settlement(before_offer, count, writer, Destination::Partition(0), frames@[prefix.len() as int], result);
        assert(result == Err(frames@[prefix.len() as int]));
    } else {
        assert(prefix == frames@ && finish.ensures((), ()));
    }
}

} // verus!
