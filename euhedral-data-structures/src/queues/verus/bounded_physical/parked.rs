// verus: proven
//! The unclaimed consumer fragment parked in the live protocol, and the receipt its parking leaves.

use super::PhysicalReader;
use crate::queues::consumer_reader::ReaderProgress;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

/// Which consumer fragment was parked, with the progress it carried.
pub(in crate::queues) ghost struct ParkMark {
    pub reader: Loc,
    pub progress: ReaderProgress,
}

/// The parking custody the protocol invariant owns: the parked reader, the authority of the
/// parking mark and, while no reader is parked, the token that agrees with it.
///
/// The authority is created with the protocol and never replaced. While the reader is
/// away its token is in the receipt; while it is parked the receipt agrees with the
/// authority, so a receipt cannot outlive the parking it records. A tuple, because the
/// invariant's state must be objective and the tuple of objective parts is.
pub(in crate::queues) type ParkedSlot = (
    Option<PhysicalReader>, (GhostVarAuth<Option<ParkMark>>, Option<GhostVar<Option<ParkMark>>>),
);

/// The caller's evidence that the reader it handed over is parked in this protocol.
#[allow(dead_code, reason = "the parking receipt is erased")]
pub(in crate::queues) tracked struct ParkedReceipt {
    token: GhostVar<Option<ParkMark>>,
}

/// The parked reader fragment, if one is parked.
pub(in crate::queues) closed spec fn parked_reader(slot: ParkedSlot) -> Option<PhysicalReader> { slot.0 }

/// The identity of the mark every receipt of this protocol agrees with.
pub(in crate::queues) closed spec fn parked_mark_id(slot: ParkedSlot) -> Loc { slot.1.0.id() }

pub(in crate::queues) closed spec fn parked_well_formed(slot: ParkedSlot) -> bool {
    let (reader, (mark, idle)) = slot;
    &&& mark@.is_some() == reader.is_some()
    &&& reader matches Some(reader) ==> mark@ == Some(ParkMark { reader: reader.id(), progress: reader@ })
    &&& idle.is_some() == reader.is_none()
    &&& idle matches Some(token) ==> token.id() == mark.id() && token@ == mark@
}

pub(in crate::queues) proof fn parked_new() -> (tracked slot: ParkedSlot)
    ensures parked_well_formed(slot), parked_reader(slot).is_none(),
{
    let tracked (mark, token) = GhostVarAuth::new(None::<ParkMark>);
    (None, (mark, Some(token)))
}

/// Takes the reader into custody and hands its receipt to the caller.
pub(in crate::queues) proof fn parked_park(tracked slot: ParkedSlot, tracked reader: PhysicalReader)
    -> (tracked out: (ParkedSlot, ParkedReceipt))
    requires parked_well_formed(slot), parked_reader(slot).is_none(),
    ensures
        parked_well_formed(out.0), parked_mark_id(out.0) == parked_mark_id(slot),
        parked_reader(out.0) == Some(reader),
        out.1.id() == parked_mark_id(slot),
        out.1.mark() == Some(ParkMark { reader: reader.id(), progress: reader@ }),
{
    let tracked (_, (mut mark, idle)) = slot;
    let tracked mut token = idle.tracked_unwrap();
    mark.update(&mut token, Some(ParkMark { reader: reader.id(), progress: reader@ }));
    ((Some(reader), (mark, None)), ParkedReceipt { token })
}

/// Returns the parked reader to whoever presents the receipt of its parking.
pub(in crate::queues) proof fn parked_unpark(tracked slot: ParkedSlot, tracked receipt: ParkedReceipt)
    -> (tracked out: (ParkedSlot, PhysicalReader))
    requires parked_well_formed(slot), receipt.id() == parked_mark_id(slot), receipt.mark().is_some(),
    ensures
        parked_well_formed(out.0), parked_mark_id(out.0) == parked_mark_id(slot),
        parked_reader(out.0).is_none(),
        out.1.id() == receipt.mark().unwrap().reader,
        out.1@ == receipt.mark().unwrap().progress,
        parked_reader(slot) == Some(out.1),
{
    let tracked (reader, (mut mark, _)) = slot;
    let tracked ParkedReceipt { token: mut token } = receipt;
    mark.agree(&token);
    let tracked reader = reader.tracked_unwrap();
    mark.update(&mut token, None);
    ((None, (mark, Some(token))), reader)
}

impl ParkedReceipt {
    pub(in crate::queues) closed spec fn id(&self) -> Loc { self.token.id() }

    pub(in crate::queues) closed spec fn mark(&self) -> Option<ParkMark> { self.token@ }

    /// This receipt records `progress` of the reader `reader`, parked under `id`.
    pub(in crate::queues) open spec fn records(&self, id: Loc, reader: Loc, progress: ReaderProgress) -> bool {
        &&& self.id() == id
        &&& self.mark() == Some(ParkMark { reader, progress })
    }
}

} // verus!
