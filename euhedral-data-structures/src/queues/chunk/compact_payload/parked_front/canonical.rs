// verus: proven
//! Canonical typed storage for a returned compact reader's front.

use super::super::parking_receipt::{ParkingMark, ParkingReceipt};
use super::{CompactPointer, ParkedCompactFront, PointerSlot, PublicationParts, StoredFront};
use crate::queues::verus::bounded_physical::PhysicalKey;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

type Physical<T> = PhysicalKey<PublicationParts<T>, (), *mut u8>;
type Key<T> = (Physical<T>, Loc, Ghost<Seq<PointerSlot<T>>>);
type State<T> = (GhostVarAuth<Option<ParkingMark>>, Option<StoredFront<T>>);

pub(in crate::queues::chunk) struct ParkingPredicate;

impl<T: CompactPointer> InvariantPredicate<Key<T>, State<T>> for ParkingPredicate {
    closed spec fn inv(key: Key<T>, state: State<T>) -> bool {
        &&& state.0.id() == key.1
        &&& state.0@.is_some() == state.1.is_some()
        &&& state.1 matches Some(stored) ==> {
            let front = ParkedCompactFront::from_stored(stored);
            &&& front.key == (key.0, key.1)
            &&& front.retains_readable(key.2@)
            &&& state.0@ == Some(parking_mark(front))
        }
    }
}

pub(in crate::queues::chunk) type CompactParking<T> =
    ObjectiveInvariant<Key<T>, State<T>, ParkingPredicate>;

pub(in crate::queues) open spec fn parking_namespace() -> int { 17 }

pub(in crate::queues::chunk) proof fn initialize<T: CompactPointer>(
    key: Physical<T>, slots: Seq<PointerSlot<T>>,
) -> (tracked init: (CompactParking<T>, ParkingReceipt))
    ensures
        init.0.constant() == (key, init.1.id(), Ghost(slots)),
        init.0.namespace() == parking_namespace(), init.1.mark().is_none(),
{
    let tracked (authority, receipt) = ParkingReceipt::idle();
    let tracked parking = ObjectiveInvariant::new((key, receipt.id(), Ghost(slots)), (authority, None), parking_namespace());
    (parking, receipt)
}

pub(super) open spec fn parking_mark<T: CompactPointer>(front: ParkedCompactFront<T>) -> ParkingMark {
    ParkingMark {
        reader: front.key.0.reader,
        flag: front.flag,
        ticket: front.publication().ticket,
        stamp: front.issued(),
        claim: front.front,
        seen: front.required_view(),
    }
}

pub(in crate::queues::chunk) proof fn agree_receipts<T: CompactPointer>(
    tracked parking: &CompactParking<T>, tracked credit: OpenInvariantCredit,
    tracked first: &ParkingReceipt, tracked second: &ParkingReceipt,
)
    requires first.id() == parking.constant().1, second.id() == parking.constant().1,
    ensures first.mark() == second.mark(),
    opens_invariants [parking.namespace()]
{
    open_atomic_invariant_in_proof!(credit => parking.inner() => state => {
        first.agree(&state.0);
        second.agree(&state.0);
    });
}

pub(super) proof fn store<T: CompactPointer>(
    tracked parking: &CompactParking<T>, tracked credit: OpenInvariantCredit,
    tracked receipt: &mut ParkingReceipt, tracked front: ParkedCompactFront<T>,
)
    requires
        old(receipt).id() == parking.constant().1, old(receipt).mark().is_none(),
        front.key == (parking.constant().0, parking.constant().1),
        front.retains_readable(parking.constant().2@),
    ensures
        final(receipt).id() == old(receipt).id(), final(receipt).mark() == Some(parking_mark(front)),
    opens_invariants [parking.namespace()]
{
    open_atomic_invariant_in_proof!(credit => parking.inner() => state => {
        let tracked (mut authority, _) = state;
        receipt.agree(&authority);
        receipt.update(&mut authority, Some(parking_mark(front)));
        let tracked stored = front.into_storage();
        state = (authority, Some(stored));
    });
}

pub(super) proof fn take<T: CompactPointer>(
    tracked parking: &CompactParking<T>, tracked credit: OpenInvariantCredit,
    tracked receipt: &mut ParkingReceipt,
) -> (tracked front: ParkedCompactFront<T>)
    requires old(receipt).id() == parking.constant().1, old(receipt).mark().is_some(),
    ensures
        final(receipt).id() == old(receipt).id(), final(receipt).mark().is_none(),
        front.key == (parking.constant().0, parking.constant().1),
        front.retains_readable(parking.constant().2@),
        Some(parking_mark(front)) == old(receipt).mark(),
    opens_invariants [parking.namespace()]
{
    let tracked front;
    open_atomic_invariant_in_proof!(credit => parking.inner() => state => {
        let tracked (mut authority, held) = state;
        receipt.agree(&authority);
        front = ParkedCompactFront::from_storage(held.tracked_unwrap());
        receipt.update(&mut authority, None);
        state = (authority, None);
    });
    front
}

} // verus!
