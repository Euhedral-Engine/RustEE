// verus: proven
//! Shared custody while the consumer holds the claimed slot's word.

use super::{FrontWordLoan, restore, withdraw};
use crate::queues::verus::bounded_physical::live::{LiveInterval, LiveParts, retain_front_view};
use crate::queues::verus::bounded_physical::{
    CellHistory, PhysicalInvariant, PhysicalKey, PhysicalReader,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(in crate::queues) type FrontSlot<V> = (usize, CellHistory<V>);
pub(in crate::queues) type FrontCustody<V> = GhostVar<Option<FrontSlot<V>>>;
type CustodyAuthority<V> = GhostVarAuth<Option<FrontSlot<V>>>;
type SharedParts<R, E, V> = (LiveParts<R, E, V>, CustodyAuthority<V>);
type SharedKey<R, E, V> = (PhysicalKey<R, E, V>, Loc);

pub(in crate::queues) struct SharedInterval;

impl<R: Objective, E: Objective, V> InvariantPredicate<SharedKey<R, E, V>, SharedParts<R, E, V>> for SharedInterval {
    closed spec fn inv(key: SharedKey<R, E, V>, state: SharedParts<R, E, V>) -> bool {
        let (physical, authority) = key;
        let (rest, custody) = state;
        &&& authority == custody.id()
        &&& rest.0.1.1.1.0.1@ == custody@
        &&& LiveInterval::inv(physical, rest)
    }
}

pub(in crate::queues) type SharedFront<R, E, V> =
    ObjectiveInvariant<SharedKey<R, E, V>, SharedParts<R, E, V>, SharedInterval>;

pub(in crate::queues) proof fn install<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, namespace: int, tracked live: LiveParts<R, E, V>,
) -> (tracked installed: (SharedFront<R, E, V>, FrontCustody<V>))
    requires LiveInterval::inv(key, live), live.0.1.1.1.0.1@.is_none(),
    ensures
        installed.0.constant() == (key, installed.1.id()),
        installed.0.namespace() == namespace,
        installed.1@.is_none(),
{
    let tracked (authority, custody) = GhostVarAuth::<Option<FrontSlot<V>>>::new(None);
    (ObjectiveInvariant::new((key, custody.id()), (live, authority), namespace), custody)
}

pub(in crate::queues) proof fn borrow_front<R: Objective, E: Objective, V>(
    tracked shared: &SharedFront<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &mut PhysicalReader, tracked custody: &mut FrontCustody<V>,
) -> (tracked loan: FrontWordLoan<V>)
    requires
        old(custody).id() == shared.constant().1, old(custody)@.is_none(),
        old(reader).id() == shared.constant().0.reader, old(reader)@.claimed(), !old(reader)@.loaned(),
    ensures
        final(custody).id() == old(custody).id(),
        final(custody)@ == Some((shared.constant().0.index(old(reader)@.ticket - 1), loan.cell())),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::super::ReaderProgress { loan_floor: Some(loan.cell().1@), ..old(reader)@ }),
        loan.matches(*final(reader)),
        old(reader)@.claim.unwrap().history == (shared.constant().0.claim_history)(loan.cell().0),
        loan.cell().0.hist().is_max_timestamp(loan.message().stamp),
        loan.cell().0.hist().get(loan.message().stamp) == Some((loan.message().word, loan.message().message)),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant().0;
    let tracked loan;
    open_atomic_invariant_in_proof!(credit => shared.inner() => state => {
        let tracked (live, mut authority) = state;
        authority.agree(custody);
        let tracked (rest, front) = withdraw(key, live, reader);
        let index = key.index(reader@.ticket - 1);
        authority.update(custody, Some((index, front.cell())));
        state = (rest, authority);
        loan = front;
    });
    loan
}

pub(in crate::queues) proof fn return_front<R: Objective, E: Objective, V>(
    tracked shared: &SharedFront<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &mut PhysicalReader, tracked custody: &mut FrontCustody<V>,
    tracked loan: FrontWordLoan<V>,
)
    requires
        old(custody).id() == shared.constant().1,
        old(custody)@ == Some((shared.constant().0.index(old(reader)@.ticket - 1), loan.cell())),
        old(reader).id() == shared.constant().0.reader, old(reader)@.loaned(), loan.matches(*old(reader)),
    ensures
        final(custody).id() == old(custody).id(), final(custody)@.is_none(),
        final(reader).id() == old(reader).id(),
        final(reader)@ == (super::super::ReaderProgress { loan_floor: None, ..old(reader)@ }),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant().0;
    open_atomic_invariant_in_proof!(credit => shared.inner() => state => {
        let tracked (rest, mut authority) = state;
        authority.agree(custody);
        let tracked live = restore(key, rest, reader, loan);
        authority.update(custody, None);
        state = (live, authority);
    });
}


pub(in crate::queues) proof fn retain_received_view<R: Objective, E: Objective, V>(
    tracked shared: &SharedFront<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &mut PhysicalReader, tracked custody: &FrontCustody<V>, tracked seen: &ViewSeen,
)
    requires
        custody.id() == shared.constant().1, custody@.is_none(),
        old(reader).id() == shared.constant().0.reader, old(reader)@.claimed(),
        seen@.contains(old(reader)@.seen),
    ensures
        final(reader).id() == old(reader).id(),
        final(reader)@ == (crate::queues::consumer_reader::ReaderProgress { seen: seen@, ..old(reader)@ }),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant().0;
    open_atomic_invariant_in_proof!(credit => shared.inner() => state => {
        let tracked (live, authority) = state;
        authority.agree(custody);
        let tracked next = retain_front_view(key, live, reader, seen);
        state = (next, authority);
    });
}

} // verus!
