// verus: proven
//! Shared custody while the consumer holds the claimed slot's word.

use super::{FrontWordLoan, restore, with_front, withdraw};
use crate::queues::verus::bounded_physical::live::{
    LiveInterval, LiveParts, live_parts_valid, retain_front_view,
};
use crate::queues::verus::bounded_physical::{
    CellHistory, PhysicalInvariant, PhysicalKey, PhysicalReader, physical_parts_valid,
};
use crate::queues::verus::bounded_spsc::Window;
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
        &&& if custody@.is_some() {
            let (index, cell) = custody@.unwrap();
            let window = Window::from_parts(rest.0.0);
            &&& !rest.0.1.0.contains_key(index)
            &&& window.claim.is_some()
            &&& index == physical.index(window.first() - 1)
            &&& forall |rear: int| window.first() <= rear <= window.end() ==> #[trigger] physical.index(rear) != index
            &&& LiveInterval::inv(physical, with_front(rest, index, cell))
        } else {
            LiveInterval::inv(physical, rest)
        }
    }
}

pub(in crate::queues) type SharedFront<R, E, V> =
    ObjectiveInvariant<SharedKey<R, E, V>, SharedParts<R, E, V>, SharedInterval>;

pub(in crate::queues) proof fn install<R: Objective, E: Objective, V>(
    key: PhysicalKey<R, E, V>, namespace: int, tracked live: LiveParts<R, E, V>,
) -> (tracked installed: (SharedFront<R, E, V>, FrontCustody<V>))
    requires LiveInterval::inv(key, live),
    ensures
        installed.0.constant() == (key, installed.1.id()),
        installed.0.namespace() == namespace,
        installed.1@.is_none(),
{
    let tracked (authority, custody) = GhostVarAuth::<Option<FrontSlot<V>>>::new(None);
    (ObjectiveInvariant::new((key, custody.id()), (live, authority), namespace), custody)
}

/// Reuses the original slot permissions before the protocol is shared.
pub(in crate::queues) proof fn from_initialized<R: Objective, E: Objective, V>(
    tracked original: PhysicalInvariant<R, E, V>,
) -> (tracked installed: (SharedFront<R, E, V>, FrontCustody<V>))
    ensures
        installed.0.constant() == (original.constant(), installed.1.id()),
        installed.0.namespace() == original.namespace(),
        installed.1@.is_none(),
    opens_invariants [original.namespace()]
{
    let key = original.constant();
    let namespace = original.namespace();
    let tracked live = original.into_inner();
    install(key, namespace, live)
}

pub(in crate::queues) proof fn borrow_front<R: Objective, E: Objective, V>(
    tracked shared: &SharedFront<R, E, V>, tracked credit: OpenInvariantCredit,
    tracked reader: &PhysicalReader, tracked custody: &mut FrontCustody<V>,
) -> (tracked loan: FrontWordLoan<V>)
    requires
        old(custody).id() == shared.constant().1, old(custody)@.is_none(),
        reader.id() == shared.constant().0.reader, reader@.claimed(),
    ensures
        final(custody).id() == old(custody).id(),
        final(custody)@ == Some((shared.constant().0.index(reader@.ticket - 1), loan.cell())),
        loan.matches(*reader),
        reader@.claim.unwrap().history == (shared.constant().0.claim_history)(loan.cell().0),
        loan.cell().0.hist().is_max_timestamp(loan.message().stamp),
        loan.cell().0.hist().get(loan.message().stamp) == Some((loan.message().word, loan.message().message)),
    opens_invariants [shared.namespace()]
{
    let key = shared.constant().0;
    let tracked loan;
    open_atomic_invariant_in_proof!(credit => shared.inner() => state => {
        let tracked (live, mut authority) = state;
        authority.agree(custody);
        live_parts_valid(key, live);
        physical_parts_valid(key, live.0);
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
    tracked reader: &PhysicalReader, tracked custody: &mut FrontCustody<V>,
    tracked loan: FrontWordLoan<V>,
)
    requires
        old(custody).id() == shared.constant().1,
        old(custody)@ == Some((shared.constant().0.index(reader@.ticket - 1), loan.cell())),
        reader.id() == shared.constant().0.reader, loan.matches(*reader),
    ensures final(custody).id() == old(custody).id(), final(custody)@.is_none(),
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
