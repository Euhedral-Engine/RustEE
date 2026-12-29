// verus: proven
//! A stack's owner can lend its generation to any number of simultaneous callers.
//! While it is lent, each successful head update determines its own place in the list.

use super::epoch_access::EpochAccess;
use super::epochs::EpochPublication;
use super::order::StackState;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::CountToken;
use vstd::tokens::InstanceId;

verus! {

pub ghost struct Snapshot {
    pub order: StackState,
    pub tip: nat,
    pub ticket: Option<nat>,
    pub pending: Set<(usize, Loc)>,
}

impl Snapshot {
    pub open spec fn idle(order: StackState, tip: nat) -> Self {
        Self { order, tip, ticket: None, pending: Set::empty() }
    }

    pub open spec fn users(self) -> Set<nat> {
        if self.ticket.is_some() { Set::empty().insert(self.ticket.unwrap()) } else { Set::empty() }
    }
}

pub ghost struct Generation {
    pub epoch_id: InstanceId,
    pub publication: EpochPublication,
    pub frozen: bool,
    pub solo: Option<Snapshot>,
}

pub(super) type Authority = GhostVarAuth<Generation>;
pub(super) type Owner = GhostVar<Generation>;
pub(super) type Checkout = (Owner, (EpochAccess::issued, EpochAccess::free));
pub(super) type Custody = (Authority, Option<Checkout>);

/// Each loan supplies an operation and its optional pending push.
pub type Loans = EpochAccess::free;

pub tracked struct StackAccess<'a> {
    pub(super) tracked owner: Option<Owner>,
    pub(super) tracked worker: Option<&'a Owner>,
    pub(super) tracked seen: ViewSeen,
    pub(super) tracked capacity: Option<EpochAccess::issued>,
    pub(super) tracked free: Loans,
}

impl<'a> StackAccess<'a> {
    pub(super) closed spec fn right(self) -> Owner {
        if self.owner.is_some() { self.owner.unwrap() } else { *self.worker.unwrap() }
    }

    pub closed spec fn id(self) -> Loc { self.right().id() }

    pub closed spec fn epoch_id(self) -> InstanceId { self.right()@.epoch_id }

    pub closed spec fn available(self) -> nat { self.free.count() }

    pub closed spec fn issued(self) -> nat {
        if self.capacity.is_some() { self.capacity.unwrap().value() } else { 0 }
    }

    pub closed spec fn publication(self) -> EpochPublication { self.right()@.publication }

    pub closed spec fn exclusive(self) -> bool { self.right()@.solo.is_some() }

    pub closed spec fn is_owner(self) -> bool { self.owner.is_some() }

    pub closed spec fn snapshot(self) -> Snapshot { self.right()@.solo.unwrap() }

    pub open spec fn pushed(self) -> Seq<usize> { self.snapshot().order.pushed }

    pub open spec fn sealed(self) -> Option<super::Sealed> {
        if self.snapshot().order.sealed.is_some() {
            Some(self.snapshot().order.sealed.unwrap().0)
        } else {
            None
        }
    }

    pub closed spec fn live(self, id: Loc) -> bool {
        &&& self.owner.is_some() != self.worker.is_some()
        &&& self.free.instance_id() == self.epoch_id()
        &&& self.capacity.is_some() == self.is_owner()
        &&& self.is_owner() ==> self.capacity.unwrap().instance_id() == self.epoch_id()
        &&& self.exclusive() ==> self.issued() == 2
        &&& self.id() == id
        &&& !self.right()@.frozen
        &&& self.exclusive() ==> self.owner.is_some()
        &&& self.seen@ == self.publication().publication_view
    }

    pub open spec fn beginning(self, id: Loc) -> bool {
        &&& self.id() == id && self.live(id)
        &&& 1 <= self.available() <= 2
        &&& self.exclusive() ==> {
            &&& self.issued() == 2
            &&& self.snapshot().ticket.is_none()
            &&& self.snapshot().pending.is_empty() == (self.available() == 2)
        }
    }

    pub open spec fn ready(self, id: Loc) -> bool {
        self.beginning(id) && self.available() == 2
    }

    pub open spec fn prepared(self, id: Loc, entry: (usize, Loc)) -> bool {
        &&& self.beginning(id)
        &&& self.available() == 1
        &&& self.exclusive() ==> self.snapshot().pending == Set::empty().insert(entry)
    }

    pub(super) open spec fn began(self, before: Self, ticket: nat) -> bool {
        &&& self.unchanged(before)
        &&& self.live(before.id())
        &&& self.available() + 1 == before.available()
        &&& self.exclusive() ==> {
            &&& self.snapshot().ticket == Some(ticket)
            &&& self.snapshot().pending == before.snapshot().pending
        }
    }

    pub(super) open spec fn busy(self, id: Loc, ticket: nat, offers: Set<(usize, Loc)>) -> bool {
        &&& self.id() == id && self.live(id)
        &&& self.available() == (if offers.is_empty() { 1nat } else { 0nat })
        &&& (self.exclusive() ==> {
            &&& self.issued() == 2
            &&& self.snapshot().ticket == Some(ticket)
            &&& self.snapshot().pending == offers
        })
    }

    pub open spec fn same_run(self, other: Self) -> bool {
        &&& self.id() == other.id()
        &&& self.epoch_id() == other.epoch_id()
        &&& self.issued() == other.issued()
        &&& self.publication() == other.publication()
        &&& self.is_owner() == other.is_owner()
        &&& self.exclusive() == other.exclusive()
    }

    pub open spec fn unchanged(self, other: Self) -> bool {
        self.same_run(other) && (self.exclusive() ==> {
            &&& self.snapshot().order == other.snapshot().order
            &&& self.snapshot().tip == other.snapshot().tip
        })
    }

    pub(super) proof fn agree(tracked &self, tracked auth: &Authority)
        requires self.live(auth.id()),
        ensures
            !auth@.frozen,
            self.epoch_id() == auth@.epoch_id,
            self.publication() == auth@.publication,
            self.exclusive() == auth@.solo.is_some(),
            self.exclusive() ==> self.snapshot() == auth@.solo.unwrap(),
            self.seen@ == self.publication().publication_view,
    {
        if self.owner.is_some() {
            auth.agree(self.owner.tracked_borrow());
        } else {
            auth.agree(*self.worker.tracked_borrow());
        }
    }

    pub(super) proof fn revise(tracked &mut self, tracked auth: &mut Authority, next: Snapshot)
        requires old(self).live(old(auth).id()),
        ensures
            final(self).live(final(auth).id()),
            final(auth).id() == old(auth).id(),
            final(self).available() == old(self).available(),
            final(self).same_run(*old(self)),
            final(self).exclusive() ==> final(self).snapshot() == next,
            final(auth)@ == (Generation {
                solo: if old(self).exclusive() { Some(next) } else { None },
                ..old(auth)@
            }),
    {
        self.agree(auth);
        if self.exclusive() {
            let value = Generation { solo: Some(next), ..auth@ };
            auth.update(self.owner.tracked_borrow_mut(), value);
        }
    }

    pub(super) proof fn spend(tracked &mut self) -> (tracked right: Loans)
        requires old(self).live(old(self).id()), old(self).available() > 0,
        ensures
            right.count() == 1, right.instance_id() == old(self).epoch_id(),
            final(self).live(old(self).id()),
            final(self).same_run(*old(self)),
            final(self).snapshot() == old(self).snapshot(),
            final(self).available() + 1 == old(self).available(),
    {
        self.free.split(1)
    }

    pub(super) proof fn refund(tracked &mut self, tracked right: Loans)
        requires
            old(self).live(old(self).id()),
            right.count() == 1, right.instance_id() == old(self).epoch_id(),
        ensures
            final(self).live(old(self).id()),
            final(self).same_run(*old(self)),
            final(self).snapshot() == old(self).snapshot(),
            final(self).available() == old(self).available() + 1,
    {
        self.free.join(right);
    }

    pub(super) proof fn quiescent(
        tracked &self,
        tracked epochs: &EpochAccess::Instance,
        tracked active: &EpochAccess::active,
        tracked pending: &EpochAccess::pending,
    )
        requires
            self.ready(self.id()), self.is_owner(), self.issued() == 2,
            self.epoch_id() == epochs.id(),
            active.instance_id() == epochs.id(), pending.instance_id() == epochs.id(),
        ensures active.value().is_empty(), pending.value() == 0,
    {
        epochs.quiescent(active, self.capacity.tracked_borrow(), pending, &self.free);
    }

    pub(super) proof fn take_owner(tracked self) -> (tracked checkout: Checkout)
        requires self.beginning(self.id()), self.is_owner(),
        ensures
            checkout.0.id() == self.id(),
            !checkout.0@.frozen,
            checkout.0@.publication == self.publication(),
            checkout.0@.publication.publication_view == self.seen@,
            checkout.0@.solo.is_some() == self.exclusive(),
            self.exclusive() ==> checkout.0@.solo.unwrap() == self.snapshot(),
            checkout.1.0.instance_id() == checkout.0@.epoch_id,
            checkout.1.1.instance_id() == checkout.0@.epoch_id,
            checkout.1.0.value() == self.issued(),
            checkout.1.1.count() == self.available(),
    {
        (self.owner.tracked_unwrap(), (self.capacity.tracked_unwrap(), self.free))
    }

    /// One loan permits calls in this generation, including during a racing close.
    pub proof fn worker<'b>(tracked &'b self, tracked rights: Loans) -> (tracked loan: StackAccess<'b>)
        requires
            self.beginning(self.id()), self.is_owner(), !self.exclusive(),
            rights.instance_id() == self.epoch_id(), rights.count() == 2,
        ensures
            loan.ready(self.id()),
            loan.publication() == self.publication(),
            loan.epoch_id() == self.epoch_id(),
            !loan.is_owner(),
            !loan.exclusive(),
    {
        StackAccess {
            owner: None, worker: Some(self.owner.tracked_borrow()), seen: self.seen,
            capacity: None, free: rights,
        }
    }

    pub proof fn finish(tracked self) -> (tracked rights: Loans)
        requires self.ready(self.id()), !self.is_owner(),
        ensures rights.instance_id() == self.epoch_id(), rights.count() == 2,
    {
        self.free
    }

    pub(super) proof fn lend(tracked &mut self, tracked epochs: &EpochAccess::Instance, n: nat)
        -> (tracked rights: Loans)
        requires
            old(self).beginning(old(self).id()), old(self).is_owner(), !old(self).exclusive(),
            old(self).epoch_id() == epochs.id(),
        ensures
            final(self).beginning(old(self).id()), final(self).is_owner(), !final(self).exclusive(),
            final(self).available() == old(self).available(),
            final(self).publication() == old(self).publication(),
            final(self).epoch_id() == epochs.id(),
            final(self).issued() == old(self).issued() + 2 * n,
            rights.instance_id() == epochs.id(), rights.count() == 2 * n,
    {
        epochs.lend(n, self.capacity.tracked_borrow_mut())
    }

    pub(super) proof fn collect(
        tracked &mut self, tracked epochs: &EpochAccess::Instance, n: nat, tracked rights: Loans,
    )
        requires
            old(self).beginning(old(self).id()), old(self).is_owner(), !old(self).exclusive(),
            old(self).epoch_id() == epochs.id(),
            rights.instance_id() == epochs.id(), rights.count() == 2 * n,
            old(self).issued() >= 2 + 2 * n,
        ensures
            final(self).beginning(old(self).id()), final(self).is_owner(), !final(self).exclusive(),
            final(self).available() == old(self).available(),
            final(self).publication() == old(self).publication(),
            final(self).epoch_id() == epochs.id(),
            final(self).issued() + 2 * n == old(self).issued(),
    {
        epochs.collect(n, self.capacity.tracked_borrow_mut(), rights);
    }
}

pub(super) proof fn issued<'a>(tracked checkout: Checkout, tracked seen: ViewSeen)
    -> (tracked access: StackAccess<'a>)
    requires
        !checkout.0@.frozen,
        seen@ == checkout.0@.publication.publication_view,
        checkout.1.0.instance_id() == checkout.0@.epoch_id,
        checkout.1.1.instance_id() == checkout.0@.epoch_id,
        1 <= checkout.1.1.count() <= 2,
        checkout.0@.solo.is_some() ==> {
            &&& checkout.1.0.value() == 2
            &&& checkout.0@.solo.unwrap().ticket.is_none()
            &&& checkout.0@.solo.unwrap().pending.is_empty() == (checkout.1.1.count() == 2)
        },
    ensures
        access.beginning(checkout.0.id()),
        access.available() == checkout.1.1.count(),
        access.is_owner(),
        access.issued() == checkout.1.0.value(),
        access.epoch_id() == checkout.0@.epoch_id,
        access.publication() == checkout.0@.publication,
        access.exclusive() == checkout.0@.solo.is_some(),
        access.exclusive() ==> access.snapshot() == checkout.0@.solo.unwrap(),
{
    let tracked (owner, (capacity, free)) = checkout;
    StackAccess { owner: Some(owner), worker: None, seen, capacity: Some(capacity), free }
}

} // verus!
