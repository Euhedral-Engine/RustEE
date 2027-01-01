// verus: proven
//! Persistent agreement on the value of a slot's single publication.

use euhedral_weak_memory::atomic_weak::StoreData;
use vstd::prelude::*;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;

verus! {

#[allow(dead_code, reason = "publication states are erased")]
pub ghost enum Seal<T> {
    Empty,
    Published(StoreData, T),
    Invalid,
}

impl<T> ResourceAlgebra for Seal<T> {
    open spec fn valid(self) -> bool { !(self is Invalid) }

    open spec fn op(a: Self, b: Self) -> Self {
        if a is Published && a == b { a } else { Seal::Invalid }
    }

    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}

pub(crate) type Stamp<T> = Resource<Seal<T>>;

pub(crate) proof fn publish<T>(tracked stamp: &mut Stamp<T>, write: StoreData, value: T)
    requires old(stamp).value() == Seal::Empty,
    ensures final(stamp).loc() == old(stamp).loc(),
        final(stamp).value() == Seal::Published(write, value),
{
    let a = Seal::Empty;
    let b = Seal::Published(write, value);
    assert forall|c: Option<Seal<T>>| #[trigger] Option::<Seal<T>>::op(Some(a), c).valid()
        implies Option::<Seal<T>>::op(Some(b), c).valid() by {
        assert(c.is_none());
    }
    *stamp = stamp.extract().update(b);
}

pub(crate) proof fn copy<T>(tracked stamp: &Stamp<T>) -> (tracked other: Stamp<T>)
    requires stamp.value() is Published,
    ensures other.loc() == stamp.loc(), other.value() == stamp.value(),
{
    stamp.duplicate_previous(stamp.value())
}

pub(crate) proof fn agree<T>(tracked first: &Stamp<T>, tracked second: &Stamp<T>)
    requires first.loc() == second.loc(), first.value() is Published, second.value() is Published,
    ensures first.value() == second.value(),
{
    first.join_shared(second).validate();
}

} // verus!
