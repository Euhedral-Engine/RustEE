// verus: trusted

use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

verus! {

pub(crate) tracked struct BoxOwner<T> {
    #[allow(dead_code, reason = "erased allocation authority")]
    tracked points: PointsTo<T>,
}

impl<T> BoxOwner<T> {
    pub(crate) closed spec fn ptr(&self) -> *mut T { self.points.ptr() }
    pub(crate) closed spec fn is_init(&self) -> bool { self.points.is_init() }
    pub(crate) closed spec fn value(&self) -> T { self.points.value() }

    pub(crate) proof fn readable(tracked &self) -> (tracked permission: &PointsTo<T>)
        ensures permission.ptr() == self.ptr(), permission.is_init() == self.is_init(),
            self.is_init() ==> permission.value() == self.value(),
    {
        &self.points
    }
}

} // verus!

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline(always)]
#[verus_spec(pointer =>
    with -> custody: Tracked<BoxOwner<T>>
    ensures
        pointer.addr() != 0,
        pointer.addr() as nat % vstd::layout::align_of::<T>() == 0,
        custody@.ptr() == pointer,
        custody@.is_init(),
        custody@.value() == *owner,
)]
pub(crate) fn into_raw<T>(owner: Box<T>) -> *mut T {
    proof_with! { |= Tracked::assume_new() }
    Box::into_raw(owner)
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline(always)]
#[verus_spec(owner =>
    with Tracked(custody): Tracked<BoxOwner<T>>
    requires custody.ptr() == pointer, custody.is_init(),
    ensures *owner == custody.value(),
)]
pub(crate) unsafe fn from_raw<T>(pointer: *mut T) -> Box<T> {
    // SAFETY: The caller transfers the exact allocation previously exposed by into_raw.
    unsafe { Box::from_raw(pointer) }
}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::verus::box_owner::BoxOwner<u64> as AmbiguousIfObjective<_>>::check;
};
