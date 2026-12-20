// verus: trusted
//! Compile-time checks for permissions that inherit the Objective exclusion.

use super::Objective;

trait AmbiguousIfObjective<Marker> {
    fn check() {}
}

impl<T: ?Sized> AmbiguousIfObjective<()> for T {}
impl<T: Objective + ?Sized> AmbiguousIfObjective<u8> for T {}

// An Objective permission would make the inferred marker ambiguous.
const _: fn() = || {
    let _ = <vstd::simple_pptr::PointsTo<()> as AmbiguousIfObjective<_>>::check;
};
