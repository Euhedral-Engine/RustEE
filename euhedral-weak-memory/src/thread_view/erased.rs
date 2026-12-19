//! Plain builds: every type is trivially objective; the check only exists for Verus.

/// Marks values that do not depend on one thread's view of memory; every type is, outside a Verus run.
///
/// # Safety
///
/// Only Verus's own checks give this trait a meaning, so a plain build asserts nothing.
// Hidden from docs: in a plain build every type has it, so listing it says nothing.
#[doc(hidden)]
pub unsafe trait Objective {}
unsafe impl<T: ?Sized> Objective for T {}
