// verus: trusted
/// Compile-time check, seen by rustc only: `T` is objective by the auto-trait rule, from its fields.
#[cfg(verus_keep_ghost)]
#[verifier::external]
pub fn assert_objective<T: crate::thread_view::Objective + ?Sized>() {}

/// Marks the named tokens of a tokenized state machine as objective, after checking that the machine's
/// state and instance, which its tokens are built from, hold nothing subjective (no non-atomic permission, no view).
#[macro_export]
macro_rules! objective_tokens {
    ($machine:ident { $($token:ident),* $(,)? }) => {
        #[cfg(verus_keep_ghost)]
        const _: fn() = || {
            $crate::objective::assert_objective::<$machine::State>();
            // A token is the instance plus values of the state's fields; rustc would see the impl below for the
            // token itself, so the parts are what can be checked.
            $crate::objective::assert_objective::<$machine::Instance>();
        };
        $(
            #[cfg(verus_keep_ghost)]
            unsafe impl $crate::thread_view::Objective for $machine::$token {}
        )*
    };
}
