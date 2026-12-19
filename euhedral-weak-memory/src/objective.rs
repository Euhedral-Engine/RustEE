/// Compile-time check, seen by rustc only: `T` is objective by the auto-trait rule, from its fields.
#[cfg(verus_keep_ghost)]
#[verifier::external]
pub fn assert_objective<T: crate::thread_view::Objective + ?Sized>() {}

/// Marks the named tokens of a tokenized state machine as objective, after checking that the machine's
/// state holds nothing subjective (no non-atomic permission, no view), so its storage cannot carry one.
#[macro_export]
macro_rules! objective_tokens {
    ($machine:ident { $($token:ident),* $(,)? }) => {
        #[cfg(verus_keep_ghost)]
        const _: () = {
            #[verifier::external]
            fn machine_state_is_objective() {
                $crate::objective::assert_objective::<$machine::State>();
            }
        };
        $(
            #[cfg(verus_keep_ghost)]
            unsafe impl $crate::thread_view::Objective for $machine::$token {}
        )*
    };
}
