// verus: trusted
// Derived from source/vstd/thread_view.rs in the Verus project (https://github.com/verus-lang/verus), branch `irc11`, commit d2b273e8.
// License: MIT, Copyright (c) 2021 The Verus Contributors (see LICENSE-MIT in this crate).
// Changes: the auto trait and its negative impls, split out so a plain build never parses the unstable syntax; the impls for
// the legacy cell permission and the raw byte permission were added.
//! Rustc-only parts of the objectivity check: the auto trait and the types that never satisfy it.
//! Compiled only for Verus, so a plain build never parses the unstable syntax.
use crate::thread_view::{AcquireViewSeen, ReleaseViewSeen, ViewSeen};

/// A type that implements `Objective` cannot carry permissions that depend on a thread's subjective view of memory,
/// as determined by Rust's weak memory model. This trait is only relevant in the weak memory setting.
// todo - add tests to ensure the (non-)implementations of this marker trait are as expected
pub unsafe auto trait Objective {}

impl !Objective for ViewSeen {}
impl !Objective for AcquireViewSeen {}
impl !Objective for ReleaseViewSeen {}
impl<T: ?Sized> !Objective for vstd::cell::pcell::PointsTo<T> {}
impl<T> !Objective for vstd::cell::pcell_maybe_uninit::PointsTo<T> {}
impl<T> !Objective for vstd::raw_ptr::PointsTo<T> {}
impl<V> !Objective for vstd::cell::PointsTo<V> {}
impl !Objective for vstd::raw_ptr::PointsToRaw {}
impl !Objective for vstd::thread::IsThread {}
impl !Objective for vstd::raw_ptr::Dealloc {}
impl<K, V, Pred> !Objective for vstd::invariant::LocalInvariant<K, V, Pred> {}
