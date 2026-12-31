use super::{box_owner, ownership};
use std::error::Error;
use std::fmt;
use std::ops::Deref;
use std::ptr;

type FailureInner = Box<dyn Error + Send + Sync + 'static>;

/// An error raised while running a frame, stored behind an 8-byte thin pointer so [`FrameError`]
/// and frame execution results stay register-sized.
pub struct Failure(Box<FailureInner>);

impl Failure {
    /// Unwraps the inner boxed trait object.
    pub fn into_boxed_error(self) -> Box<dyn Error + Send + Sync + 'static> {
        *self.0
    }

    /// Consumes `self` and returns the raw pointer to its inner boxed error.
    #[inline]
    fn into_raw(self) -> *mut FailureInner {
        box_owner::into_raw(self.0)
    }

    /// Reconstructs a `Failure` from a pointer returned by [`into_raw`](Self::into_raw).
    ///
    /// # Safety
    ///
    /// `ptr` must have come from `Failure::into_raw` and not yet been reclaimed.
    #[inline]
    unsafe fn from_raw(ptr: *mut FailureInner) -> Self {
        // SAFETY: caller guarantees `ptr` came from `Box::into_raw` on `Box<FailureInner>`.
        Self(unsafe { ownership::recover_failure(ptr) })
    }
}

impl Deref for Failure {
    type Target = dyn Error + Send + Sync + 'static;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &**self.0
    }
}

impl AsRef<dyn Error + Send + Sync + 'static> for Failure {
    #[inline]
    fn as_ref(&self) -> &(dyn Error + Send + Sync + 'static) {
        &**self.0
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self.0, f)
    }
}

impl fmt::Debug for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self.0, f)
    }
}

impl<T: Into<Box<dyn Error + Send + Sync + 'static>>> From<T> for Failure {
    fn from(error: T) -> Self {
        Self(Box::new(error.into()))
    }
}

/// Compact 8-byte register representation of `Result<(), FrameError>` returned by
/// `FrameVTable::execute` without stack `sret` spilling.
///
/// Encoding:
/// - null: `Ok(())`
/// - `1` (without provenance): `Err(FrameError::Cancelled)`
/// - any other pointer: non-null, pointer-aligned `*mut FailureInner` owning a [`Failure`]
#[repr(transparent)]
pub(crate) struct RawExecResult(*mut FailureInner);

impl RawExecResult {
    const OK: *mut FailureInner = ptr::null_mut();
    const CANCELLED: *mut FailureInner = ptr::without_provenance_mut(ownership::CANCELLED_ADDRESS);

    #[inline]
    pub(crate) fn from_result(result: Result<(), FrameError>) -> Self {
        match result {
            Ok(()) => Self(Self::OK),
            Err(error) => Self::from_error(error),
        }
    }

    #[cold]
    #[inline(never)]
    fn from_error(error: FrameError) -> Self {
        match error {
            FrameError::Cancelled => Self(Self::CANCELLED),
            FrameError::Failed(failure) => {
                let raw = failure.into_raw();
                debug_assert!(ownership::has_failure(raw));
                Self(raw)
            }
        }
    }

    #[inline]
    pub(crate) fn into_result(self) -> Result<(), FrameError> {
        let raw = self.0;
        std::mem::forget(self);
        ownership::decode_result(raw, Self::decode_error)
    }

    #[cold]
    #[inline(never)]
    fn decode_error(raw: *mut FailureInner) -> FrameError {
        ownership::decode_error(raw, FrameError::Cancelled, |failure| {
            // SAFETY: `failure` carries the box moved out of the forgotten result.
            FrameError::Failed(unsafe { Failure::from_raw(failure) })
        })
    }
}

impl Drop for RawExecResult {
    #[inline]
    fn drop(&mut self) {
        let _ = ownership::drop_failure(self.0, |failure| {
            // SAFETY: `failure` is the boxed failure held by this result.
            drop(unsafe { Failure::from_raw(failure) });
        });
    }
}

/// Why [`Frame::execute`](super::Frame::execute) stopped early.
#[derive(Debug)]
pub enum FrameError {
    /// The frame, or the work it belongs to, was cancelled. Executors finish a cancelled frame with
    /// [`Frame::do_finally`](super::Frame::do_finally).
    Cancelled,
    /// The frame failed. Executors finish a failed frame with [`Frame::do_finally_with_error`](super::Frame::do_finally_with_error).
    Failed(Failure),
}

impl FrameError {
    /// A failure wrapping `error`.
    pub fn failed(error: impl Into<Failure>) -> Self {
        Self::Failed(error.into())
    }

    pub fn is_cancelled(&self) -> bool {
        matches!(self, Self::Cancelled)
    }
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => f.write_str("frame cancelled"),
            Self::Failed(error) => write!(f, "frame failed: {error}"),
        }
    }
}

impl Error for FrameError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Cancelled => None,
            Self::Failed(error) => Some(&**error),
        }
    }
}

const _: () = {
    const fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<Failure>();
    assert_send_sync::<FrameError>();
    assert!(align_of::<FailureInner>() > ownership::CANCELLED_ADDRESS);
    assert!(size_of::<Failure>() == size_of::<usize>());
    assert!(size_of::<Option<Failure>>() == size_of::<usize>());
    assert!(size_of::<FrameError>() == size_of::<usize>());
    assert!(size_of::<RawExecResult>() == size_of::<usize>());
};
