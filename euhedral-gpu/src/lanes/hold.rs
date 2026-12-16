//! Caller-owned retention container for values read by shared-lane submissions, recordings, and
//! replays.

use std::any::Any;
use std::sync::Arc;

/// A kept value shared only to be dropped by whoever drops the last handle.
pub(crate) struct Held(#[allow(dead_code, reason = "held to be dropped")] Box<dyn Any + Send>);

// SAFETY: a `Held` is never accessed, only dropped, and the value inside is `Send`.
unsafe impl Sync for Held {}

impl std::fmt::Debug for Held {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Held")
    }
}

/// Immutable frozen values shared by a recording's live run, its graph, and every replay.
pub(crate) type Frozen = Option<Arc<[Held]>>;

/// Freezes collected recording values into a shared slice (`None` when empty, allocating nothing).
#[cfg(any(test, feature = "fake", feature = "cuda", feature = "vulkan"))]
pub(crate) fn freeze(values: Vec<Box<dyn Any + Send>>) -> Frozen {
    if values.is_empty() {
        return None;
    }
    Some(values.into_iter().map(Held).collect())
}

/// Values read by work submitted on a shared lane, held by the caller until that work retires.
///
/// Single-owner container (`Send`, not `Sync`). Keep inside the work's quantum and drop or call
/// [`release`](Self::release) once the device work has retired.
#[derive(Debug, Default)]
pub struct GraphHold {
    first: Frozen,
    more: Vec<Arc<[Held]>>,
    direct: Vec<Held>,
}

impl GraphHold {
    /// Creates an empty hold.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when the hold keeps no values alive.
    pub fn is_empty(&self) -> bool {
        self.first.is_none() && self.more.is_empty() && self.direct.is_empty()
    }

    /// Adds a handle to a recording's frozen values.
    #[cfg(any(test, feature = "fake", feature = "cuda", feature = "vulkan"))]
    pub(crate) fn add_frozen(&mut self, frozen: &Frozen) {
        let Some(frozen) = frozen else { return };
        if self.first.is_none() {
            self.first = Some(frozen.clone());
        } else {
            self.more.push(frozen.clone());
        }
    }

    /// Adds a value kept by a direct shared-lane run.
    #[cfg(any(test, feature = "fake", feature = "cuda", feature = "vulkan"))]
    pub(crate) fn add_value(&mut self, value: Box<dyn Any + Send>) {
        self.direct.push(Held(value));
    }

    /// Drops all kept values. The device work covered by this hold must have retired.
    pub fn release(&mut self) {
        self.first = None;
        self.more.clear();
        self.direct.clear();
    }
}

#[cfg(test)]
#[path = "../../tests/unit/hold.rs"]
mod tests;
