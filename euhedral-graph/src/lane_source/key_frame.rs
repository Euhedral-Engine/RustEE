//! The reusable key frame a [`LaneSource`](super::LaneSource) pushes to have its work run.

use std::sync::{Arc, Weak};

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{KeySlot, LatticeReceiver};
use euhedral_hashing::hasher_api::mix_with_zero_check;

/// A source whose work runs in one reusable key frame.
pub(super) trait Keyed: Send + Sync + Sized + 'static {
    fn key(&self) -> &KeySlot<KeyFrame<Self>>;

    /// The key's work, run by the worker the key is pushed to.
    fn run_key(&self);
}

/// The key frame of a [`Keyed`] source. Its id hash and starting routing seed derive from the source's address so
/// distinct sources spread independently across workers.
pub(super) struct KeyFrame<T: Keyed> {
    source: Weak<T>,
    /// Per-source push counter seeded from the source's id hash so each push routes independently.
    seed: u64,
}

impl<T: Keyed> KeyFrame<T> {
    pub(super) fn new(source: Weak<T>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(source.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { source, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the key may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }

    /// Pushes `source`'s key to `receiver` if the key is home. The key is a control frame, not part of the demand.
    pub(super) fn push(source: &T, receiver: &Arc<dyn LatticeReceiver>) {
        let Some(mut key) = source.key().take() else {
            return;
        };
        Self::arm(&mut key);
        receiver.push(key.into_box());
    }
}

impl<T: Keyed> Frame for KeyFrame<T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(source) = self.source.upgrade() {
            source.run_key();
        }
        Ok(())
    }

    /// The key goes home. (A source that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(source) = frame.source.upgrade() {
            source.key().home(frame);
        }
    }
}

impl<T: Keyed> Drop for KeyFrame<T> {
    /// A key that is dropped without having run (a lattice that discarded it) must not strand the source: a new
    /// one goes home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(source) = self.source.upgrade() {
            source
                .key()
                .home_replacement(KeyFrame::new(self.source.clone()), |frame| {
                    frame.source = Weak::new();
                });
        }
    }
}
