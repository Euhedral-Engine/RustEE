// verus: trusted
//! Automatic handle destruction dispatches to the checked role release.

mod release;

#[cfg(verus_keep_ghost)]
#[path = "../../../../tests/unit/queues/consumer_release.rs"]
mod release_test;

use super::{Consumer, Producer, Role, SlotStorage};

impl<T, P: Role, S: SlotStorage<T>> Drop for Producer<T, P, S> {
    fn drop(&mut self) {
        if !P::MULTI {
            self.release_claim();
        }
    }
}

impl<T, C: Role, S: SlotStorage<T>> Drop for Consumer<T, C, S> {
    fn drop(&mut self) {
        if !C::MULTI {
            self.release_claim();
        }
    }
}
