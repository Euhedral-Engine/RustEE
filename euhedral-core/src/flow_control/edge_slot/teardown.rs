// verus: trusted
//! Native destructor adapter for exclusive slot custody.

use super::{EdgeSlot, take_for_drop};
use vstd::prelude::{Ghost, Tracked};

impl<T> Drop for EdgeSlot<T> {
    fn drop(&mut self) {
        // The exclusive borrow ends all installers and readers. The final tag
        // names a terminal invariant state. The exclusive owner recovers that
        // state and the installed cell's publication view at destruction.
        drop(take_for_drop(
            &mut self.atomic,
            &mut self.payload,
            Ghost::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
        ));
    }
}
