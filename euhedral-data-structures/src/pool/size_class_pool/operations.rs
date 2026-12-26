use std::error::Error;
use std::fmt;
use std::mem::size_of;
use std::sync::atomic::AtomicU64;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;

use super::{BankedLifo, SizeClassPool, SizeClassPoolCapacityError};
#[path = "../../../tests/unit/pool/size_class_pool/admission.rs"]
mod admission;

const _: () = assert!(size_of::<PAtomicWeakU64>() == size_of::<AtomicU64>());
const _: () = assert!(align_of::<PAtomicWeakU64>() == align_of::<AtomicU64>());
const _: () = assert!(size_of::<[AtomicU64; 2]>() == 16);

impl fmt::Display for SizeClassPoolCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.requested == 0 {
            write!(f, "size-class pool max_entries must be at least 1, got 0")
        } else if self.requested > SizeClassPool::<0>::MAX_ENTRIES {
            write!(
                f,
                "size-class pool max_entries {} exceeds maximum {}",
                self.requested,
                SizeClassPool::<0>::MAX_ENTRIES
            )
        } else if BankedLifo::checked_lengths(self.requested as u32).is_err() {
            write!(
                f,
                "cannot fit storage for {} size-class entries on this target",
                self.requested
            )
        } else {
            write!(
                f,
                "cannot reserve storage for {} size-class entries",
                self.requested
            )
        }
    }
}

impl Error for SizeClassPoolCapacityError {}

impl<const CLASSES: usize> fmt::Debug for SizeClassPool<CLASSES> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SizeClassPool")
            .field("classes", &CLASSES)
            .field("max_entries", &self.max_entries())
            .finish_non_exhaustive()
    }
}
