// verus: trusted
use std::error::Error;
use std::fmt;
use std::mem::size_of;

use vstd::prelude::*;

use super::u32_slot_map::{Slot, SlotMapCapacityError, SlotMapFull, U32SlotMap};

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn boxed_slots(slots: Vec<Slot>) -> (boxed: Box<[Slot]>)
    ensures boxed@ =~= slots@,
{
    slots.into_boxed_slice()
}

pub uninterp spec fn supported_table_capacity() -> usize;

/// Returns the layout-dependent table limit, also exposed as the associated constant.
#[verifier::external_body]
pub const fn max_supported_table_capacity() -> (capacity: usize)
    ensures capacity == supported_table_capacity(), 0 < capacity <= isize::MAX as usize,
{
    let max_by_layout = (isize::MAX as usize) / size_of::<Slot>();
    let layout_pow2 = 1usize << (usize::BITS - 1 - max_by_layout.leading_zeros());
    let capacity = if usize::BITS > 32 {
        let hash_cap = 1usize << 32;
        if layout_pow2 < hash_cap {
            layout_pow2
        } else {
            hash_cap
        }
    } else {
        layout_pow2
    };
    assert!(capacity > 0 && capacity <= isize::MAX as usize);
    capacity
}

} // verus!

impl fmt::Display for SlotMapCapacityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Zero => write!(f, "U32SlotMap max_entries must be at least 1, got 0"),
            Self::TooLarge { requested, max } => {
                write!(
                    f,
                    "U32SlotMap max_entries {requested} exceeds maximum {max}"
                )
            }
        }
    }
}

impl Error for SlotMapCapacityError {}

impl fmt::Display for SlotMapFull {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "U32SlotMap is at its maximum entry capacity")
    }
}

impl Error for SlotMapFull {}

impl fmt::Debug for U32SlotMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct Entries<'a>(&'a U32SlotMap);

        impl fmt::Debug for Entries<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_map().entries(self.0.iter()).finish()
            }
        }

        f.debug_struct("U32SlotMap")
            .field("len", &self.len())
            .field("max_entries", &self.max_entries())
            .field("table_capacity", &self.table_capacity())
            .field("entries", &Entries(self))
            .finish()
    }
}

impl fmt::Debug for super::u32_slot_map::U32SlotMapIter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("U32SlotMapIter")
            .field("inner", &self.slots[self.cursor..].iter())
            .field("remaining", &self.remaining)
            .finish()
    }
}
