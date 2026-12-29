// verus: proven
use super::AtomicDouble;
#[cfg(verus_keep_ghost)]
use super::atomic_long::WordCursors;
use super::padding::{CachePadded, padded_get};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use std::ops::Deref;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verus::padding::padded_inner;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

verus! {

/// An atomic f64 alone on its cache line. Operations are reached through `Deref`.
#[derive(Debug)]
pub struct PaddedAtomicDouble(CachePadded<AtomicDouble>);

impl PaddedAtomicDouble {
    pub closed spec fn atomic(&self) -> AtomicDouble {
        padded_inner(self.0)
    }
}

impl Deref for PaddedAtomicDouble {
    type Target = AtomicDouble;

    #[inline]
    fn deref(&self) -> (atomic: &AtomicDouble)
        ensures *atomic == self.atomic(),
    {
        padded_get(&self.0)
    }
}

} // verus!

#[verus_verify]
impl PaddedAtomicDouble {
    /// Creates a 128-byte cache-padded atomic initialized to `value`.
    #[verus_spec(padded =>
        with Ghost(namespace): Ghost<int>, Ghost(ordered): Ghost<bool>
            -> initial: Tracked<(ViewSeen, WordCursors<u64>)>
        ensures
            padded.atomic().key().ordered() == ordered, padded.atomic().key().index == 0,
            padded.atomic().key().ready(initial@.1, initial@.0@),
            padded.atomic().key().observed(initial@.1, value.to_bits_spec()),
            padded.atomic().initial_bits() == value.to_bits_spec(),
            padded.atomic().namespace() == namespace,
    )]
    pub fn new(value: f64) -> Self {
        let (atomic, _view, _rights) = verus_exec_expr! {
            AtomicDouble::from_bits_in(value.to_bits(), Ghost(namespace), Ghost(0), Ghost(ordered))
        };
        proof_decl! { let tracked initial = (_view.get(), _rights.get()); }
        proof_with! { |= Tracked(initial) }
        Self(CachePadded::new(atomic))
    }
}

#[verus_verify]
impl Default for PaddedAtomicDouble {
    #[verus_spec(padded =>
        ensures !padded.atomic().key().ordered(), padded.atomic().initial_bits() == 0, padded.atomic().namespace() == 0,
    )]
    fn default() -> Self {
        proof_decl! { let tracked initial; }
        proof_with! { Ghost(0), Ghost(false) => Tracked(initial) }
        Self::new(0.0)
    }
}
